// Lightweight React-compatible VDOM + Reconciler + HTML serializer used to compile and
// execute `sloppy-react-dashboard.tsx` natively through `ibex3c` (pure .tsx, zero bundler).

import {
  createDashboardComponents,
  createInitialState,
  dashboardReducer,
  generateSeedPayloadJson,
  SAMPLE_ACTIONS,
} from "./sloppy-react-dashboard.tsx";

const FRAG = Symbol.for("react.fragment");

interface VNode {
  type: any;
  props: Record<string, any>;
  key: any;
}

const MiniReact = {
  Fragment: FRAG,
  createElement(type: any, config: Record<string, any> | null, ...rawChildren: any[]): VNode {
    const props: Record<string, any> = {};
    let key: any = null;
    if (config != null) {
      for (const k of Object.keys(config)) {
        if (k === "key") key = config[k];
        else props[k] = config[k];
      }
    }
    if (rawChildren.length === 1) props.children = rawChildren[0];
    else if (rawChildren.length > 1) props.children = rawChildren;
    return { type, props, key };
  },
};

interface HostNode {
  tag: string;
  props: Record<string, any>;
  children: Array<HostNode | string>;
}

function renderTree(node: any): Array<HostNode | string> {
  if (node == null || typeof node === "boolean") return [];
  if (typeof node === "string" || typeof node === "number") return [String(node)];
  if (Array.isArray(node)) {
    const out: Array<HostNode | string> = [];
    for (let i = 0; i < node.length; i++) {
      const sub = renderTree(node[i]);
      for (let j = 0; j < sub.length; j++) out.push(sub[j]);
    }
    return out;
  }
  const { type, props } = node as VNode;
  if (type === FRAG) return renderTree(props.children);
  if (typeof type === "function") return renderTree(type(props));
  return [{ tag: String(type), props, children: renderTree(props.children) }];
}

function diffTrees(prev: Array<HostNode | string>, next: Array<HostNode | string>): number {
  let patches = 0;
  const n = Math.max(prev.length, next.length);
  for (let i = 0; i < n; i++) {
    const a = prev[i];
    const b = next[i];
    if (a === b) continue;
    if (a == null || b == null || typeof a !== typeof b) {
      patches++;
      continue;
    }
    if (typeof a === "string") {
      if (a !== b) patches++;
      continue;
    }
    const na = a as HostNode;
    const nb = b as HostNode;
    if (na.tag !== nb.tag) {
      patches++;
      continue;
    }
    const ak = Object.keys(na.props);
    const bk = Object.keys(nb.props);
    for (let j = 0; j < bk.length; j++) {
      const k = bk[j];
      if (k !== "children" && na.props[k] !== nb.props[k]) patches++;
    }
    for (let j = 0; j < ak.length; j++) {
      const k = ak[j];
      if (k !== "children" && !(k in nb.props)) patches++;
    }
    patches += diffTrees(na.children, nb.children);
  }
  return patches;
}

function escHtml(s: string): string {
  return s.replace(/[&<>"']/g, (ch) =>
    ch === "&" ? "&amp;" : ch === "<" ? "&lt;" : ch === ">" ? "&gt;" : ch === '"' ? "&quot;" : "&#39;"
  );
}

function toHtml(nodes: Array<HostNode | string>): string {
  let out = "";
  for (let i = 0; i < nodes.length; i++) {
    const n = nodes[i];
    if (typeof n === "string") {
      out += escHtml(n);
      continue;
    }
    out += "<" + n.tag;
    const keys = Object.keys(n.props);
    for (let j = 0; j < keys.length; j++) {
      const k = keys[j];
      if (k === "children" || k === "key") continue;
      const v = n.props[k];
      if (v == null || v === false) continue;
      const attr = k === "className" ? "class" : k;
      out += v === true ? ` ${attr}` : ` ${attr}="${escHtml(String(v))}"`;
    }
    out += ">" + toHtml(n.children) + "</" + n.tag + ">";
  }
  return out;
}

const { DashboardApp } = createDashboardComponents(MiniReact);
const seedJson = generateSeedPayloadJson(140);

function benchRun() {
  let state = createInitialState(seedJson);
  let prev = renderTree(MiniReact.createElement(DashboardApp, { state }));
  let totalPatches = 0;
  let totalHtmlBytes = toHtml(prev).length;
  for (let i = 0; i < SAMPLE_ACTIONS.length; i++) {
    state = dashboardReducer(state, SAMPLE_ACTIONS[i]);
    const next = renderTree(MiniReact.createElement(DashboardApp, { state }));
    totalPatches += diffTrees(prev, next);
    if (i % 5 === 0) totalHtmlBytes += toHtml(next).length;
    prev = next;
  }
  const snapLen = JSON.stringify(state.filters).length;
  return `patches=${totalPatches} html=${totalHtmlBytes} snap=${snapLen} tick=${state.tick}`;
}

const t0 = Date.now();
const check = benchRun();
const ms = Date.now() - t0;
console.log(JSON.stringify({ name: "react-tsx-native", ms, check }));
