#!/usr/bin/env node
// Build publishable syntax-stripped `.mjs` + `.d.ts` package files from canonical
// `std/ibex-ts/*.ibx.ts` sources into `--out <dir>` (zero committed dist artifacts, LLP 0020.010 §5).

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { stripTypeScriptTypes } from "node:module";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const stdSrcDir = path.resolve(__dirname, "..", "std", "ibex-ts");
const MODULES = ["result", "algo", "bitset", "text", "hash", "json", "pool", "map", "crypto", "dfa"];

let outDir = null;
for (let i = 2; i < process.argv.length; i++) {
  if (process.argv[i] === "--out" && i + 1 < process.argv.length) {
    outDir = path.resolve(process.argv[++i]);
  }
}
if (!outDir) {
  console.error("Usage: node scripts/build-std.mjs --out <dir>");
  process.exit(2);
}

fs.mkdirSync(outDir, { recursive: true });
const exportsMap = {};
for (const name of MODULES) {
  const srcPath = path.join(stdSrcDir, `${name}.ibx.ts`);
  const src = fs.readFileSync(srcPath, "utf8");
  const js = stripTypeScriptTypes(src, { mode: "strip" });
  fs.writeFileSync(path.join(outDir, `${name}.mjs`), js, "utf8");
  fs.writeFileSync(path.join(outDir, `${name}.d.ts`), src, "utf8");
  exportsMap[`./${name}`] = {
    types: `./${name}.d.ts`,
    default: `./${name}.mjs`,
  };
}
fs.writeFileSync(
  path.join(outDir, "package.json"),
  JSON.stringify(
    {
      name: "@ibex/std",
      version: "0.12.0",
      type: "module",
      exports: exportsMap,
    },
    null,
    2,
  ) + "\n",
  "utf8",
);
