// WHATWG DOM §2 (Event, CustomEvent, EventTarget), AbortController/AbortSignal,
// and W3C High Resolution Time Level 3 (Performance / performance).
//
// Compiled ahead of time into `.ibc` by `build.rs` (zero runtime compilation).
// @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — Tier 1 core WebIDL classes

export function init(bridge) {
  const INTERNAL_TOKEN = Object.create(null);
  const objectIsFrozen = Object.isFrozen;
  const TypeErrorCtor = TypeError;
  let nextSignalId = 1;

  // Private friend helpers bridged cleanly across Event / EventTarget / AbortSignal
  // via lexical closures (unforgeable — never exposed on globalThis!).
  let eventStartDispatch;
  let eventEndDispatch;
  let eventSetPassive;
  let eventGetType;
  let eventIsImmediateStopped;
  let eventIsDefaultPrevented;
  let eventMakeTrusted;

  class Event {
    static NONE = 0;
    static CAPTURING_PHASE = 1;
    static AT_TARGET = 2;
    static BUBBLING_PHASE = 3;

    #type;
    #bubbles;
    #cancelable;
    #composed;
    #defaultPrevented = false;
    #eventPhase = 0;
    #target = null;
    #currentTarget = null;
    #timeStamp;
    #isTrusted = false;
    #stopPropagation = false;
    #stopImmediatePropagation = false;
    #dispatching = false;
    #inPassiveListener = false;

    static {
      eventStartDispatch = (ev, target, trusted) => {
        if (!(#type in ev)) {
          throw new TypeError("Failed to execute 'dispatchEvent' on 'EventTarget': parameter 1 is not of type 'Event'.");
        }
        if (ev.#dispatching) {
          throw new DOMException("The event is already being dispatched.", "InvalidStateError");
        }
        ev.#dispatching = true;
        ev.#stopPropagation = false;
        ev.#stopImmediatePropagation = false;
        ev.#eventPhase = 2;
        ev.#target = target;
        ev.#currentTarget = target;
        // Public dispatchEvent always clears isTrusted; private host dispatch sets true.
        ev.#isTrusted = trusted === true;
      };
      eventEndDispatch = (ev) => {
        ev.#dispatching = false;
        ev.#inPassiveListener = false;
        ev.#eventPhase = 0;
        ev.#currentTarget = null;
      };
      eventSetPassive = (ev, flag) => {
        ev.#inPassiveListener = flag;
      };
      eventGetType = (ev) => ev.#type;
      eventIsImmediateStopped = (ev) => ev.#stopImmediatePropagation;
      eventIsDefaultPrevented = (ev) => ev.#defaultPrevented;
      eventMakeTrusted = (type) => {
        const ev = new Event(type);
        ev.#isTrusted = true;
        return ev;
      };
    }

    constructor(type, eventInitDict = undefined) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to construct 'Event': 1 argument required, but only 0 present.");
      }
      if (eventInitDict !== undefined && eventInitDict !== null && typeof eventInitDict !== "object" && typeof eventInitDict !== "function") {
        throw new TypeError("Failed to construct 'Event': parameter 2 is not of type 'EventInit'.");
      }
      this.#type = String(type);
      this.#bubbles = eventInitDict ? Boolean(eventInitDict.bubbles) : false;
      this.#cancelable = eventInitDict ? Boolean(eventInitDict.cancelable) : false;
      this.#composed = eventInitDict ? Boolean(eventInitDict.composed) : false;
      this.#timeStamp = bridge.perfNow();
      // WHATWG DOM §2.2 [LegacyUnforgeable] own non-configurable getter for `isTrusted`.
      Object.defineProperty(this, "isTrusted", {
        get: () => this.#isTrusted,
        enumerable: true,
        configurable: false,
      });
    }

    get type() { return this.#type; }
    get bubbles() { return this.#bubbles; }
    get cancelable() { return this.#cancelable; }
    get composed() { return this.#composed; }
    get defaultPrevented() { return this.#defaultPrevented; }
    get eventPhase() { return this.#eventPhase; }
    get target() { return this.#target; }
    get srcElement() { return this.#target; }
    get currentTarget() { return this.#currentTarget; }
    get timeStamp() { return this.#timeStamp; }

    get cancelBubble() { return this.#stopPropagation; }
    set cancelBubble(v) {
      if (v) this.#stopPropagation = true;
    }

    get returnValue() { return !this.#defaultPrevented; }
    set returnValue(v) {
      if (!v) this.preventDefault();
    }

    preventDefault() {
      if (this.#cancelable && !this.#inPassiveListener) {
        this.#defaultPrevented = true;
      }
    }

    stopPropagation() {
      this.#stopPropagation = true;
    }

    stopImmediatePropagation() {
      this.#stopPropagation = true;
      this.#stopImmediatePropagation = true;
    }

    composedPath() {
      return this.#currentTarget !== null ? [this.#currentTarget] : [];
    }

    get [Symbol.toStringTag]() { return "Event"; }
  }
  Event.prototype.NONE = 0;
  Event.prototype.CAPTURING_PHASE = 1;
  Event.prototype.AT_TARGET = 2;
  Event.prototype.BUBBLING_PHASE = 3;

  class CustomEvent extends Event {
    #detail;

    constructor(type, eventInitDict = undefined) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to construct 'CustomEvent': 1 argument required, but only 0 present.");
      }
      if (eventInitDict !== undefined && eventInitDict !== null && typeof eventInitDict !== "object" && typeof eventInitDict !== "function") {
        throw new TypeError("Failed to construct 'CustomEvent': parameter 2 is not of type 'CustomEventInit'.");
      }
      super(type, eventInitDict);
      this.#detail = (eventInitDict !== undefined && eventInitDict !== null && "detail" in eventInitDict)
        ? eventInitDict.detail
        : null;
    }

    get detail() { return this.#detail; }
    get [Symbol.toStringTag]() { return "CustomEvent"; }
  }

  let signalCheckBrand;
  let signalIsAborted;
  let signalAddInternalHook;
  let signalRemoveInternalHook;
  let targetDispatchTrusted;

  function parseListenerOptions(options) {
    if (options === undefined || options === null) {
      return { capture: false, once: false, passive: false, signal: undefined };
    }
    if (typeof options === "object" || typeof options === "function") {
      return {
        capture: Boolean(options.capture),
        once: Boolean(options.once),
        passive: Boolean(options.passive),
        signal: options.signal,
      };
    }
    return { capture: Boolean(options), once: false, passive: false, signal: undefined };
  }

  function parseCaptureOption(options) {
    if (options === undefined || options === null) return false;
    if (typeof options === "object" || typeof options === "function") return Boolean(options.capture);
    return Boolean(options);
  }

  class EventTarget {
    #listeners = new Map();

    static {
      targetDispatchTrusted = (target, ev) => {
        return target.#dispatchInner(ev, true);
      };
    }

    constructor() {}

    addEventListener(type, callback, options = undefined) {
      if (__ibex_argc() < 2) {
        throw new TypeErrorCtor("Failed to execute 'addEventListener' on 'EventTarget': 2 arguments required.");
      }
      // Brand check via private field read.
      const map = this.#listeners;
      if (objectIsFrozen(this)) {
        throw new TypeErrorCtor("Cannot addEventListener on a frozen EventTarget");
      }
      if (callback === null || callback === undefined) return;
      if (typeof callback !== "function" && typeof callback !== "object") {
        throw new TypeError("Failed to execute 'addEventListener' on 'EventTarget': callback must be a function or object.");
      }
      const typeStr = String(type);
      const opts = parseListenerOptions(options);
      if (opts.signal !== undefined) {
        signalCheckBrand(opts.signal);
        if (signalIsAborted(opts.signal)) return;
      }
      let list = map.get(typeStr);
      if (list === undefined) {
        list = [];
        map.set(typeStr, list);
      }
      for (let i = 0; i < list.length; i++) {
        const e = list[i];
        if (!e.removed && e.callback === callback && e.capture === opts.capture) {
          return;
        }
      }
      const entry = {
        callback,
        capture: opts.capture,
        once: opts.once,
        passive: opts.passive,
        removed: false,
        signal: opts.signal,
        abortRemover: null,
      };
      if (opts.signal !== undefined) {
        const remover = () => {
          if (entry.removed) return;
          entry.removed = true;
          entry.abortRemover = null;
          const idx = list.indexOf(entry);
          if (idx >= 0) list.splice(idx, 1);
        };
        entry.abortRemover = remover;
        signalAddInternalHook(opts.signal, remover);
      }
      list.push(entry);
    }

    removeEventListener(type, callback, options = undefined) {
      if (__ibex_argc() < 2) {
        throw new TypeErrorCtor("Failed to execute 'removeEventListener' on 'EventTarget': 2 arguments required.");
      }
      const map = this.#listeners;
      if (objectIsFrozen(this)) {
        throw new TypeErrorCtor("Cannot removeEventListener on a frozen EventTarget");
      }
      if (callback === null || callback === undefined) return;
      const typeStr = String(type);
      const capture = parseCaptureOption(options);
      const list = map.get(typeStr);
      if (list === undefined) return;
      for (let i = 0; i < list.length; i++) {
        const e = list[i];
        if (!e.removed && e.callback === callback && e.capture === capture) {
          e.removed = true;
          if (e.signal !== undefined && e.abortRemover !== null) {
            signalRemoveInternalHook(e.signal, e.abortRemover);
            e.abortRemover = null;
          }
          list.splice(i, 1);
          break;
        }
      }
    }

    #dispatchInner(event, trusted) {
      const map = this.#listeners;
      if (event === null || event === undefined || typeof event !== "object") {
        throw new TypeError("Failed to execute 'dispatchEvent' on 'EventTarget': parameter 1 is not of type 'Event'.");
      }
      eventStartDispatch(event, this, trusted);
      try {
        const typeStr = eventGetType(event);
        const list = map.get(typeStr);
        if (list !== undefined && list.length > 0) {
          // Snapshot current listeners so add/remove during dispatch follows DOM §2.9.
          const snapshot = list.slice();
          for (let i = 0; i < snapshot.length; i++) {
            if (eventIsImmediateStopped(event)) break;
            const entry = snapshot[i];
            if (entry.removed) continue;
            if (entry.once) {
              entry.removed = true;
              if (entry.signal !== undefined && entry.abortRemover !== null) {
                signalRemoveInternalHook(entry.signal, entry.abortRemover);
                entry.abortRemover = null;
              }
              const idx = list.indexOf(entry);
              if (idx >= 0) list.splice(idx, 1);
            }
            eventSetPassive(event, entry.passive);
            const cb = entry.callback;
            try {
              if (typeof cb === "function") {
                cb.call(this, event);
              } else if (cb !== null && typeof cb === "object") {
                const fn = cb.handleEvent;
                if (typeof fn === "function") {
                  fn.call(cb, event);
                }
              }
            } catch (_err) {
              // WHATWG DOM §2.9: report exception without aborting remaining listeners.
            } finally {
              eventSetPassive(event, false);
            }
          }
        }
        return !eventIsDefaultPrevented(event);
      } finally {
        eventEndDispatch(event);
      }
    }

    dispatchEvent(event) {
      if (__ibex_argc() < 1) {
        throw new TypeErrorCtor("Failed to execute 'dispatchEvent' on 'EventTarget': 1 argument required.");
      }
      if (objectIsFrozen(this)) {
        throw new TypeErrorCtor("Cannot dispatchEvent on a frozen EventTarget");
      }
      return this.#dispatchInner(event, false);
    }

    get [Symbol.toStringTag]() { return "EventTarget"; }
  }

  let abortSignalRun;
  let createAbortSignal;

  class AbortSignal extends EventTarget {
    #id;
    #aborted = false;
    #reason = undefined;
    #onabort = null;
    #onabortWrapper = null;
    #dependents = [];
    #internalHooks = [];

    static {
      signalCheckBrand = (sig) => {
        if (sig === null || sig === undefined || typeof sig !== "object" || !(#id in sig)) {
          throw new TypeError("Expected an AbortSignal");
        }
      };
      signalIsAborted = (sig) => sig.#aborted;
      signalAddInternalHook = (sig, fn) => {
        sig.#internalHooks.push(fn);
      };
      signalRemoveInternalHook = (sig, fn) => {
        const idx = sig.#internalHooks.indexOf(fn);
        if (idx >= 0) sig.#internalHooks.splice(idx, 1);
      };
      createAbortSignal = (aborted, reason) => {
        return new AbortSignal(INTERNAL_TOKEN, aborted, reason);
      };
      // WHATWG DOM §3.1.2 mark-before-fire: mark root and ALL non-aborted transitive
      // dependents with `resolvedReason` BEFORE firing any Rust host hooks or JS listeners.
      abortSignalRun = (rootSig, reason) => {
        if (rootSig.#aborted) return;
        const resolved = reason === undefined ? bridge.makeAbortError() : reason;
        const affected = [];
        const stack = [rootSig];
        while (stack.length > 0) {
          const cur = stack.shift();
          if (cur.#aborted) continue;
          cur.#aborted = true;
          cur.#reason = resolved;
          bridge.stampSignal(cur, cur.#id, true);
          affected.push(cur);
          const deps = cur.#dependents;
          cur.#dependents = [];
          for (let i = 0; i < deps.length; i++) {
            const dep = deps[i].deref();
            if (dep !== undefined && !dep.#aborted) stack.push(dep);
          }
        }
        // 1. Fire per-VM Rust host cancellation hooks & EventTarget signal removals.
        for (let i = 0; i < affected.length; i++) {
          const s = affected[i];
          bridge.fireAbortHooks(s.#id);
          const hooks = s.#internalHooks;
          s.#internalHooks = [];
          for (let j = 0; j < hooks.length; j++) {
            try { hooks[j](); } catch (_err) {}
          }
        }
        // 2. Dispatch trusted `Event("abort")` to JS listeners on each affected signal.
        for (let i = 0; i < affected.length; i++) {
          const ev = eventMakeTrusted("abort");
          targetDispatchTrusted(affected[i], ev);
        }
      };
    }

    constructor(token, aborted, reason) {
      if (token !== INTERNAL_TOKEN) {
        throw new TypeError("Illegal constructor: AbortSignal cannot be constructed directly");
      }
      super();
      this.#id = nextSignalId++;
      this.#aborted = Boolean(aborted);
      this.#reason = this.#aborted ? reason : undefined;
      bridge.stampSignal(this, this.#id, this.#aborted);
    }

    get aborted() { return this.#aborted; }
    get reason() { return this.#reason; }

    get onabort() { return this.#onabort; }
    set onabort(fn) {
      const next = typeof fn === "function" ? fn : null;
      if (this.#onabortWrapper !== null && next === null) {
        this.removeEventListener("abort", this.#onabortWrapper);
        this.#onabortWrapper = null;
      } else if (this.#onabortWrapper === null && next !== null) {
        const wrapper = (ev) => {
          if (typeof this.#onabort === "function") {
            this.#onabort.call(this, ev);
          }
        };
        this.#onabortWrapper = wrapper;
        this.addEventListener("abort", wrapper);
      }
      this.#onabort = next;
    }

    throwIfAborted() {
      if (this.#aborted) {
        throw this.#reason;
      }
    }

    static abort(reason = undefined) {
      const r = reason === undefined ? bridge.makeAbortError() : reason;
      return createAbortSignal(true, r);
    }

    static timeout(milliseconds) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'timeout' on 'AbortSignal': 1 argument required.");
      }
      const n = Number(milliseconds);
      if (!Number.isFinite(n) || n < 0 || n > 9007199254740991) {
        throw new TypeError("Failed to execute 'timeout' on 'AbortSignal': Value is outside the 'unsigned long long' value range.");
      }
      const delay = Math.trunc(n);
      if (typeof setTimeout !== "function") {
        throw new TypeError("AbortSignal.timeout requires a host timer (setTimeout)");
      }
      const sig = createAbortSignal(false, undefined);
      setTimeout(() => {
        abortSignalRun(sig, new DOMException("The operation timed out.", "TimeoutError"));
      }, delay);
      return sig;
    }

    static any(signals) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'any' on 'AbortSignal': 1 argument required.");
      }
      const list = Array.from(signals);
      for (let i = 0; i < list.length; i++) {
        signalCheckBrand(list[i]);
      }
      for (let i = 0; i < list.length; i++) {
        if (list[i].#aborted) {
          return createAbortSignal(true, list[i].#reason);
        }
      }
      const out = createAbortSignal(false, undefined);
      for (let i = 0; i < list.length; i++) {
        const deps = list[i].#dependents;
        // Prune dead WeakRefs opportunistically so long-lived controllers never leak.
        if (deps.length >= 16) {
          let w = 0;
          for (let j = 0; j < deps.length; j++) {
            if (deps[j].deref() !== undefined) deps[w++] = deps[j];
          }
          deps.length = w;
        }
        deps.push(new WeakRef(out));
      }
      return out;
    }

    get [Symbol.toStringTag]() { return "AbortSignal"; }
  }

  class AbortController {
    #signal;

    constructor() {
      this.#signal = createAbortSignal(false, undefined);
    }

    get signal() { return this.#signal; }

    abort(reason = undefined) {
      abortSignalRun(this.#signal, reason);
    }

    get [Symbol.toStringTag]() { return "AbortController"; }
  }

  class Performance extends EventTarget {
    #brand = true;

    constructor(token) {
      if (token !== INTERNAL_TOKEN) {
        throw new TypeError("Illegal constructor: Performance cannot be constructed directly");
      }
      super();
    }

    now() {
      void this.#brand;
      return bridge.perfNow();
    }

    get timeOrigin() {
      void this.#brand;
      return bridge.timeOrigin();
    }

    toJSON() {
      void this.#brand;
      return { timeOrigin: bridge.timeOrigin() };
    }

    get [Symbol.toStringTag]() { return "Performance"; }
  }

  const performanceInstance = new Performance(INTERNAL_TOKEN);

  globalThis.Event = Event;
  globalThis.CustomEvent = CustomEvent;
  globalThis.EventTarget = EventTarget;
  globalThis.AbortSignal = AbortSignal;
  globalThis.AbortController = AbortController;
  globalThis.Performance = Performance;
  globalThis.performance = performanceInstance;

  return {
    createAbortSignal,
    abortSignalRun,
    signalCheckBrand,
    signalIsAborted,
    signalAddInternalHook,
    signalRemoveInternalHook,
    targetDispatchTrusted,
    eventMakeTrusted,
  };
}
