// WHATWG DOM §2 (Event, CustomEvent, EventTarget), AbortController/AbortSignal,
// and W3C High Resolution Time Level 3 (Performance / performance).
//
// Compiled ahead of time into `.ibc` by `build.rs` (zero runtime compilation).
// @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — Tier 1 core WebIDL classes

export function init(bridge) {
  const INTERNAL_TOKEN = Object.create(null);
  const objectIsFrozen = Object.isFrozen;
  const objectDefineProperty = Object.defineProperty;
  const TypeErrorCtor = TypeError;
  let nextSignalId = 1;

  // Private friend helpers bridged cleanly across Event / EventTarget / AbortSignal
  // via lexical closures (unforgeable — never exposed on globalThis!).
  let eventStartDispatch;
  let eventEndDispatch;
  let eventSetPassive;
  let eventIsImmediateStopped;
  let eventIsDefaultPrevented;
  let eventMakeTrusted;
  let eventIsTrustedDesc;

  class Event {
    static NONE = 0;
    static CAPTURING_PHASE = 1;
    static AT_TARGET = 2;
    static BUBBLING_PHASE = 3;

    #type;
    // Bitfield packing bubbles(1), cancelable(2), composed(4), defaultPrevented(8),
    // isTrusted(16), stopPropagation(32), stopImmediatePropagation(64),
    // dispatching(128), inPassiveListener(256), and eventPhase(bits 9..10) so Event fits inline.
    #flags = 0;
    #target = null;
    #currentTarget = null;
    #timeStamp;

    static {
      function getIsTrusted() {
        return (this.#flags & 16) !== 0;
      }
      eventIsTrustedDesc = {
        get: getIsTrusted,
        enumerable: true,
        configurable: false,
      };
      eventStartDispatch = (ev, target, trusted) => {
        if (!(#type in ev)) {
          throw new TypeError("Failed to execute 'dispatchEvent' on 'EventTarget': parameter 1 is not of type 'Event'.");
        }
        const f = ev.#flags;
        if ((f & 128) !== 0) {
          throw new DOMException("The event is already being dispatched.", "InvalidStateError");
        }
        // Clear isTrusted(16), stopProp(32), stopImm(64), eventPhase(0x600); set dispatching(128) + AT_TARGET(2<<9).
        ev.#flags = (f & ~0x670) | 0x480 | (trusted === true ? 16 : 0);
        ev.#target = target;
        ev.#currentTarget = target;
        return ev.#type;
      };
      eventEndDispatch = (ev) => {
        // Clear dispatching(128), inPassiveListener(256), eventPhase(0x600).
        ev.#flags &= ~0x780;
        ev.#currentTarget = null;
      };
      eventSetPassive = (ev, flag) => {
        if (flag) ev.#flags |= 256;
        else ev.#flags &= ~256;
      };
      eventIsImmediateStopped = (ev) => (ev.#flags & 64) !== 0;
      eventIsDefaultPrevented = (ev) => (ev.#flags & 8) !== 0;
      eventMakeTrusted = (type) => {
        const ev = new Event(type);
        ev.#flags |= 16;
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
      this.#type = typeof type === "string" ? type : String(type);
      if (eventInitDict) {
        let flags = 0;
        if (eventInitDict.bubbles) flags |= 1;
        if (eventInitDict.cancelable) flags |= 2;
        if (eventInitDict.composed) flags |= 4;
        this.#flags = flags;
      }
      this.#timeStamp = bridge.perfNow();
      // WHATWG DOM §2.2 [LegacyUnforgeable] own non-configurable getter for `isTrusted`.
      objectDefineProperty(this, "isTrusted", eventIsTrustedDesc);
    }

    get type() { return this.#type; }
    get bubbles() { return (this.#flags & 1) !== 0; }
    get cancelable() { return (this.#flags & 2) !== 0; }
    get composed() { return (this.#flags & 4) !== 0; }
    get defaultPrevented() { return (this.#flags & 8) !== 0; }
    get eventPhase() { return (this.#flags >> 9) & 3; }
    get target() { return this.#target; }
    get srcElement() { return this.#target; }
    get currentTarget() { return this.#currentTarget; }
    get timeStamp() { return this.#timeStamp; }

    get cancelBubble() { return (this.#flags & 32) !== 0; }
    set cancelBubble(v) {
      if (v) this.#flags |= 32;
    }

    get returnValue() { return (this.#flags & 8) === 0; }
    set returnValue(v) {
      if (!v) this.preventDefault();
    }

    preventDefault() {
      if ((this.#flags & 258) === 2) {
        this.#flags |= 8;
      }
    }

    stopPropagation() {
      this.#flags |= 32;
    }

    stopImmediatePropagation() {
      this.#flags |= 96;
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
      const typeStr = eventStartDispatch(event, this, trusted);
      try {
        const list = map.get(typeStr);
        if (list !== undefined && list.length > 0) {
          if (list.length === 1) {
            // Fast path: 1-listener target avoids allocating a snapshot array on every dispatch.
            const entry = list[0];
            if (!entry.removed) {
              if (entry.once) {
                entry.removed = true;
                if (entry.signal !== undefined && entry.abortRemover !== null) {
                  signalRemoveInternalHook(entry.signal, entry.abortRemover);
                  entry.abortRemover = null;
                }
                list.length = 0;
              }
              if (entry.passive) eventSetPassive(event, true);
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
                if (entry.passive) eventSetPassive(event, false);
              }
            }
          } else {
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
              if (entry.passive) eventSetPassive(event, true);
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
                if (entry.passive) eventSetPassive(event, false);
              }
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
        let head = 0;
        while (head < stack.length) {
          const cur = stack[head++];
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
