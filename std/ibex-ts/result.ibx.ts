// @ibex/std/result — Zero-TCB algebraic Option, Result, and Pair types & helpers (LLP 0020.010).

import { certify, type Value } from "@ibex/prelude";

export type Option<T> =
    | Value<{ readonly kind: "none" }>
    | Value<{ readonly kind: "some"; readonly value: T }>;

export type Result<T, E> =
    | Value<{ readonly kind: "ok"; readonly value: T }>
    | Value<{ readonly kind: "err"; readonly error: E }>;

export type Pair<A, B> = Value<{ readonly first: A; readonly second: B }>;

export function some<T>(value: T): Option<T> {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    return { kind: "some", value: value };
}

export function none<T>(): Option<T> {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    return { kind: "none" };
}

export function ok<T, E>(value: T): Result<T, E> {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    return { kind: "ok", value: value };
}

export function err<T, E>(error: E): Result<T, E> {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    return { kind: "err", error: error };
}

export function isSome<T>(opt: Option<T>): boolean {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    switch (opt.kind) {
        case "none":
            return false;
        case "some":
            return true;
    }
}

export function isOk<T, E>(res: Result<T, E>): boolean {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    switch (res.kind) {
        case "ok":
            return true;
        case "err":
            return false;
    }
}

export function unwrapOr<T>(opt: Option<T>, fallback: T): T {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    switch (opt.kind) {
        case "none":
            return fallback;
        case "some":
            return opt.value;
    }
}

export function unwrapResultOr<T, E>(res: Result<T, E>, fallback: T): T {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    switch (res.kind) {
        case "ok":
            return res.value;
        case "err":
            return fallback;
    }
}

export function mapOption<T, U>(opt: Option<T>, f: (x: T) => U): Option<U> {
    certify("no-alloc", "terminates", "bit-exact");
    switch (opt.kind) {
        case "none":
            return { kind: "none" };
        case "some":
            return { kind: "some", value: f(opt.value) };
    }
}
