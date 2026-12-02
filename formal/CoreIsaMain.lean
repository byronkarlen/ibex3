/-
  Executable CLI differential oracle (`ibex-isa-oracle`) for LLP 0002 Target 6.

  Reads a hex-encoded `.ibc` function bytecode stream and `numRegs` (plus optional fuel
  and `--verify` flag) from CLI arguments or stdin, evaluates it with
  `IbexFormal.CoreIsa.evalCore`, and prints the canonical single-line result so Rust
  and C differential tests can compare directly against the compiled Lean 4 oracle.

  @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — register bytecode ISA
  @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 6
-/

import IbexFormal.CoreIsa

open IbexFormal.Verifier
open IbexFormal.CoreIsa

private def hexDigit? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (c.toNat - 'a'.toNat + 10))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (c.toNat - 'A'.toNat + 10))
  else none

private def stripHexPrefix (s : String) : String :=
  if s.startsWith "0x" || s.startsWith "0X" then (s.drop 2).toString else s

private def parseHexBytes (raw : String) : Except String (Array UInt8) := do
  let s := stripHexPrefix raw
  let chars := s.toList
  if chars.length % 2 != 0 then
    throw s!"hex string must have even length, got {chars.length}"
  let rec go : List Char → Array UInt8 → Except String (Array UInt8)
    | [], acc => pure acc
    | [c], _ => throw s!"trailing hex nibble '{c}'"
    | hi :: lo :: rest, acc => do
      let some h := hexDigit? hi | throw s!"invalid hex digit '{hi}'"
      let some l := hexDigit? lo | throw s!"invalid hex digit '{lo}'"
      go rest (acc.push (h * 16 + l))
  go chars #[]

private def runTokens (tokens : List String) : Except String String := do
  match tokens with
  | ["--verify-only", numRegsStr, hexStr] =>
    let some numRegs := numRegsStr.toNat?
      | throw s!"invalid numRegs '{numRegsStr}'"
    let code ← parseHexBytes hexStr
    if verifyStream code numRegs then
      pure "OK verified"
    else
      pure "ERR verify_failed"
  | _ =>
    let (doVerify, rest) :=
      match tokens with
      | "--verify" :: xs => (true, xs)
      | xs => (false, xs)
    match rest with
    | [numRegsStr, hexStr] =>
      let some numRegs := numRegsStr.toNat?
        | throw s!"invalid numRegs '{numRegsStr}'"
      let code ← parseHexBytes hexStr
      if doVerify && !verifyStream code numRegs then
        pure "ERR verify_failed"
      else
        pure (evalCore code numRegs 100000).format
    | [numRegsStr, hexStr, fuelStr] =>
      let some numRegs := numRegsStr.toNat?
        | throw s!"invalid numRegs '{numRegsStr}'"
      let some fuel := fuelStr.toNat?
        | throw s!"invalid fuel '{fuelStr}'"
      let code ← parseHexBytes hexStr
      if doVerify && !verifyStream code numRegs then
        pure "ERR verify_failed"
      else
        pure (evalCore code numRegs fuel).format
    | _ =>
      throw "usage: ibex-isa-oracle [--verify|--verify-only] <numRegs> <hexBytecode> [fuel]"

private def processStdin : IO UInt32 := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  let mut exitCode : UInt32 := 0
  for rawLine in content.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      continue
    let tokens := (line.splitOn " ").filter (fun s => !s.isEmpty)
    match runTokens tokens with
    | .ok out => IO.println out
    | .error err =>
      IO.eprintln s!"error: {err}"
      exitCode := 2
  pure exitCode

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["-"] => processStdin
  | ["--help"] | ["-h"] =>
    IO.println "usage: ibex-isa-oracle [--verify] <numRegs> <hexBytecode> [fuel]"
    IO.println "       or pass lines of '[--verify] <numRegs> <hexBytecode> [fuel]' on stdin"
    pure 0
  | _ =>
    match runTokens args with
    | .ok out =>
      IO.println out
      pure 0
    | .error err =>
      IO.eprintln s!"error: {err}"
      pure 2
