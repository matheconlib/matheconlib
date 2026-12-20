/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

meta import Mathlib.Tactic.Linter.Style

/-!
# Compiled floating-point inversion for the two-type demand example

A standalone numerical companion to `docs/mixed_logit_gmm.py`, using Lean's `Float` and native
math functions. MixedLogitPosterior proves the mathematical inverse.
Machine arithmetic is tested separately.

Compile from the repository root (Mathlib supplies the style linter):

```
lake env lean -c /tmp/inv.c MathEconLibExamples/Econometrics/MixedLogitInversion.lean
leanc -O3 -o /tmp/mixed-logit-inversion /tmp/inv.c
```

The binary stdin/stdout protocol is little endian. Initialization reads UInt64 market and product
counts, then market-major Float64 characteristics and Float64 shares (outside first in each market).
After validation, stdout emits byte `1` and flushes. Each subsequent Float64 sigma request returns
all inside utilities followed by all sigma derivatives as Float64 arrays, then flushes. Sigma `-1`
ends the process. Errors exit with nonzero status and a diagnostic on stderr. Output is binary.

The input is restricted to positive interior shares whose recorded sum is within `1e-12` of one,
characteristics in `[-1, 1]`, and at most one million inside observations.
The outside characteristic is zero. Each taste has probability one half, with shifts ±σx.
The scalar posterior root uses safeguarded Newton iteration, with mass tolerance `2e-13` and at most
80 iterations. Derivatives hold recorded shares fixed. No normalization is applied to those shares.
-/

namespace MathEconLib.Examples.Econometrics.MixedLogitInversion

private def readExact (input : IO.FS.Stream) (count : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.emptyWithCapacity count
  while bytes.size < count do
    let part ← input.read (count - bytes.size).toUSize
    if part.isEmpty then
      throw <| IO.userError "unexpected end of binary input"
    bytes := bytes ++ part
  return bytes

private def uint64LE (bytes : ByteArray) (offset : Nat) : UInt64 := Id.run do
  let mut value : UInt64 := 0
  for k in [:8] do
    value := value ||| (bytes[offset + k]!.toUInt64 <<< (8 * k).toUInt64)
  return value

private def readFloats (input : IO.FS.Stream) (count : Nat) : IO FloatArray := do
  let bytes ← readExact input (8 * count)
  let mut values := FloatArray.emptyWithCapacity count
  for k in [:count] do
    let value := Float.ofBits (uint64LE bytes (8 * k))
    if !value.isFinite then
      throw <| IO.userError "nonfinite input"
    values := values.push value
  return values

private def appendFloat (bytes : ByteArray) (value : Float) : ByteArray := Id.run do
  let bits := value.toBits
  let mut out := bytes
  for k in [:8] do
    out := out.push ((bits >>> (8 * k).toUInt64).toUInt8)
  return out

private def logistic (a : Float) : Float :=
  if a ≥ 0 then 1 / (1 + (-a).exp)
  else let e := a.exp; e / (1 + e)

private def logAddExp (a b : Float) : Float :=
  max a b + (1 + (-(a - b).abs).exp).log

private structure Panel where
  markets : Nat
  products : Nat
  x : FloatArray
  shares : FloatArray
  logRatios : FloatArray

private def readPanel (input : IO.FS.Stream) : IO Panel := do
  let header ← readExact input 16
  let markets := (uint64LE header 0).toNat
  let products := (uint64LE header 8).toNat
  if markets == 0 || products == 0 || markets * products > 1000000 then
    throw <| IO.userError "invalid panel dimensions"
  let x ← readFloats input (markets * products)
  let shares ← readFloats input (markets * (products + 1))
  let mut logRatios := FloatArray.emptyWithCapacity (markets * products)
  for m in [:markets] do
    let sb := m * (products + 1)
    let s0 := shares[sb]!
    let mut total : Float := 0
    for j in [:products + 1] do
      let s := shares[sb + j]!
      if s ≤ 0 || s ≥ 1 then
        throw <| IO.userError "shares must be strictly between zero and one"
      total := total + s
    if (total - 1).abs > 1e-12 then
      throw <| IO.userError "market shares do not sum to one"
    for j in [:products] do
      if x[m * products + j]!.abs > 1 then
        throw <| IO.userError "characteristic outside [-1, 1]"
      logRatios := logRatios.push (shares[sb + j + 1]!.log - s0.log)
  return ⟨markets, products, x, shares, logRatios⟩

private def invert (panel : Panel) (sigma : Float) : Except String (FloatArray × FloatArray) := do
  if !sigma.isFinite || sigma < 0 || !(2 * sigma).isFinite then
    throw "sigma must be finite and nonnegative without overflow"
  let n := panel.markets * panel.products
  let mut delta := FloatArray.emptyWithCapacity n
  let mut derivative := FloatArray.emptyWithCapacity n
  for m in [:panel.markets] do
    let xb := m * panel.products
    let sb := m * (panel.products + 1)
    let mut amin : Float := 0
    let mut amax : Float := 0
    for j in [:panel.products] do
      let a := sigma * panel.x[xb + j]!
      amin := min amin a
      amax := max amax a
    let mut lo := -2 * amax
    let mut hi := -2 * amin
    let mut gamma : Float := 0
    let mut converged := false
    let mut slope : Float := 0
    let mut numerator : Float := 0
    for _ in [:80] do
      let p0 := logistic gamma
      let mut mass := panel.shares[sb]! * p0
      slope := mass * (1 - p0)
      numerator := 0
      for j in [:panel.products] do
        let x := panel.x[xb + j]!
        let p := logistic (gamma + 2 * sigma * x)
        let w := panel.shares[sb + j + 1]! * p * (1 - p)
        mass := mass + panel.shares[sb + j + 1]! * p
        slope := slope + w
        numerator := numerator + w * x
      let residual := mass - 0.5
      if residual.abs ≤ 2e-13 then
        converged := true
        break
      if !slope.isFinite || slope ≤ 0 then
        throw "degenerate posterior slope"
      if residual < 0 then lo := gamma else hi := gamma
      let step := gamma - residual / slope
      gamma := if lo < step && step < hi then step else (lo + hi) / 2
    if !converged then
      throw "posterior inversion did not converge"
    if !slope.isFinite || slope ≤ 0 then
      throw "degenerate posterior derivative"
    let dg := -2 * numerator / slope
    let p0 := logistic gamma
    let common := logAddExp 0 gamma
    for j in [:panel.products] do
      let x := panel.x[xb + j]!
      let a := sigma * x
      let p := logistic (gamma + 2 * a)
      let d := panel.logRatios[xb + j]! - logAddExp (-a) (gamma + a) + common
      let dd := (1 - 2 * p) * x + (p0 - p) * dg
      if !d.isFinite || !dd.isFinite then
        throw "nonfinite inversion output"
      delta := delta.push d
      derivative := derivative.push dd
  return (delta, derivative)

private def serve : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let panel ← readPanel input
  output.write (ByteArray.empty.push 1)
  output.flush
  repeat
    let bytes ← readExact input 8
    let sigma := Float.ofBits (uint64LE bytes 0)
    if sigma == -1 then break
    let (delta, derivative) ← match invert panel sigma with
      | .ok result => pure result
      | .error message => throw <| IO.userError message
    let mut reply := ByteArray.emptyWithCapacity (16 * delta.size)
    for i in [:delta.size] do
      reply := appendFloat reply delta[i]!
    for i in [:derivative.size] do
      reply := appendFloat reply derivative[i]!
    output.write reply
    output.flush

end MathEconLib.Examples.Econometrics.MixedLogitInversion

/-- Run the binary numerical-inversion service. Diagnostics never use stdout. -/
public def main : IO UInt32 := do
  try
    MathEconLib.Examples.Econometrics.MixedLogitInversion.serve
    return 0
  catch error =>
    (← IO.getStderr).putStr s!"mixed-logit inversion: {error}\n"
    return 1
