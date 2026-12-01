/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# CollatzCensus.Kernel

Kernel-friendly Boolean checkers for the finite census. This module imports nothing
(not even Mathlib), so the kernel evaluates these definitions using only `Nat.rec`, `cond`
and the GMP-accelerated `Nat` primitives (`Nat.beq`, `Nat.blt`, `Nat.ble`, `+`, `*`, `/`, `%`).

Nothing here is trusted: `CollatzCensus.Checker` proves that a `true` answer implies the
mathematical statement, and the census theorems are closed by `decide +kernel` (never
`native_decide`).
-/

namespace CollatzCensus.Kernel

/-- Kernel form of the accelerated map `T`. -/
def stepT (x : Nat) : Nat := cond (Nat.beq (x % 2) 0) (x / 2) ((3 * x + 1) / 2)

/-- Kernel form of the unaccelerated Collatz map `C`. -/
def stepC (x : Nat) : Nat := cond (Nat.beq (x % 2) 0) (x / 2) (3 * x + 1)

/-- `walk f R Rn n fuel x j` follows the orbit of `x` (already `j` steps from the seed `n`)
for at most `fuel` steps. It answers `true` when it reaches `1` with `j ≤ Rn`, or when it
reaches a value `0 < x < n` with `j + R x ≤ Rn` (then the inductive hypothesis for `x`
finishes the bound). -/
def walk (f : Nat → Nat) (R : Nat → Nat) (Rn n : Nat) (fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih x j =>
      cond (Nat.beq x 1) (Nat.ble j Rn)
        (cond (Nat.blt 0 x && Nat.blt x n && Nat.ble (j + R x) Rn) true (ih (f x) (j + 1))))
    fuel

/-- The check for one seed `n` (the seed `0` is skipped: it is outside the window). -/
def check (f : Nat → Nat) (R : Nat → Nat) (fuel n : Nat) : Bool :=
  cond (Nat.beq n 0) true (walk f R (R n) n fuel n 0)

/-- `allCheck f R fuel a L` checks the seeds `a, a+1, …, a+L-1`. -/
def allCheck (f : Nat → Nat) (R : Nat → Nat) (fuel a L : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun L ih => cond (check f R fuel (a + L)) ih false) L

end CollatzCensus.Kernel
