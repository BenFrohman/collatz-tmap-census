/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import CollatzCensus.Kernel

/-!
# CollatzCensus.Basic

The two maps of the census and the notion of stopping time.

* `T n = n / 2` for even `n` and `(3n + 1) / 2` for odd `n`: the accelerated map of the paper.
* `C n = n / 2` for even `n` and `3n + 1` for odd `n`: the unaccelerated Collatz map.
* `IsDelay f n s`: `s` is the stopping time ("delay") of `n` under `f`, the least `s` with
  `f^[s] n = 1`.

The kernel checkers of `CollatzCensus.Kernel` compute exactly these maps
(`stepT_eq`, `stepC_eq`).
-/

namespace CollatzCensus

/-- The accelerated Collatz map `T` of the paper. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The unaccelerated Collatz map. -/
def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `s` is the stopping time of `n` under `f`: `f^[s] n = 1` and no earlier iterate is `1`. -/
def IsDelay (f : ℕ → ℕ) (n s : ℕ) : Prop := f^[s] n = 1 ∧ ∀ k < s, f^[k] n ≠ 1

theorem IsDelay.unique {f : ℕ → ℕ} {n s t : ℕ} (hs : IsDelay f n s) (ht : IsDelay f n t) :
    s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact absurd hs.1 (ht.2 s h)
  · exact h
  · exact absurd ht.1 (hs.2 t h)

theorem stepT_eq : Kernel.stepT = T := by
  funext x
  unfold Kernel.stepT T
  by_cases h : x % 2 = 0
  · have hb : Nat.beq (x % 2) 0 = true := Nat.beq_eq.mpr h
    rw [hb, if_pos h]; rfl
  · have hb : Nat.beq (x % 2) 0 = false := by
      cases hc : Nat.beq (x % 2) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hc) h
    rw [hb, if_neg h]; rfl

theorem stepC_eq : Kernel.stepC = C := by
  funext x
  unfold Kernel.stepC C
  by_cases h : x % 2 = 0
  · have hb : Nat.beq (x % 2) 0 = true := Nat.beq_eq.mpr h
    rw [hb, if_pos h]; rfl
  · have hb : Nat.beq (x % 2) 0 = false := by
      cases hc : Nat.beq (x % 2) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hc) h
    rw [hb, if_neg h]; rfl

end CollatzCensus
