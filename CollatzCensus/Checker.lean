/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import CollatzCensus.Basic
import CollatzCensus.Kernel

/-!
# CollatzCensus.Checker

Soundness of the kernel checkers: if `Kernel.check f R fuel n = true` for every seed `n < N`,
then every `0 < n < N` reaches `1` under `f` within `R n` steps (`census_of_checks`).
The proof is a strong induction on the seed; the checker only ever appeals to the
inductive hypothesis for values strictly below the seed.
-/

namespace CollatzCensus

open Kernel

theorem walk_zero (f R : ℕ → ℕ) (Rn n x j : ℕ) : walk f R Rn n 0 x j = false := rfl

theorem walk_succ (f R : ℕ → ℕ) (Rn n fuel x j : ℕ) :
    walk f R Rn n (fuel + 1) x j =
      cond (Nat.beq x 1) (Nat.ble j Rn)
        (cond (Nat.blt 0 x && Nat.blt x n && Nat.ble (j + R x) Rn) true
          (walk f R Rn n fuel (f x) (j + 1))) := rfl

theorem walk_sound (f R : ℕ → ℕ) (Rn n : ℕ)
    (ih : ∀ m, 0 < m → m < n → ∃ k ≤ R m, f^[k] m = 1) :
    ∀ fuel x j, walk f R Rn n fuel x j = true → ∃ k, j + k ≤ Rn ∧ f^[k] x = 1 := by
  intro fuel
  induction fuel with
  | zero => intro x j h; rw [walk_zero] at h; exact absurd h Bool.false_ne_true
  | succ fuel ihf =>
    intro x j h
    rw [walk_succ] at h
    cases hb : Nat.beq x 1
    · rw [hb, cond_false] at h
      cases hc : (Nat.blt 0 x && Nat.blt x n && Nat.ble (j + R x) Rn)
      · rw [hc, cond_false] at h
        obtain ⟨k, hk, hk1⟩ := ihf (f x) (j + 1) h
        exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply]; exact hk1⟩
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
        obtain ⟨⟨h0, hn⟩, hle⟩ := hc
        obtain ⟨k, hk, hk1⟩ := ih x h0 hn
        exact ⟨k, by omega, hk1⟩
    · rw [hb, cond_true, Nat.ble_eq] at h
      have hx : x = 1 := Nat.eq_of_beq_eq_true hb
      exact ⟨0, by omega, by rw [hx]; rfl⟩

theorem check_sound (f R : ℕ → ℕ) (fuel n : ℕ) (h : check f R fuel n = true) (hn : 0 < n)
    (ih : ∀ m, 0 < m → m < n → ∃ k ≤ R m, f^[k] m = 1) : ∃ k ≤ R n, f^[k] n = 1 := by
  unfold check at h
  have hb : Nat.beq n 0 = false := by
    cases hc : Nat.beq n 0
    · rfl
    · have := Nat.eq_of_beq_eq_true hc; omega
  rw [hb, cond_false] at h
  obtain ⟨k, hk, hk1⟩ := walk_sound f R (R n) n ih fuel n 0 h
  exact ⟨k, by omega, hk1⟩

theorem allCheck_succ (f R : ℕ → ℕ) (fuel a L : ℕ) :
    allCheck f R fuel a (L + 1) = cond (check f R fuel (a + L)) (allCheck f R fuel a L) false :=
  rfl

theorem allCheck_spec (f R : ℕ → ℕ) (fuel a : ℕ) :
    ∀ L, allCheck f R fuel a L = true → ∀ i < L, check f R fuel (a + i) = true := by
  intro L
  induction L with
  | zero => intro _ i hi; omega
  | succ L ih =>
    intro h i hi
    rw [allCheck_succ] at h
    cases hc : check f R fuel (a + L)
    · rw [hc, cond_false] at h; exact absurd h Bool.false_ne_true
    · rw [hc, cond_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih h i hi
      · rw [hi]; exact hc

theorem census_of_checks (f R : ℕ → ℕ) (fuel N : ℕ)
    (hc : ∀ n < N, check f R fuel n = true) :
    ∀ n, 0 < n → n < N → ∃ k ≤ R n, f^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro h0 hN
    exact check_sound f R fuel n (hc n hN) h0
      (fun m hm0 hmn => ihn m hmn hm0 (lt_trans hmn hN))

/-- Assembling `B` blocks of length `L` starting at `0`. -/
theorem checks_of_blocks (f R : ℕ → ℕ) (fuel L B : ℕ) (hL : 0 < L)
    (hb : ∀ c < B, allCheck f R fuel (c * L) L = true) :
    ∀ n < B * L, check f R fuel n = true := by
  intro n hn
  have hcB : n / L < B := by
    rw [Nat.div_lt_iff_lt_mul hL]; exact hn
  have h := allCheck_spec f R fuel _ L (hb (n / L) hcB) (n % L) (Nat.mod_lt _ hL)
  rwa [Nat.div_add_mod'] at h

end CollatzCensus
