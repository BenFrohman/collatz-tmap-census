/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import CollatzCensus.Basic

/-!
# CollatzCensus.Parity

The parity-vector map of the accelerated map `T` (Terras; Lagarias). For every `k`:

* `parityVec_add_pow_mul`: the length-`k` parity vector of `n` depends only on `n mod 2^k`;
* `parityVec_injective_below`: two residues `a, b < 2^k` with the same parity vector are equal;
* `parityVec_bijective`: `π_k : ZMod (2^k) → (Fin k → Fin 2)` is a bijection.

The paper states the bijection for `k = 1, …, 16` (checked there by enumeration); here it is
proved for every `k`, by induction on `k`, with no computation.
-/

namespace CollatzCensus

/-- The number of odd terms among `n, T n, …, T^[j-1] n`. -/
def oddSteps (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => oddSteps n j + T^[j] n % 2

/-- The length-`k` parity vector `(n, T n, …, T^[k-1] n) mod 2`. -/
def parityVec (k n : ℕ) : Fin k → Fin 2 :=
  fun i => ⟨T^[i] n % 2, Nat.mod_lt _ (by norm_num)⟩

theorem T_add_two_mul (x Q : ℕ) :
    T (x + 2 * Q) = T x + (if x % 2 = 0 then Q else 3 * Q) := by
  unfold T
  split_ifs <;> omega

/-- `T^[j] (n + 2^k m) = T^[j] n + 3^(oddSteps n j) 2^(k-j) m` for `j ≤ k`. -/
theorem iterate_add_pow_mul (n m k : ℕ) :
    ∀ j ≤ k, T^[j] (n + 2 ^ k * m) = T^[j] n + 3 ^ (oddSteps n j) * 2 ^ (k - j) * m := by
  intro j
  induction j with
  | zero => intro _; simp [oddSteps]
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    have h2 : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have e : 3 ^ oddSteps n j * 2 ^ (k - j) * m = 2 * (3 ^ oddSteps n j * 2 ^ (k - (j + 1)) * m) := by
      rw [h2]; ring
    rw [e, T_add_two_mul]
    simp only [oddSteps]
    split_ifs with hx
    · rw [hx]; simp
    · have h1 : T^[j] n % 2 = 1 := by omega
      rw [h1, pow_succ]; ring

theorem odd_three_pow (s : ℕ) : 3 ^ s % 2 = 1 := by
  rw [Nat.pow_mod]; norm_num

/-- The parity vector of `n` depends only on `n mod 2^k`. -/
theorem parityVec_add_pow_mul (k n m : ℕ) : parityVec k (n + 2 ^ k * m) = parityVec k n := by
  funext i
  apply Fin.ext
  simp only [parityVec]
  rw [iterate_add_pow_mul n m k i (le_of_lt i.2)]
  have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
    rw [← pow_succ']; congr 1; have := i.2; omega
  have e : 3 ^ oddSteps n i * 2 ^ (k - i) * m = 2 * (3 ^ oddSteps n i * 2 ^ (k - i - 1) * m) := by
    rw [h2]; ring
  rw [e, Nat.add_mul_mod_self_left]

theorem parityVec_mod (k n : ℕ) : parityVec k n = parityVec k (n % 2 ^ k) := by
  conv_lhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact parityVec_add_pow_mul k _ _

/-- Residues below `2^k` with the same length-`k` parity vector are equal. -/
theorem parityVec_injective_below :
    ∀ k a b, a < 2 ^ k → b < 2 ^ k → parityVec k a = parityVec k b → a = b := by
  intro k
  induction k with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ k ih =>
    intro a b ha hb h
    have hpos : 0 < 2 ^ k := by positivity
    have hr : parityVec k (a % 2 ^ k) = parityVec k (b % 2 ^ k) := by
      rw [← parityVec_mod, ← parityVec_mod]
      funext i
      have := congrFun h (Fin.castSucc i)
      apply Fin.ext
      have := congrArg Fin.val this
      simpa [parityVec] using this
    have hab : a % 2 ^ k = b % 2 ^ k :=
      ih _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) hr
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hα : a / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]; omega
    have hβ : b / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]; omega
    have hk := congrArg Fin.val (congrFun h (Fin.last k))
    simp only [parityVec, Fin.val_last] at hk
    have ea : a = a % 2 ^ k + 2 ^ k * (a / 2 ^ k) := (Nat.mod_add_div a _).symm
    have eb : b = b % 2 ^ k + 2 ^ k * (b / 2 ^ k) := (Nat.mod_add_div b _).symm
    rw [ea, eb, hab, iterate_add_pow_mul _ _ k k le_rfl,
      iterate_add_pow_mul _ _ k k le_rfl, Nat.sub_self, pow_zero, mul_one] at hk
    have hodd := odd_three_pow (oddSteps (b % 2 ^ k) k)
    have hαβ : a / 2 ^ k = b / 2 ^ k := by
      generalize 3 ^ oddSteps (b % 2 ^ k) k = P at hk hodd
      generalize T^[k] (b % 2 ^ k) = t at hk
      interval_cases ha' : a / 2 ^ k <;> interval_cases hb' : b / 2 ^ k <;> simp at hk ⊢ <;> omega
    calc a = a % 2 ^ k + 2 ^ k * (a / 2 ^ k) := ea
      _ = b % 2 ^ k + 2 ^ k * (b / 2 ^ k) := by rw [hab, hαβ]
      _ = b := eb.symm

/-- **Terras.** For every `k`, the parity-vector map `π_k : ℤ/2^kℤ → {0,1}^k` is a bijection. -/
theorem parityVec_bijective (k : ℕ) :
    Function.Bijective (fun r : ZMod (2 ^ k) => parityVec k r.val) := by
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    exact ZMod.val_injective _ (parityVec_injective_below k _ _ (ZMod.val_lt a) (ZMod.val_lt b) h)
  · simp [ZMod.card]

end CollatzCensus
