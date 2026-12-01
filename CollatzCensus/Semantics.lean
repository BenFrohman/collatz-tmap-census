/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import CollatzCensus.Basic
import CollatzCensus.Window
import CollatzCensus.Parity
import CollatzCensus.Coral

/-!
# CollatzCensus.Semantics

The semantics lock between the paper and the Lean development.

Paper: `Frohman_Collatz_Census_2026.pdf` as attached to Zenodo draft 24190356,
sha256 `b8e4ec56fc464e1b07cd6a838e721a74ff18115144ec62553c502a5dd24e1cdb`.

`paper_claim` is written directly from the paper's words, with its own copy of the map
(`Paper.T`), and never mentions `formal_claim`. `intended_correspondence` translates between
the two. The transcription still needs the author's approval (see `TRUTH_GATE.md`).

Claims of the paper that are *not* in `paper_claim`, and why:

* "Maximum stopping time on `{1, …, 10^6 − 1}` is 524, attained at 837799", with
  "A `T`-step is one application of `T`": as written this is false
  (`paper_claim_max_524_false`). The maximum `T`-stopping time is `329`, attained at `837799`
  (`max_stopping_T`); `524` is the maximum for the unaccelerated map `C` (`max_stopping_C`).
* "The inverse graph of `T` on a truncated window has 433 vertices and 432 edges": the paper
  does not define the window. The 433-vertex fragment is the inverse tree of the
  unaccelerated map `C` grown from `1` for 21 levels (`coral_C_tree`); no depth truncation of
  the inverse tree of `T` has 433 vertices.
* The measured mean `0.865312` is a floating-point measurement with no definition in the
  paper and is not formalized.
-/

namespace CollatzCensus

namespace Paper

/-- The paper's map: "`T(n) = n/2` if `n` even, `(3n + 1)/2` if `n` odd". -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- "`s` is the stopping time of `n`": `T^[s] n = 1`, and no earlier `T`-step reaches `1`. -/
def StoppingTime (n s : ℕ) : Prop := T^[s] n = 1 ∧ ∀ k < s, T^[k] n ≠ 1

end Paper

/-- **Paper claim** (two parts).

1. Section 1, item 1 and Proposition 3: "every `n < 10^6` reaches 1"; "Every positive integer
   `n < 10^6` reaches the cycle `{1, 2}` under `T`."
2. Section 4, Theorem 2: "The map `π_k : ℤ/2^kℤ → {0,1}^k` is a bijection for every
   `k = 1, …, 16`", with Definition 1: "`π_k(n) = (n, T(n), …, T^{k-1}(n)) mod 2`". A class in
   `ℤ/2^kℤ` is represented by its least non-negative residue; `Fin.ofNat 2 x` is `x mod 2`. -/
def paper_claim : Prop :=
  (∀ n : ℕ, 0 < n → n < 10 ^ 6 → ∃ k : ℕ, Paper.T^[k] n = 1) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ 16 →
    Function.Bijective (fun r : ZMod (2 ^ k) => fun i : Fin k =>
      Fin.ofNat 2 (Paper.T^[(i : ℕ)] r.val)))

/-- What the development proves, in its own vocabulary. -/
def formal_claim : Prop :=
  (∀ n, 0 < n → n < 10 ^ 6 → ∃ k, CollatzCensus.T^[k] n = 1) ∧
  (∀ k, 1 ≤ k → k ≤ 16 → Function.Bijective (fun r : ZMod (2 ^ k) => parityVec k r.val))

theorem paper_T_eq : Paper.T = CollatzCensus.T := by
  funext n; unfold Paper.T CollatzCensus.T; rfl

theorem cast_eq_parityVec (k n : ℕ) :
    (fun i : Fin k => Fin.ofNat 2 (Paper.T^[(i : ℕ)] n)) = parityVec k n := by
  funext i
  apply Fin.ext
  rw [paper_T_eq, Fin.val_ofNat]
  rfl

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  unfold formal_claim paper_claim
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨fun n h0 hn => ?_, fun k h1 h16 => ?_⟩
    · rw [paper_T_eq]; exact ha n h0 hn
    · have e : (fun r : ZMod (2 ^ k) => fun i : Fin k =>
          Fin.ofNat 2 (Paper.T^[(i : ℕ)] r.val)) =
          (fun r : ZMod (2 ^ k) => parityVec k r.val) := by
        funext r; exact cast_eq_parityVec k r.val
      rw [e]; exact hc k h1 h16
  · rintro ⟨ha, hc⟩
    refine ⟨fun n h0 hn => ?_, fun k h1 h16 => ?_⟩
    · rw [← paper_T_eq]; exact ha n h0 hn
    · have e : (fun r : ZMod (2 ^ k) => fun i : Fin k =>
          Fin.ofNat 2 (Paper.T^[(i : ℕ)] r.val)) =
          (fun r : ZMod (2 ^ k) => parityVec k r.val) := by
        funext r; exact cast_eq_parityVec k r.val
      rw [← e]; exact hc k h1 h16

theorem formal_claim_holds : formal_claim :=
  ⟨T_reaches_one, fun k _ _ => parityVec_bijective k⟩

/-- The paper claim, obtained through the lock. -/
theorem paper_claim_holds : paper_claim := intended_correspondence.mp formal_claim_holds

/-- The bijection holds for every `k`, not only `k ≤ 16` (Terras). -/
theorem parity_bijective_all_k (k : ℕ) :
    Function.Bijective (fun r : ZMod (2 ^ k) => fun i : Fin k =>
      Fin.ofNat 2 (Paper.T^[(i : ℕ)] r.val)) := by
  have e : (fun r : ZMod (2 ^ k) => fun i : Fin k =>
      Fin.ofNat 2 (Paper.T^[(i : ℕ)] r.val)) =
      (fun r : ZMod (2 ^ k) => parityVec k r.val) := by
    funext r; exact cast_eq_parityVec k r.val
  rw [e]; exact parityVec_bijective k

/-- Section 3, literally: "Maximum stopping time on `{1, …, 10^6 − 1}` is 524, attained at
837799", where a step is a `T`-step. -/
def paper_claim_max_524 : Prop :=
  (∀ n s, 0 < n → n < 10 ^ 6 → Paper.StoppingTime n s → s ≤ 524) ∧
  Paper.StoppingTime 837799 524

/-- The literal claim is false: `837799` takes `329` `T`-steps, not `524`. -/
theorem paper_claim_max_524_false : ¬ paper_claim_max_524 := by
  rintro ⟨_, h⟩
  have h' : IsDelay CollatzCensus.T 837799 524 := by
    unfold Paper.StoppingTime at h; rw [paper_T_eq] at h; exact h
  exact T_delay_837799_ne_524 h'

/-- The true statement for `T`: the maximum `T`-stopping time on the window is `329`, at
`837799`. -/
theorem max_stopping_T :
    (∀ n s, 0 < n → n < 10 ^ 6 → Paper.StoppingTime n s → s ≤ 329) ∧
    Paper.StoppingTime 837799 329 := by
  unfold Paper.StoppingTime
  rw [paper_T_eq]
  exact ⟨fun n s h0 hn hd => T_delay_le_329 n s h0 hn hd, T_delay_837799⟩

/-- The paper's figure `524` is the maximum stopping time of the unaccelerated map
`C n = n/2, 3n+1` on the window, attained at `837799`. -/
theorem max_stopping_C :
    (∀ n s, 0 < n → n < 10 ^ 6 → IsDelay C n s → s ≤ 524) ∧ IsDelay C 837799 524 :=
  ⟨C_delay_le_524, C_delay_837799⟩

/-- The coral fragment, as reconstructed: the inverse tree of `C` grown from `1` for 21
levels has 433 vertices, 432 edges, and is a tree. -/
theorem coral_C_tree :
    Nat.card coralVertices = 433 ∧ Nat.card coralGraph.edgeSet = 432 ∧ coralGraph.IsTree :=
  ⟨coralVertices_card, coralGraph_edge_card, coralGraph_isTree⟩

end CollatzCensus
