/-
Copyright (c) 2026 Benjamin Stanley Frohman. Released under Apache 2.0 license.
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

Paper: version 1.1 (corrected), Section 2 "Machine-checked results (Lean 4, official CI)".

* source of the section: `paper/machine-checked.tex`, sha256
  `50c85d513604e00c6255dd8780111be52672071d41c69dd3e619e39f20895be4`;
* full source: `paper/Frohman_Collatz_Census_2026.tex`, sha256
  `c4039ef3396995df013eb6e8dcc74f4783ed348f57b1264e67a8641c875e4709`;
* PDF: `paper/Frohman_Collatz_Census_2026.pdf`, sha256
  `076ac0a947b60805541747791ec29725b5facc81bba59ce1bddde6c6de7f398c`.

`paper_claim` transcribes Definitions 2.1–2.4 and Theorems 2.5–2.13 of that section, one
conjunct per theorem, with its own copies of the definitions (`Paper.T`, `Paper.C`,
`Paper.StoppingTime`, `Paper.parity`, `Paper.V`, `Paper.G`, `Paper.IsRecord`). It never
mentions `formal_claim`. `intended_correspondence` translates between the two by rewriting
each paper definition into the development's definition.

**Approved** by Benjamin Stanley Frohman (chat 2026-12-02 03:15 CT: "Yes approve for your entire
plan"); `truth-gate.lock.json` has `"approved": true`.

Not in `paper_claim`, because the paper marks them as not machine-checked (Section 3): the
heuristic scale `√3/2`, the measured mean `0.865312`, and the height densities.
-/

namespace CollatzCensus

namespace Paper

/-- Definition 2.1: "`T(n) = n/2` if `n mod 2 = 0`, `⌊(3n+1)/2⌋` if `n mod 2 = 1`". -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Definition 2.1: "`C(n) = n/2` if `n mod 2 = 0`, `3n+1` if `n mod 2 = 1`". -/
def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Definition 2.2: "`s` is the stopping time of `n` under `f` if `f^s(n) = 1` and
`f^j(n) ≠ 1` for every `j < s`." -/
def StoppingTime (f : ℕ → ℕ) (n s : ℕ) : Prop := f^[s] n = 1 ∧ ∀ j < s, f^[j] n ≠ 1

/-- Definition 2.3: "`π_k(r) = (T^i(r̄) mod 2)_{0 ≤ i < k}`", `r̄` the least non-negative
representative of `r ∈ ℤ/2^kℤ`. -/
def parity (k : ℕ) (r : ZMod (2 ^ k)) : Fin k → Fin 2 :=
  fun i => Fin.ofNat 2 (Paper.T^[(i : ℕ)] r.val)

/-- Definition 2.4: "`V = {n ∈ ℕ : C^j(n) = 1 for some j ≤ 21}`". -/
def V : Set ℕ := {n | ∃ j ≤ 21, Paper.C^[j] n = 1}

/-- Definition 2.4: "distinct `a, b ∈ V` are adjacent if and only if (`a ≠ 1` and `C(a) = b`)
or (`b ≠ 1` and `C(b) = a`)". -/
def G : SimpleGraph V := SimpleGraph.fromRel (fun a b => a.1 ≠ 1 ∧ Paper.C a.1 = b.1)

/-- Theorem 2.9: "`s` is the stopping time of `n` under `C`, and for every `m` with
`0 < m < n` there is `k < s` with `C^k(m) = 1`". -/
def IsRecord (f : ℕ → ℕ) (n s : ℕ) : Prop :=
  StoppingTime f n s ∧ ∀ m, 0 < m → m < n → ∃ k < s, f^[k] m = 1

end Paper

/-- **Paper claim**: Theorems 2.5–2.13 of Section 2, verbatim from `paper/machine-checked.tex`.

* 2.5: "For every `n` with `0<n<10^6` there is `k` with `T^{k}(n)=1`, and there is `k` with
  `C^{k}(n)=1`."
* 2.6: "For every `k∈ℕ`, the map `π_k : ℤ/2^kℤ → {0,1}^k` is a bijection."
* 2.7: "For every `n` with `0<n<10^6` and every `s`, if `s` is the stopping time of `n` under
  `C`, then `s≤524`. The stopping time of `837799` under `C` is `524`."
* 2.8: "For every `n` with `0<n<10^6` and every `s`, if `s` is the stopping time of `n` under
  `T`, then `s≤329`. The stopping time of `837799` under `T` is `329`."
* 2.9: "For each pair `(n,s)` in `(216367,385)`, `(230631,442)`, `(410011,448)`, `(511935,469)`,
  `(626331,508)`, `(837799,524)`: `s` is the stopping time of `n` under `C`, and for every `m`
  with `0<m<n` there is `k<s` with `C^{k}(m)=1`."
* 2.10: "The stopping time of `27` under `C` is `111`; `C^{k}(27)≤9232` for every `k≤111`; and
  `C^{77}(27)=9232`."
* 2.11: "The stopping time of `27` under `T` is `70`; `T^{k}(27)≤4616` for every `k≤70`; and
  `T^{45}(27)=4616`."
* 2.12: "`V` has `433` elements, `G` has `432` edges, and `G` is a tree."
* 2.13: "`524` is not the stopping time of `837799` under `T`, and `111` is not the stopping
  time of `27` under `T`." -/
def paper_claim : Prop :=
  -- Theorem 2.5
  (∀ n : ℕ, 0 < n → n < 10 ^ 6 → ∃ k : ℕ, Paper.T^[k] n = 1) ∧
  (∀ n : ℕ, 0 < n → n < 10 ^ 6 → ∃ k : ℕ, Paper.C^[k] n = 1) ∧
  -- Theorem 2.6
  (∀ k : ℕ, Function.Bijective (Paper.parity k)) ∧
  -- Theorem 2.7
  ((∀ n s : ℕ, 0 < n → n < 10 ^ 6 → Paper.StoppingTime Paper.C n s → s ≤ 524) ∧
    Paper.StoppingTime Paper.C 837799 524) ∧
  -- Theorem 2.8
  ((∀ n s : ℕ, 0 < n → n < 10 ^ 6 → Paper.StoppingTime Paper.T n s → s ≤ 329) ∧
    Paper.StoppingTime Paper.T 837799 329) ∧
  -- Theorem 2.9
  (Paper.IsRecord Paper.C 216367 385 ∧ Paper.IsRecord Paper.C 230631 442 ∧
    Paper.IsRecord Paper.C 410011 448 ∧ Paper.IsRecord Paper.C 511935 469 ∧
    Paper.IsRecord Paper.C 626331 508 ∧ Paper.IsRecord Paper.C 837799 524) ∧
  -- Theorem 2.10
  (Paper.StoppingTime Paper.C 27 111 ∧ (∀ k ≤ 111, Paper.C^[k] 27 ≤ 9232) ∧
    Paper.C^[77] 27 = 9232) ∧
  -- Theorem 2.11
  (Paper.StoppingTime Paper.T 27 70 ∧ (∀ k ≤ 70, Paper.T^[k] 27 ≤ 4616) ∧
    Paper.T^[45] 27 = 4616) ∧
  -- Theorem 2.12
  (Nat.card Paper.V = 433 ∧ Nat.card Paper.G.edgeSet = 432 ∧ Paper.G.IsTree) ∧
  -- Theorem 2.13
  (¬ Paper.StoppingTime Paper.T 837799 524 ∧ ¬ Paper.StoppingTime Paper.T 27 111)

/-- What the development proves, in its own vocabulary. -/
def formal_claim : Prop :=
  (∀ n : ℕ, 0 < n → n < 10 ^ 6 → ∃ k : ℕ, T^[k] n = 1) ∧
  (∀ n : ℕ, 0 < n → n < 10 ^ 6 → ∃ k : ℕ, C^[k] n = 1) ∧
  (∀ k : ℕ, Function.Bijective (fun r : ZMod (2 ^ k) => parityVec k r.val)) ∧
  ((∀ n s : ℕ, 0 < n → n < 10 ^ 6 → IsDelay C n s → s ≤ 524) ∧ IsDelay C 837799 524) ∧
  ((∀ n s : ℕ, 0 < n → n < 10 ^ 6 → IsDelay T n s → s ≤ 329) ∧ IsDelay T 837799 329) ∧
  ((IsDelay C 216367 385 ∧ ∀ m, 0 < m → m < 216367 → ∃ k < 385, C^[k] m = 1) ∧
    (IsDelay C 230631 442 ∧ ∀ m, 0 < m → m < 230631 → ∃ k < 442, C^[k] m = 1) ∧
    (IsDelay C 410011 448 ∧ ∀ m, 0 < m → m < 410011 → ∃ k < 448, C^[k] m = 1) ∧
    (IsDelay C 511935 469 ∧ ∀ m, 0 < m → m < 511935 → ∃ k < 469, C^[k] m = 1) ∧
    (IsDelay C 626331 508 ∧ ∀ m, 0 < m → m < 626331 → ∃ k < 508, C^[k] m = 1) ∧
    (IsDelay C 837799 524 ∧ ∀ m, 0 < m → m < 837799 → ∃ k < 524, C^[k] m = 1)) ∧
  (IsDelay C 27 111 ∧ (∀ k ≤ 111, C^[k] 27 ≤ 9232) ∧ C^[77] 27 = 9232) ∧
  (IsDelay T 27 70 ∧ (∀ k ≤ 70, T^[k] 27 ≤ 4616) ∧ T^[45] 27 = 4616) ∧
  (Nat.card coralVertices = 433 ∧ Nat.card coralGraph.edgeSet = 432 ∧ coralGraph.IsTree) ∧
  (¬ IsDelay T 837799 524 ∧ ¬ IsDelay T 27 111)

theorem paper_T_eq : Paper.T = CollatzCensus.T := by
  funext n; unfold Paper.T CollatzCensus.T; rfl

theorem paper_C_eq : Paper.C = CollatzCensus.C := by
  funext n; unfold Paper.C CollatzCensus.C; rfl

theorem paper_stop_eq : Paper.StoppingTime = IsDelay := by
  funext f n s; unfold Paper.StoppingTime IsDelay; rfl

theorem cast_eq_parityVec (k n : ℕ) :
    (fun i : Fin k => Fin.ofNat 2 (Paper.T^[(i : ℕ)] n)) = parityVec k n := by
  funext i
  apply Fin.ext
  rw [paper_T_eq, Fin.val_ofNat]
  rfl

theorem paper_parity_eq : Paper.parity = fun k (r : ZMod (2 ^ k)) => parityVec k r.val := by
  funext k r
  unfold Paper.parity
  exact cast_eq_parityVec k r.val

/-- The coral statement of the paper is the coral statement of the development: the vertex set
and the graph are built from `Paper.C`, which is `C`. -/
theorem paper_coral_eq :
    (Nat.card Paper.V = 433 ∧ Nat.card Paper.G.edgeSet = 432 ∧ Paper.G.IsTree) =
    (Nat.card coralVertices = 433 ∧ Nat.card coralGraph.edgeSet = 432 ∧
      coralGraph.IsTree) := by
  first
    | rfl
    | simp only [Paper.G, Paper.V, Paper.C, coralGraph, coralVertices, C]

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  unfold paper_claim formal_claim Paper.IsRecord
  rw [paper_coral_eq, paper_parity_eq, paper_stop_eq, paper_T_eq, paper_C_eq]

/-- The coral fragment: the inverse tree of `C` grown from `1` for 21 levels has 433 vertices,
432 edges, and is a tree. -/
theorem coral_C_tree :
    Nat.card coralVertices = 433 ∧ Nat.card coralGraph.edgeSet = 432 ∧ coralGraph.IsTree :=
  ⟨coralVertices_card, coralGraph_edge_card, coralGraph_isTree⟩

theorem formal_claim_holds : formal_claim :=
  ⟨T_reaches_one, C_reaches_one, parityVec_bijective,
    ⟨C_delay_le_524, C_delay_837799⟩, ⟨T_delay_le_329, T_delay_837799⟩,
    ⟨C_record_216367, C_record_230631, C_record_410011, C_record_511935, C_record_626331,
      C_record_837799⟩,
    C_seed_27, T_seed_27, coral_C_tree, T_delay_837799_ne_524, T_delay_27_ne_111⟩

/-- The paper claim, obtained through the lock. -/
theorem paper_claim_holds : paper_claim := intended_correspondence.mp formal_claim_holds

/-- Theorem 2.6 on its own: the bijection holds for every `k` (Terras). -/
theorem parity_bijective_all_k (k : ℕ) : Function.Bijective (Paper.parity k) := by
  rw [paper_parity_eq]
  exact parityVec_bijective k

/-- Version 1.0, Section 3, literally: "Maximum stopping time on `{1, …, 10^6 − 1}` is 524,
attained at 837799", where a step is a `T`-step. -/
def paper_claim_max_524 : Prop :=
  (∀ n s, 0 < n → n < 10 ^ 6 → Paper.StoppingTime Paper.T n s → s ≤ 524) ∧
  Paper.StoppingTime Paper.T 837799 524

/-- The version 1.0 claim is false: `837799` takes `329` `T`-steps, not `524`. -/
theorem paper_claim_max_524_false : ¬ paper_claim_max_524 := by
  rintro ⟨_, h⟩
  rw [paper_stop_eq, paper_T_eq] at h
  exact T_delay_837799_ne_524 h

/-- Theorem 2.8: the maximum `T`-stopping time on the window is `329`, at `837799`. -/
theorem max_stopping_T :
    (∀ n s, 0 < n → n < 10 ^ 6 → Paper.StoppingTime Paper.T n s → s ≤ 329) ∧
    Paper.StoppingTime Paper.T 837799 329 := by
  rw [paper_stop_eq, paper_T_eq]
  exact ⟨T_delay_le_329, T_delay_837799⟩

/-- Theorem 2.7: the maximum stopping time of `C` on the window is `524`, at `837799`. -/
theorem max_stopping_C :
    (∀ n s, 0 < n → n < 10 ^ 6 → IsDelay C n s → s ≤ 524) ∧ IsDelay C 837799 524 :=
  ⟨C_delay_le_524, C_delay_837799⟩

end CollatzCensus
