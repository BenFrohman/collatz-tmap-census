/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import CollatzCensus.Basic

/-!
# CollatzCensus.Coral

The coral fragment: the inverse tree of the unaccelerated Collatz map `C`, grown from `1`
for `21` levels. Its vertex set is `coralVertices = {n | ∃ k ≤ 21, C^[k] n = 1}` and its
edges are `{n, C n}` for every vertex `n ≠ 1` (the edge `1 → 4` that closes the trivial
cycle `1 → 4 → 2 → 1` is the one edge left out, exactly as in the predecessor rule
"`2m`, and `(m - 1)/3` when that is an odd integer `> 1`").

* `coralVertices_card : Nat.card coralVertices = 433`;
* `coralGraph_edge_card : Nat.card coralGraph.edgeSet = 432`;
* `coralGraph_isTree : coralGraph.IsTree`.

`parentGraph_isTree` is the general fact behind it: on a finite type, the graph of a parent
map that strictly lowers a rank away from a root is a tree with one fewer edge than vertices.
-/

namespace CollatzCensus

open SimpleGraph

section General

variable {V : Type*} (r : V) (p : V → V) (ρ : V → ℕ)

/-- The undirected graph with an edge `{v, p v}` for every `v ≠ r`. -/
abbrev parentGraph : SimpleGraph V := SimpleGraph.fromRel (fun a b => a ≠ r ∧ p a = b)

variable {r p ρ}

theorem parentGraph_reachable (hρ : ∀ v, v ≠ r → ρ (p v) < ρ v) (v : V) :
    (parentGraph r p).Reachable v r := by
  induction h : ρ v using Nat.strong_induction_on generalizing v with
  | _ d ih =>
    by_cases hv : v = r
    · rw [hv]
    · have hlt := hρ v hv
      have hadj : (parentGraph r p).Adj v (p v) := by
        rw [fromRel_adj]
        exact ⟨fun e => by rw [← e] at hlt; omega, Or.inl ⟨hv, rfl⟩⟩
      exact hadj.reachable.trans (ih (ρ (p v)) (by omega) (p v) rfl)

theorem parentGraph_connected (hρ : ∀ v, v ≠ r → ρ (p v) < ρ v) :
    (parentGraph r p).Connected := by
  haveI : Nonempty V := ⟨r⟩
  exact Connected.mk fun u v =>
    (parentGraph_reachable hρ u).trans (parentGraph_reachable hρ v).symm

/-- The edges are in bijection with the non-root vertices. -/
theorem parentGraph_edge_bijective (hρ : ∀ v, v ≠ r → ρ (p v) < ρ v) :
    Function.Bijective (fun v : {v : V // v ≠ r} =>
      (⟨s(v.1, p v.1), by
        rw [mem_edgeSet, fromRel_adj]
        exact ⟨fun e => by have := hρ v.1 v.2; rw [← e] at this; omega,
          Or.inl ⟨v.2, rfl⟩⟩⟩ : (parentGraph r p).edgeSet)) := by
  constructor
  · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    simp only [Subtype.mk.injEq, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · exfalso
      have a := hρ v hv
      have b := hρ w hw
      rw [h2] at a
      rw [← h1] at b
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, fromRel_adj] at he
      rcases he with ⟨_, ⟨ha, hab⟩ | ⟨hb, hba⟩⟩
      · exact ⟨⟨a, ha⟩, by simp [hab]⟩
      · exact ⟨⟨b, hb⟩, by simp [hba, Sym2.eq_swap]⟩

theorem parentGraph_edge_card [Finite V] (hρ : ∀ v, v ≠ r → ρ (p v) < ρ v) :
    Nat.card (parentGraph r p).edgeSet + 1 = Nat.card V := by
  classical
  rw [← Nat.card_eq_of_bijective _ (parentGraph_edge_bijective hρ)]
  haveI := Fintype.ofFinite V
  rw [← Nat.card_congr (Equiv.optionSubtypeNe r), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]

theorem parentGraph_isTree [Finite V] (hρ : ∀ v, v ≠ r → ρ (p v) < ρ v) :
    (parentGraph r p).IsTree :=
  isTree_iff_connected_and_card.mpr ⟨parentGraph_connected hρ, parentGraph_edge_card hρ⟩

end General

/-- The predecessors of `x` in the inverse tree of `C`: `2x`, and `(x - 1)/3` when that is an
odd integer `> 1`. -/
def predsC (x : ℕ) : List ℕ :=
  if (x - 1) % 3 = 0 ∧ 1 < (x - 1) / 3 ∧ (x - 1) / 3 % 2 = 1 then [2 * x, (x - 1) / 3]
  else [2 * x]

/-- Level `j` of the inverse tree of `C` grown from `1`. -/
def coralLevel : ℕ → List ℕ
  | 0 => [1]
  | j + 1 => (coralLevel j).flatMap predsC

/-- Levels `0, …, 21` of the inverse tree. -/
def coralList : List ℕ := (List.range 22).flatMap coralLevel

theorem C_iterate_zero (j : ℕ) : C^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; simpa [C] using ih

theorem mem_predsC {x m : ℕ} (hx : 1 ≤ x) : m ∈ predsC x ↔ C m = x ∧ m ≠ 1 := by
  unfold predsC C
  split_ifs with h1 h2 h2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
    constructor <;> intro h <;> omega

theorem pos_of_iterate_eq_one {m j : ℕ} (h : C^[j] m = 1) : 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0, C_iterate_zero] at h; omega
  · exact h0

theorem mem_coralLevel : ∀ j m, m ∈ coralLevel j ↔ IsDelay C m j := by
  intro j
  induction j with
  | zero =>
    intro m
    simp only [coralLevel, List.mem_singleton, IsDelay, Function.iterate_zero, id_eq]
    constructor
    · intro h; exact ⟨h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · intro h; exact h.1
  | succ j ih =>
    intro m
    simp only [coralLevel, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hm⟩
      have hd := (ih x).mp hx
      have hx1 : 1 ≤ x := pos_of_iterate_eq_one hd.1
      obtain ⟨hCm, hm1⟩ := (mem_predsC hx1).mp hm
      refine ⟨by rw [Function.iterate_succ_apply, hCm]; exact hd.1, ?_⟩
      intro k hk
      rcases k with _ | k
      · exact hm1
      · rw [Function.iterate_succ_apply, hCm]; exact hd.2 k (by omega)
    · rintro ⟨h1, h2⟩
      have hm1 : m ≠ 1 := h2 0 (by omega)
      have hd : IsDelay C (C m) j := by
        refine ⟨by rw [← Function.iterate_succ_apply]; exact h1, fun k hk => ?_⟩
        rw [← Function.iterate_succ_apply]; exact h2 (k + 1) (by omega)
      have hx1 : 1 ≤ C m := pos_of_iterate_eq_one hd.1
      exact ⟨C m, (ih _).mpr hd, (mem_predsC hx1).mpr ⟨rfl, hm1⟩⟩

/-- The vertex set of the coral fragment. -/
def coralVertices : Set ℕ := {n | ∃ k ≤ 21, C^[k] n = 1}

theorem mem_coralList (m : ℕ) : m ∈ coralList ↔ m ∈ coralVertices := by
  simp only [coralList, List.mem_flatMap, List.mem_range, mem_coralLevel, coralVertices,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hj, hd⟩; exact ⟨j, by omega, hd.1⟩
  · rintro ⟨k, hk, h1⟩
    have hex : ∃ k, C^[k] m = 1 := ⟨k, h1⟩
    refine ⟨Nat.find hex, by have := Nat.find_min' hex h1; omega, Nat.find_spec hex,
      fun i hi => Nat.find_min hex hi⟩

theorem coralList_nodup : coralList.Nodup := by decide +kernel

theorem coralList_length : coralList.length = 433 := by decide +kernel

theorem coralVertices_eq : coralVertices = (coralList.toFinset : Set ℕ) := by
  ext m; rw [List.coe_toFinset, Set.mem_setOf_eq, mem_coralList]

theorem coralVertices_card : Nat.card coralVertices = 433 := by
  rw [coralVertices_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup coralList_nodup, coralList_length]

instance : Finite coralVertices := by
  rw [coralVertices_eq]; exact Finset.finite_toSet _

/-- The coral graph: an edge `{n, C n}` for every vertex `n ≠ 1`. -/
def coralGraph : SimpleGraph coralVertices :=
  SimpleGraph.fromRel (fun a b => a.1 ≠ 1 ∧ C a.1 = b.1)

theorem C_mem_coralVertices {n : ℕ} (hn : n ∈ coralVertices) : C n ∈ coralVertices := by
  obtain ⟨k, hk, h1⟩ := hn
  by_cases h : n = 1
  · subst h; exact ⟨2, by norm_num, by decide⟩
  · rcases k with _ | k
    · exact absurd h1 h
    · exact ⟨k, by omega, by rw [← Function.iterate_succ_apply]; exact h1⟩

/-- The root `1` of the coral fragment. -/
def coralRoot : coralVertices := ⟨1, 0, by norm_num, rfl⟩

/-- The parent map `n ↦ C n` on the coral fragment. -/
def coralParent (v : coralVertices) : coralVertices := ⟨C v.1, C_mem_coralVertices v.2⟩

/-- The stopping time of a vertex, used as the rank. -/
noncomputable def coralRank (v : coralVertices) : ℕ :=
  Nat.find (⟨_, v.2.choose_spec.2⟩ : ∃ k, C^[k] v.1 = 1)

theorem coralRank_lt (v : coralVertices) (hv : v ≠ coralRoot) :
    coralRank (coralParent v) < coralRank v := by
  have hv1 : v.1 ≠ 1 := fun e => hv (Subtype.ext e)
  unfold coralRank
  set h0 : ∃ k, C^[k] v.1 = 1 := ⟨_, v.2.choose_spec.2⟩
  have hs := Nat.find_spec h0
  have hne : Nat.find h0 ≠ 0 := by
    intro e; rw [e] at hs; exact hv1 hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hp : C^[d] (coralParent v).1 = 1 := by
    show C^[d] (C v.1) = 1
    rw [← Function.iterate_succ_apply, ← hd]; exact hs
  have := Nat.find_min' (⟨_, (coralParent v).2.choose_spec.2⟩ : ∃ k, C^[k] (coralParent v).1 = 1) hp
  omega

theorem coralGraph_eq : coralGraph = parentGraph coralRoot coralParent := by
  unfold coralGraph parentGraph
  congr
  funext a b
  simp only [coralRoot, coralParent, ne_eq, Subtype.ext_iff]

theorem coralGraph_isTree : coralGraph.IsTree := by
  rw [coralGraph_eq]; exact parentGraph_isTree coralRank_lt

theorem coralGraph_edge_card : Nat.card coralGraph.edgeSet = 432 := by
  have h := parentGraph_edge_card coralRank_lt
  rw [← coralGraph_eq, coralVertices_card] at h
  omega

end CollatzCensus
