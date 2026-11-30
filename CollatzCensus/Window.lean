/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import CollatzCensus.Basic
import CollatzCensus.Checker
import CollatzCensus.Stair
import CollatzCensus.ChunksT.Part0
import CollatzCensus.ChunksT.Part1
import CollatzCensus.ChunksT.Part2
import CollatzCensus.ChunksT.Part3
import CollatzCensus.ChunksT.Part4
import CollatzCensus.ChunksT.Part5
import CollatzCensus.ChunksT.Part6
import CollatzCensus.ChunksT.Part7
import CollatzCensus.ChunksT.Part8
import CollatzCensus.ChunksT.Part9
import CollatzCensus.ChunksC.Part0
import CollatzCensus.ChunksC.Part1
import CollatzCensus.ChunksC.Part2
import CollatzCensus.ChunksC.Part3
import CollatzCensus.ChunksC.Part4
import CollatzCensus.ChunksC.Part5
import CollatzCensus.ChunksC.Part6
import CollatzCensus.ChunksC.Part7
import CollatzCensus.ChunksC.Part8
import CollatzCensus.ChunksC.Part9

/-!
# CollatzCensus.Window

The census of the window `0 < n < 10^6`, for the accelerated map `T` and for the
unaccelerated map `C`.

* `T_reaches_one`: every `0 < n < 10^6` reaches `1` under `T`.
* `T_stopping_le_329`, `T_delay_837799`: the maximum `T`-stopping time on the window is
  `329`, attained at `837799`. `T_records` lists all 44 delay records of `T` on the window.
* `C_reaches_one`, `C_stopping_le_524`, `C_delay_837799`: the maximum `C`-stopping time on the
  window is `524`, attained at `837799`; `C_records` lists all 44 delay records of `C`
  (its tail is the paper's table `216367 385, …, 837799 524`).
* `T_delay_837799_ne_524`, `T_delay_27_ne_111`: the paper's figures `524` and `111` are not
  `T`-step counts (they are `C`-step counts: `C_delay_837799`, `C_seed_27`).

Each block of `10^4` seeds is checked by the kernel (`decide +kernel`) in the `Chunks*`
modules; `CollatzCensus.Checker` turns the checks into these statements.
-/

namespace CollatzCensus

open Kernel

/-- All 100 blocks of `10^4` seeds for `T`. -/
theorem blocksT : ∀ c < 100, allCheck stepT RT 1000 (c * 10000) 10000 = true :=
  fun c hc =>
  match c, hc with
  | 0, _ => chunkT_0
  | 1, _ => chunkT_1
  | 2, _ => chunkT_2
  | 3, _ => chunkT_3
  | 4, _ => chunkT_4
  | 5, _ => chunkT_5
  | 6, _ => chunkT_6
  | 7, _ => chunkT_7
  | 8, _ => chunkT_8
  | 9, _ => chunkT_9
  | 10, _ => chunkT_10
  | 11, _ => chunkT_11
  | 12, _ => chunkT_12
  | 13, _ => chunkT_13
  | 14, _ => chunkT_14
  | 15, _ => chunkT_15
  | 16, _ => chunkT_16
  | 17, _ => chunkT_17
  | 18, _ => chunkT_18
  | 19, _ => chunkT_19
  | 20, _ => chunkT_20
  | 21, _ => chunkT_21
  | 22, _ => chunkT_22
  | 23, _ => chunkT_23
  | 24, _ => chunkT_24
  | 25, _ => chunkT_25
  | 26, _ => chunkT_26
  | 27, _ => chunkT_27
  | 28, _ => chunkT_28
  | 29, _ => chunkT_29
  | 30, _ => chunkT_30
  | 31, _ => chunkT_31
  | 32, _ => chunkT_32
  | 33, _ => chunkT_33
  | 34, _ => chunkT_34
  | 35, _ => chunkT_35
  | 36, _ => chunkT_36
  | 37, _ => chunkT_37
  | 38, _ => chunkT_38
  | 39, _ => chunkT_39
  | 40, _ => chunkT_40
  | 41, _ => chunkT_41
  | 42, _ => chunkT_42
  | 43, _ => chunkT_43
  | 44, _ => chunkT_44
  | 45, _ => chunkT_45
  | 46, _ => chunkT_46
  | 47, _ => chunkT_47
  | 48, _ => chunkT_48
  | 49, _ => chunkT_49
  | 50, _ => chunkT_50
  | 51, _ => chunkT_51
  | 52, _ => chunkT_52
  | 53, _ => chunkT_53
  | 54, _ => chunkT_54
  | 55, _ => chunkT_55
  | 56, _ => chunkT_56
  | 57, _ => chunkT_57
  | 58, _ => chunkT_58
  | 59, _ => chunkT_59
  | 60, _ => chunkT_60
  | 61, _ => chunkT_61
  | 62, _ => chunkT_62
  | 63, _ => chunkT_63
  | 64, _ => chunkT_64
  | 65, _ => chunkT_65
  | 66, _ => chunkT_66
  | 67, _ => chunkT_67
  | 68, _ => chunkT_68
  | 69, _ => chunkT_69
  | 70, _ => chunkT_70
  | 71, _ => chunkT_71
  | 72, _ => chunkT_72
  | 73, _ => chunkT_73
  | 74, _ => chunkT_74
  | 75, _ => chunkT_75
  | 76, _ => chunkT_76
  | 77, _ => chunkT_77
  | 78, _ => chunkT_78
  | 79, _ => chunkT_79
  | 80, _ => chunkT_80
  | 81, _ => chunkT_81
  | 82, _ => chunkT_82
  | 83, _ => chunkT_83
  | 84, _ => chunkT_84
  | 85, _ => chunkT_85
  | 86, _ => chunkT_86
  | 87, _ => chunkT_87
  | 88, _ => chunkT_88
  | 89, _ => chunkT_89
  | 90, _ => chunkT_90
  | 91, _ => chunkT_91
  | 92, _ => chunkT_92
  | 93, _ => chunkT_93
  | 94, _ => chunkT_94
  | 95, _ => chunkT_95
  | 96, _ => chunkT_96
  | 97, _ => chunkT_97
  | 98, _ => chunkT_98
  | 99, _ => chunkT_99
  | _ + 100, h => absurd h (by omega)

/-- Every `0 < n < 10^6` reaches `1` under `T` within `RT n` steps. -/
theorem T_census : ∀ n, 0 < n → n < 10 ^ 6 → ∃ k ≤ RT n, T^[k] n = 1 := by
  have h := census_of_checks stepT RT 1000 (100 * 10000)
    (checks_of_blocks stepT RT 1000 10000 100 (by norm_num) blocksT)
  rw [stepT_eq] at h
  intro n h0 hn
  exact h n h0 (by norm_num at hn ⊢; omega)

theorem RT_le : ∀ x, RT x ≤ 329 := by
  intro x
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- Every `0 < n < 10^6` reaches `1` under `T`. -/
theorem T_reaches_one : ∀ n, 0 < n → n < 10 ^ 6 → ∃ k, T^[k] n = 1 := by
  intro n h0 hn
  obtain ⟨k, _, hk⟩ := T_census n h0 hn
  exact ⟨k, hk⟩

/-- Every `0 < n < 10^6` reaches `1` under `T` within `329` steps. -/
theorem T_stopping_le_329 : ∀ n, 0 < n → n < 10 ^ 6 → ∃ k ≤ 329, T^[k] n = 1 := by
  intro n h0 hn
  obtain ⟨k, hk, h1⟩ := T_census n h0 hn
  exact ⟨k, le_trans hk (RT_le n), h1⟩

/-- The stopping time of every `0 < n < 10^6` under `T` is at most `329`. -/
theorem T_delay_le_329 : ∀ n s, 0 < n → n < 10 ^ 6 → IsDelay T n s → s ≤ 329 := by
  intro n s h0 hn hd
  obtain ⟨k, hk, h1⟩ := T_stopping_le_329 n h0 hn
  by_contra hlt
  exact hd.2 k (by omega) h1

theorem T_delay_1 : IsDelay T 1 0 := ⟨by decide +kernel, by decide +kernel⟩

theorem T_delay_2 : IsDelay T 2 1 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_2 : ∀ x, x < 2 → RT x < 1 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(2, 1)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_2 : IsDelay T 2 1 ∧ ∀ m, 0 < m → m < 2 → ∃ k < 1, T^[k] m = 1 := by
  refine ⟨T_delay_2, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_2 m hm), h1⟩

theorem T_delay_3 : IsDelay T 3 5 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_3 : ∀ x, x < 3 → RT x < 5 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(3, 5)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_3 : IsDelay T 3 5 ∧ ∀ m, 0 < m → m < 3 → ∃ k < 5, T^[k] m = 1 := by
  refine ⟨T_delay_3, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_3 m hm), h1⟩

theorem T_delay_6 : IsDelay T 6 6 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_6 : ∀ x, x < 6 → RT x < 6 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(6, 6)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_6 : IsDelay T 6 6 ∧ ∀ m, 0 < m → m < 6 → ∃ k < 6, T^[k] m = 1 := by
  refine ⟨T_delay_6, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_6 m hm), h1⟩

theorem T_delay_7 : IsDelay T 7 11 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_7 : ∀ x, x < 7 → RT x < 11 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(7, 11)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_7 : IsDelay T 7 11 ∧ ∀ m, 0 < m → m < 7 → ∃ k < 11, T^[k] m = 1 := by
  refine ⟨T_delay_7, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_7 m hm), h1⟩

theorem T_delay_9 : IsDelay T 9 13 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_9 : ∀ x, x < 9 → RT x < 13 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(9, 13)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_9 : IsDelay T 9 13 ∧ ∀ m, 0 < m → m < 9 → ∃ k < 13, T^[k] m = 1 := by
  refine ⟨T_delay_9, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_9 m hm), h1⟩

theorem T_delay_18 : IsDelay T 18 14 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_18 : ∀ x, x < 18 → RT x < 14 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(18, 14)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_18 : IsDelay T 18 14 ∧ ∀ m, 0 < m → m < 18 → ∃ k < 14, T^[k] m = 1 := by
  refine ⟨T_delay_18, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_18 m hm), h1⟩

theorem T_delay_25 : IsDelay T 25 16 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_25 : ∀ x, x < 25 → RT x < 16 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(25, 16)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_25 : IsDelay T 25 16 ∧ ∀ m, 0 < m → m < 25 → ∃ k < 16, T^[k] m = 1 := by
  refine ⟨T_delay_25, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_25 m hm), h1⟩

theorem T_delay_27 : IsDelay T 27 70 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_27 : ∀ x, x < 27 → RT x < 70 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(27, 70)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_27 : IsDelay T 27 70 ∧ ∀ m, 0 < m → m < 27 → ∃ k < 70, T^[k] m = 1 := by
  refine ⟨T_delay_27, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_27 m hm), h1⟩

theorem T_delay_54 : IsDelay T 54 71 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_54 : ∀ x, x < 54 → RT x < 71 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(54, 71)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_54 : IsDelay T 54 71 ∧ ∀ m, 0 < m → m < 54 → ∃ k < 71, T^[k] m = 1 := by
  refine ⟨T_delay_54, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_54 m hm), h1⟩

theorem T_delay_73 : IsDelay T 73 73 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_73 : ∀ x, x < 73 → RT x < 73 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(73, 73)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_73 : IsDelay T 73 73 ∧ ∀ m, 0 < m → m < 73 → ∃ k < 73, T^[k] m = 1 := by
  refine ⟨T_delay_73, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_73 m hm), h1⟩

theorem T_delay_97 : IsDelay T 97 75 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_97 : ∀ x, x < 97 → RT x < 75 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(97, 75)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_97 : IsDelay T 97 75 ∧ ∀ m, 0 < m → m < 97 → ∃ k < 75, T^[k] m = 1 := by
  refine ⟨T_delay_97, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_97 m hm), h1⟩

theorem T_delay_129 : IsDelay T 129 77 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_129 : ∀ x, x < 129 → RT x < 77 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(129, 77)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_129 : IsDelay T 129 77 ∧ ∀ m, 0 < m → m < 129 → ∃ k < 77, T^[k] m = 1 := by
  refine ⟨T_delay_129, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_129 m hm), h1⟩

theorem T_delay_171 : IsDelay T 171 79 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_171 : ∀ x, x < 171 → RT x < 79 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(171, 79)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_171 : IsDelay T 171 79 ∧ ∀ m, 0 < m → m < 171 → ∃ k < 79, T^[k] m = 1 := by
  refine ⟨T_delay_171, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_171 m hm), h1⟩

theorem T_delay_231 : IsDelay T 231 81 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_231 : ∀ x, x < 231 → RT x < 81 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(231, 81)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_231 : IsDelay T 231 81 ∧ ∀ m, 0 < m → m < 231 → ∃ k < 81, T^[k] m = 1 := by
  refine ⟨T_delay_231, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_231 m hm), h1⟩

theorem T_delay_313 : IsDelay T 313 83 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_313 : ∀ x, x < 313 → RT x < 83 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(313, 83)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_313 : IsDelay T 313 83 ∧ ∀ m, 0 < m → m < 313 → ∃ k < 83, T^[k] m = 1 := by
  refine ⟨T_delay_313, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_313 m hm), h1⟩

theorem T_delay_327 : IsDelay T 327 91 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_327 : ∀ x, x < 327 → RT x < 91 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(327, 91)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_327 : IsDelay T 327 91 ∧ ∀ m, 0 < m → m < 327 → ∃ k < 91, T^[k] m = 1 := by
  refine ⟨T_delay_327, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_327 m hm), h1⟩

theorem T_delay_649 : IsDelay T 649 92 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_649 : ∀ x, x < 649 → RT x < 92 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(649, 92)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_649 : IsDelay T 649 92 ∧ ∀ m, 0 < m → m < 649 → ∃ k < 92, T^[k] m = 1 := by
  refine ⟨T_delay_649, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_649 m hm), h1⟩

theorem T_delay_703 : IsDelay T 703 108 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_703 : ∀ x, x < 703 → RT x < 108 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(703, 108)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_703 : IsDelay T 703 108 ∧ ∀ m, 0 < m → m < 703 → ∃ k < 108, T^[k] m = 1 := by
  refine ⟨T_delay_703, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_703 m hm), h1⟩

theorem T_delay_871 : IsDelay T 871 113 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_871 : ∀ x, x < 871 → RT x < 113 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(871, 113)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_871 : IsDelay T 871 113 ∧ ∀ m, 0 < m → m < 871 → ∃ k < 113, T^[k] m = 1 := by
  refine ⟨T_delay_871, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_871 m hm), h1⟩

theorem T_delay_1161 : IsDelay T 1161 115 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_1161 : ∀ x, x < 1161 → RT x < 115 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(1161, 115)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_1161 : IsDelay T 1161 115 ∧ ∀ m, 0 < m → m < 1161 → ∃ k < 115, T^[k] m = 1 := by
  refine ⟨T_delay_1161, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_1161 m hm), h1⟩

theorem T_delay_2223 : IsDelay T 2223 116 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_2223 : ∀ x, x < 2223 → RT x < 116 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(2223, 116)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_2223 : IsDelay T 2223 116 ∧ ∀ m, 0 < m → m < 2223 → ∃ k < 116, T^[k] m = 1 := by
  refine ⟨T_delay_2223, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_2223 m hm), h1⟩

theorem T_delay_2463 : IsDelay T 2463 132 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_2463 : ∀ x, x < 2463 → RT x < 132 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(2463, 132)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_2463 : IsDelay T 2463 132 ∧ ∀ m, 0 < m → m < 2463 → ∃ k < 132, T^[k] m = 1 := by
  refine ⟨T_delay_2463, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_2463 m hm), h1⟩

theorem T_delay_2919 : IsDelay T 2919 137 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_2919 : ∀ x, x < 2919 → RT x < 137 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(2919, 137)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_2919 : IsDelay T 2919 137 ∧ ∀ m, 0 < m → m < 2919 → ∃ k < 137, T^[k] m = 1 := by
  refine ⟨T_delay_2919, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_2919 m hm), h1⟩

theorem T_delay_3711 : IsDelay T 3711 150 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_3711 : ∀ x, x < 3711 → RT x < 150 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(3711, 150)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_3711 : IsDelay T 3711 150 ∧ ∀ m, 0 < m → m < 3711 → ∃ k < 150, T^[k] m = 1 := by
  refine ⟨T_delay_3711, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_3711 m hm), h1⟩

theorem T_delay_6171 : IsDelay T 6171 165 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_6171 : ∀ x, x < 6171 → RT x < 165 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(6171, 165)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_6171 : IsDelay T 6171 165 ∧ ∀ m, 0 < m → m < 6171 → ∃ k < 165, T^[k] m = 1 := by
  refine ⟨T_delay_6171, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_6171 m hm), h1⟩

theorem T_delay_10971 : IsDelay T 10971 169 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_10971 : ∀ x, x < 10971 → RT x < 169 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(10971, 169)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_10971 : IsDelay T 10971 169 ∧ ∀ m, 0 < m → m < 10971 → ∃ k < 169, T^[k] m = 1 := by
  refine ⟨T_delay_10971, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_10971 m hm), h1⟩

theorem T_delay_13255 : IsDelay T 13255 174 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_13255 : ∀ x, x < 13255 → RT x < 174 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(13255, 174)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_13255 : IsDelay T 13255 174 ∧ ∀ m, 0 < m → m < 13255 → ∃ k < 174, T^[k] m = 1 := by
  refine ⟨T_delay_13255, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_13255 m hm), h1⟩

theorem T_delay_17647 : IsDelay T 17647 176 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_17647 : ∀ x, x < 17647 → RT x < 176 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(17647, 176)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_17647 : IsDelay T 17647 176 ∧ ∀ m, 0 < m → m < 17647 → ∃ k < 176, T^[k] m = 1 := by
  refine ⟨T_delay_17647, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_17647 m hm), h1⟩

theorem T_delay_23529 : IsDelay T 23529 178 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_23529 : ∀ x, x < 23529 → RT x < 178 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(23529, 178)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_23529 : IsDelay T 23529 178 ∧ ∀ m, 0 < m → m < 23529 → ∃ k < 178, T^[k] m = 1 := by
  refine ⟨T_delay_23529, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_23529 m hm), h1⟩

theorem T_delay_26623 : IsDelay T 26623 194 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_26623 : ∀ x, x < 26623 → RT x < 194 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(26623, 194)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_26623 : IsDelay T 26623 194 ∧ ∀ m, 0 < m → m < 26623 → ∃ k < 194, T^[k] m = 1 := by
  refine ⟨T_delay_26623, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_26623 m hm), h1⟩

theorem T_delay_34239 : IsDelay T 34239 196 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_34239 : ∀ x, x < 34239 → RT x < 196 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(34239, 196)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_34239 : IsDelay T 34239 196 ∧ ∀ m, 0 < m → m < 34239 → ∃ k < 196, T^[k] m = 1 := by
  refine ⟨T_delay_34239, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_34239 m hm), h1⟩

theorem T_delay_35655 : IsDelay T 35655 204 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_35655 : ∀ x, x < 35655 → RT x < 204 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(35655, 204)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_35655 : IsDelay T 35655 204 ∧ ∀ m, 0 < m → m < 35655 → ∃ k < 204, T^[k] m = 1 := by
  refine ⟨T_delay_35655, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_35655 m hm), h1⟩

theorem T_delay_52527 : IsDelay T 52527 214 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_52527 : ∀ x, x < 52527 → RT x < 214 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(52527, 214)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_52527 : IsDelay T 52527 214 ∧ ∀ m, 0 < m → m < 52527 → ∃ k < 214, T^[k] m = 1 := by
  refine ⟨T_delay_52527, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_52527 m hm), h1⟩

theorem T_delay_77031 : IsDelay T 77031 221 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_77031 : ∀ x, x < 77031 → RT x < 221 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(77031, 221)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_77031 : IsDelay T 77031 221 ∧ ∀ m, 0 < m → m < 77031 → ∃ k < 221, T^[k] m = 1 := by
  refine ⟨T_delay_77031, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_77031 m hm), h1⟩

theorem T_delay_106239 : IsDelay T 106239 223 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_106239 : ∀ x, x < 106239 → RT x < 223 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(106239, 223)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_106239 : IsDelay T 106239 223 ∧ ∀ m, 0 < m → m < 106239 → ∃ k < 223, T^[k] m = 1 := by
  refine ⟨T_delay_106239, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_106239 m hm), h1⟩

theorem T_delay_142587 : IsDelay T 142587 236 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_142587 : ∀ x, x < 142587 → RT x < 236 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(142587, 236)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_142587 : IsDelay T 142587 236 ∧ ∀ m, 0 < m → m < 142587 → ∃ k < 236, T^[k] m = 1 := by
  refine ⟨T_delay_142587, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_142587 m hm), h1⟩

theorem T_delay_156159 : IsDelay T 156159 241 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_156159 : ∀ x, x < 156159 → RT x < 241 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(156159, 241)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_156159 : IsDelay T 156159 241 ∧ ∀ m, 0 < m → m < 156159 → ∃ k < 241, T^[k] m = 1 := by
  refine ⟨T_delay_156159, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_156159 m hm), h1⟩

theorem T_delay_216367 : IsDelay T 216367 243 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_216367 : ∀ x, x < 216367 → RT x < 243 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(216367, 243)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_216367 : IsDelay T 216367 243 ∧ ∀ m, 0 < m → m < 216367 → ∃ k < 243, T^[k] m = 1 := by
  refine ⟨T_delay_216367, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_216367 m hm), h1⟩

theorem T_delay_230631 : IsDelay T 230631 278 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_230631 : ∀ x, x < 230631 → RT x < 278 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(230631, 278)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_230631 : IsDelay T 230631 278 ∧ ∀ m, 0 < m → m < 230631 → ∃ k < 278, T^[k] m = 1 := by
  refine ⟨T_delay_230631, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_230631 m hm), h1⟩

theorem T_delay_410011 : IsDelay T 410011 282 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_410011 : ∀ x, x < 410011 → RT x < 282 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(410011, 282)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_410011 : IsDelay T 410011 282 ∧ ∀ m, 0 < m → m < 410011 → ∃ k < 282, T^[k] m = 1 := by
  refine ⟨T_delay_410011, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_410011 m hm), h1⟩

theorem T_delay_511935 : IsDelay T 511935 295 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_511935 : ∀ x, x < 511935 → RT x < 295 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(511935, 295)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_511935 : IsDelay T 511935 295 ∧ ∀ m, 0 < m → m < 511935 → ∃ k < 295, T^[k] m = 1 := by
  refine ⟨T_delay_511935, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_511935 m hm), h1⟩

theorem T_delay_626331 : IsDelay T 626331 319 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_626331 : ∀ x, x < 626331 → RT x < 319 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(626331, 319)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_626331 : IsDelay T 626331 319 ∧ ∀ m, 0 < m → m < 626331 → ∃ k < 319, T^[k] m = 1 := by
  refine ⟨T_delay_626331, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_626331 m hm), h1⟩

theorem T_delay_837799 : IsDelay T 837799 329 := ⟨by decide +kernel, by decide +kernel⟩

theorem RT_lt_837799 : ∀ x, x < 837799 → RT x < 329 := by
  intro x hx
  simp only [RT, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(837799, 329)` is a delay record of `T`: every smaller seed has a smaller stopping time. -/
theorem T_record_837799 : IsDelay T 837799 329 ∧ ∀ m, 0 < m → m < 837799 → ∃ k < 329, T^[k] m = 1 := by
  refine ⟨T_delay_837799, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := T_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RT_lt_837799 m hm), h1⟩

/-- All 44 delay records of `T` on the window `0 < n < 10^6`, ending at `(837799, 329)`. -/
theorem T_records :
    (IsDelay T 2 1 ∧ ∀ m, 0 < m → m < 2 → ∃ k < 1, T^[k] m = 1) ∧
    (IsDelay T 3 5 ∧ ∀ m, 0 < m → m < 3 → ∃ k < 5, T^[k] m = 1) ∧
    (IsDelay T 6 6 ∧ ∀ m, 0 < m → m < 6 → ∃ k < 6, T^[k] m = 1) ∧
    (IsDelay T 7 11 ∧ ∀ m, 0 < m → m < 7 → ∃ k < 11, T^[k] m = 1) ∧
    (IsDelay T 9 13 ∧ ∀ m, 0 < m → m < 9 → ∃ k < 13, T^[k] m = 1) ∧
    (IsDelay T 18 14 ∧ ∀ m, 0 < m → m < 18 → ∃ k < 14, T^[k] m = 1) ∧
    (IsDelay T 25 16 ∧ ∀ m, 0 < m → m < 25 → ∃ k < 16, T^[k] m = 1) ∧
    (IsDelay T 27 70 ∧ ∀ m, 0 < m → m < 27 → ∃ k < 70, T^[k] m = 1) ∧
    (IsDelay T 54 71 ∧ ∀ m, 0 < m → m < 54 → ∃ k < 71, T^[k] m = 1) ∧
    (IsDelay T 73 73 ∧ ∀ m, 0 < m → m < 73 → ∃ k < 73, T^[k] m = 1) ∧
    (IsDelay T 97 75 ∧ ∀ m, 0 < m → m < 97 → ∃ k < 75, T^[k] m = 1) ∧
    (IsDelay T 129 77 ∧ ∀ m, 0 < m → m < 129 → ∃ k < 77, T^[k] m = 1) ∧
    (IsDelay T 171 79 ∧ ∀ m, 0 < m → m < 171 → ∃ k < 79, T^[k] m = 1) ∧
    (IsDelay T 231 81 ∧ ∀ m, 0 < m → m < 231 → ∃ k < 81, T^[k] m = 1) ∧
    (IsDelay T 313 83 ∧ ∀ m, 0 < m → m < 313 → ∃ k < 83, T^[k] m = 1) ∧
    (IsDelay T 327 91 ∧ ∀ m, 0 < m → m < 327 → ∃ k < 91, T^[k] m = 1) ∧
    (IsDelay T 649 92 ∧ ∀ m, 0 < m → m < 649 → ∃ k < 92, T^[k] m = 1) ∧
    (IsDelay T 703 108 ∧ ∀ m, 0 < m → m < 703 → ∃ k < 108, T^[k] m = 1) ∧
    (IsDelay T 871 113 ∧ ∀ m, 0 < m → m < 871 → ∃ k < 113, T^[k] m = 1) ∧
    (IsDelay T 1161 115 ∧ ∀ m, 0 < m → m < 1161 → ∃ k < 115, T^[k] m = 1) ∧
    (IsDelay T 2223 116 ∧ ∀ m, 0 < m → m < 2223 → ∃ k < 116, T^[k] m = 1) ∧
    (IsDelay T 2463 132 ∧ ∀ m, 0 < m → m < 2463 → ∃ k < 132, T^[k] m = 1) ∧
    (IsDelay T 2919 137 ∧ ∀ m, 0 < m → m < 2919 → ∃ k < 137, T^[k] m = 1) ∧
    (IsDelay T 3711 150 ∧ ∀ m, 0 < m → m < 3711 → ∃ k < 150, T^[k] m = 1) ∧
    (IsDelay T 6171 165 ∧ ∀ m, 0 < m → m < 6171 → ∃ k < 165, T^[k] m = 1) ∧
    (IsDelay T 10971 169 ∧ ∀ m, 0 < m → m < 10971 → ∃ k < 169, T^[k] m = 1) ∧
    (IsDelay T 13255 174 ∧ ∀ m, 0 < m → m < 13255 → ∃ k < 174, T^[k] m = 1) ∧
    (IsDelay T 17647 176 ∧ ∀ m, 0 < m → m < 17647 → ∃ k < 176, T^[k] m = 1) ∧
    (IsDelay T 23529 178 ∧ ∀ m, 0 < m → m < 23529 → ∃ k < 178, T^[k] m = 1) ∧
    (IsDelay T 26623 194 ∧ ∀ m, 0 < m → m < 26623 → ∃ k < 194, T^[k] m = 1) ∧
    (IsDelay T 34239 196 ∧ ∀ m, 0 < m → m < 34239 → ∃ k < 196, T^[k] m = 1) ∧
    (IsDelay T 35655 204 ∧ ∀ m, 0 < m → m < 35655 → ∃ k < 204, T^[k] m = 1) ∧
    (IsDelay T 52527 214 ∧ ∀ m, 0 < m → m < 52527 → ∃ k < 214, T^[k] m = 1) ∧
    (IsDelay T 77031 221 ∧ ∀ m, 0 < m → m < 77031 → ∃ k < 221, T^[k] m = 1) ∧
    (IsDelay T 106239 223 ∧ ∀ m, 0 < m → m < 106239 → ∃ k < 223, T^[k] m = 1) ∧
    (IsDelay T 142587 236 ∧ ∀ m, 0 < m → m < 142587 → ∃ k < 236, T^[k] m = 1) ∧
    (IsDelay T 156159 241 ∧ ∀ m, 0 < m → m < 156159 → ∃ k < 241, T^[k] m = 1) ∧
    (IsDelay T 216367 243 ∧ ∀ m, 0 < m → m < 216367 → ∃ k < 243, T^[k] m = 1) ∧
    (IsDelay T 230631 278 ∧ ∀ m, 0 < m → m < 230631 → ∃ k < 278, T^[k] m = 1) ∧
    (IsDelay T 410011 282 ∧ ∀ m, 0 < m → m < 410011 → ∃ k < 282, T^[k] m = 1) ∧
    (IsDelay T 511935 295 ∧ ∀ m, 0 < m → m < 511935 → ∃ k < 295, T^[k] m = 1) ∧
    (IsDelay T 626331 319 ∧ ∀ m, 0 < m → m < 626331 → ∃ k < 319, T^[k] m = 1) ∧
    (IsDelay T 837799 329 ∧ ∀ m, 0 < m → m < 837799 → ∃ k < 329, T^[k] m = 1) :=
  ⟨T_record_2, T_record_3, T_record_6, T_record_7, T_record_9, T_record_18, T_record_25, T_record_27, T_record_54, T_record_73, T_record_97, T_record_129, T_record_171, T_record_231, T_record_313, T_record_327, T_record_649, T_record_703, T_record_871, T_record_1161, T_record_2223, T_record_2463, T_record_2919, T_record_3711, T_record_6171, T_record_10971, T_record_13255, T_record_17647, T_record_23529, T_record_26623, T_record_34239, T_record_35655, T_record_52527, T_record_77031, T_record_106239, T_record_142587, T_record_156159, T_record_216367, T_record_230631, T_record_410011, T_record_511935, T_record_626331, T_record_837799⟩

/-- All 100 blocks of `10^4` seeds for `C`. -/
theorem blocksC : ∀ c < 100, allCheck stepC RC 1000 (c * 10000) 10000 = true :=
  fun c hc =>
  match c, hc with
  | 0, _ => chunkC_0
  | 1, _ => chunkC_1
  | 2, _ => chunkC_2
  | 3, _ => chunkC_3
  | 4, _ => chunkC_4
  | 5, _ => chunkC_5
  | 6, _ => chunkC_6
  | 7, _ => chunkC_7
  | 8, _ => chunkC_8
  | 9, _ => chunkC_9
  | 10, _ => chunkC_10
  | 11, _ => chunkC_11
  | 12, _ => chunkC_12
  | 13, _ => chunkC_13
  | 14, _ => chunkC_14
  | 15, _ => chunkC_15
  | 16, _ => chunkC_16
  | 17, _ => chunkC_17
  | 18, _ => chunkC_18
  | 19, _ => chunkC_19
  | 20, _ => chunkC_20
  | 21, _ => chunkC_21
  | 22, _ => chunkC_22
  | 23, _ => chunkC_23
  | 24, _ => chunkC_24
  | 25, _ => chunkC_25
  | 26, _ => chunkC_26
  | 27, _ => chunkC_27
  | 28, _ => chunkC_28
  | 29, _ => chunkC_29
  | 30, _ => chunkC_30
  | 31, _ => chunkC_31
  | 32, _ => chunkC_32
  | 33, _ => chunkC_33
  | 34, _ => chunkC_34
  | 35, _ => chunkC_35
  | 36, _ => chunkC_36
  | 37, _ => chunkC_37
  | 38, _ => chunkC_38
  | 39, _ => chunkC_39
  | 40, _ => chunkC_40
  | 41, _ => chunkC_41
  | 42, _ => chunkC_42
  | 43, _ => chunkC_43
  | 44, _ => chunkC_44
  | 45, _ => chunkC_45
  | 46, _ => chunkC_46
  | 47, _ => chunkC_47
  | 48, _ => chunkC_48
  | 49, _ => chunkC_49
  | 50, _ => chunkC_50
  | 51, _ => chunkC_51
  | 52, _ => chunkC_52
  | 53, _ => chunkC_53
  | 54, _ => chunkC_54
  | 55, _ => chunkC_55
  | 56, _ => chunkC_56
  | 57, _ => chunkC_57
  | 58, _ => chunkC_58
  | 59, _ => chunkC_59
  | 60, _ => chunkC_60
  | 61, _ => chunkC_61
  | 62, _ => chunkC_62
  | 63, _ => chunkC_63
  | 64, _ => chunkC_64
  | 65, _ => chunkC_65
  | 66, _ => chunkC_66
  | 67, _ => chunkC_67
  | 68, _ => chunkC_68
  | 69, _ => chunkC_69
  | 70, _ => chunkC_70
  | 71, _ => chunkC_71
  | 72, _ => chunkC_72
  | 73, _ => chunkC_73
  | 74, _ => chunkC_74
  | 75, _ => chunkC_75
  | 76, _ => chunkC_76
  | 77, _ => chunkC_77
  | 78, _ => chunkC_78
  | 79, _ => chunkC_79
  | 80, _ => chunkC_80
  | 81, _ => chunkC_81
  | 82, _ => chunkC_82
  | 83, _ => chunkC_83
  | 84, _ => chunkC_84
  | 85, _ => chunkC_85
  | 86, _ => chunkC_86
  | 87, _ => chunkC_87
  | 88, _ => chunkC_88
  | 89, _ => chunkC_89
  | 90, _ => chunkC_90
  | 91, _ => chunkC_91
  | 92, _ => chunkC_92
  | 93, _ => chunkC_93
  | 94, _ => chunkC_94
  | 95, _ => chunkC_95
  | 96, _ => chunkC_96
  | 97, _ => chunkC_97
  | 98, _ => chunkC_98
  | 99, _ => chunkC_99
  | _ + 100, h => absurd h (by omega)

/-- Every `0 < n < 10^6` reaches `1` under `C` within `RC n` steps. -/
theorem C_census : ∀ n, 0 < n → n < 10 ^ 6 → ∃ k ≤ RC n, C^[k] n = 1 := by
  have h := census_of_checks stepC RC 1000 (100 * 10000)
    (checks_of_blocks stepC RC 1000 10000 100 (by norm_num) blocksC)
  rw [stepC_eq] at h
  intro n h0 hn
  exact h n h0 (by norm_num at hn ⊢; omega)

theorem RC_le : ∀ x, RC x ≤ 524 := by
  intro x
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- Every `0 < n < 10^6` reaches `1` under `C`. -/
theorem C_reaches_one : ∀ n, 0 < n → n < 10 ^ 6 → ∃ k, C^[k] n = 1 := by
  intro n h0 hn
  obtain ⟨k, _, hk⟩ := C_census n h0 hn
  exact ⟨k, hk⟩

/-- Every `0 < n < 10^6` reaches `1` under `C` within `524` steps. -/
theorem C_stopping_le_524 : ∀ n, 0 < n → n < 10 ^ 6 → ∃ k ≤ 524, C^[k] n = 1 := by
  intro n h0 hn
  obtain ⟨k, hk, h1⟩ := C_census n h0 hn
  exact ⟨k, le_trans hk (RC_le n), h1⟩

/-- The stopping time of every `0 < n < 10^6` under `C` is at most `524`. -/
theorem C_delay_le_524 : ∀ n s, 0 < n → n < 10 ^ 6 → IsDelay C n s → s ≤ 524 := by
  intro n s h0 hn hd
  obtain ⟨k, hk, h1⟩ := C_stopping_le_524 n h0 hn
  by_contra hlt
  exact hd.2 k (by omega) h1

theorem C_delay_1 : IsDelay C 1 0 := ⟨by decide +kernel, by decide +kernel⟩

theorem C_delay_2 : IsDelay C 2 1 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_2 : ∀ x, x < 2 → RC x < 1 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(2, 1)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_2 : IsDelay C 2 1 ∧ ∀ m, 0 < m → m < 2 → ∃ k < 1, C^[k] m = 1 := by
  refine ⟨C_delay_2, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_2 m hm), h1⟩

theorem C_delay_3 : IsDelay C 3 7 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_3 : ∀ x, x < 3 → RC x < 7 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(3, 7)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_3 : IsDelay C 3 7 ∧ ∀ m, 0 < m → m < 3 → ∃ k < 7, C^[k] m = 1 := by
  refine ⟨C_delay_3, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_3 m hm), h1⟩

theorem C_delay_6 : IsDelay C 6 8 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_6 : ∀ x, x < 6 → RC x < 8 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(6, 8)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_6 : IsDelay C 6 8 ∧ ∀ m, 0 < m → m < 6 → ∃ k < 8, C^[k] m = 1 := by
  refine ⟨C_delay_6, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_6 m hm), h1⟩

theorem C_delay_7 : IsDelay C 7 16 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_7 : ∀ x, x < 7 → RC x < 16 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(7, 16)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_7 : IsDelay C 7 16 ∧ ∀ m, 0 < m → m < 7 → ∃ k < 16, C^[k] m = 1 := by
  refine ⟨C_delay_7, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_7 m hm), h1⟩

theorem C_delay_9 : IsDelay C 9 19 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_9 : ∀ x, x < 9 → RC x < 19 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(9, 19)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_9 : IsDelay C 9 19 ∧ ∀ m, 0 < m → m < 9 → ∃ k < 19, C^[k] m = 1 := by
  refine ⟨C_delay_9, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_9 m hm), h1⟩

theorem C_delay_18 : IsDelay C 18 20 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_18 : ∀ x, x < 18 → RC x < 20 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(18, 20)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_18 : IsDelay C 18 20 ∧ ∀ m, 0 < m → m < 18 → ∃ k < 20, C^[k] m = 1 := by
  refine ⟨C_delay_18, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_18 m hm), h1⟩

theorem C_delay_25 : IsDelay C 25 23 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_25 : ∀ x, x < 25 → RC x < 23 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(25, 23)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_25 : IsDelay C 25 23 ∧ ∀ m, 0 < m → m < 25 → ∃ k < 23, C^[k] m = 1 := by
  refine ⟨C_delay_25, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_25 m hm), h1⟩

theorem C_delay_27 : IsDelay C 27 111 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_27 : ∀ x, x < 27 → RC x < 111 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(27, 111)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_27 : IsDelay C 27 111 ∧ ∀ m, 0 < m → m < 27 → ∃ k < 111, C^[k] m = 1 := by
  refine ⟨C_delay_27, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_27 m hm), h1⟩

theorem C_delay_54 : IsDelay C 54 112 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_54 : ∀ x, x < 54 → RC x < 112 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(54, 112)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_54 : IsDelay C 54 112 ∧ ∀ m, 0 < m → m < 54 → ∃ k < 112, C^[k] m = 1 := by
  refine ⟨C_delay_54, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_54 m hm), h1⟩

theorem C_delay_73 : IsDelay C 73 115 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_73 : ∀ x, x < 73 → RC x < 115 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(73, 115)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_73 : IsDelay C 73 115 ∧ ∀ m, 0 < m → m < 73 → ∃ k < 115, C^[k] m = 1 := by
  refine ⟨C_delay_73, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_73 m hm), h1⟩

theorem C_delay_97 : IsDelay C 97 118 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_97 : ∀ x, x < 97 → RC x < 118 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(97, 118)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_97 : IsDelay C 97 118 ∧ ∀ m, 0 < m → m < 97 → ∃ k < 118, C^[k] m = 1 := by
  refine ⟨C_delay_97, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_97 m hm), h1⟩

theorem C_delay_129 : IsDelay C 129 121 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_129 : ∀ x, x < 129 → RC x < 121 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(129, 121)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_129 : IsDelay C 129 121 ∧ ∀ m, 0 < m → m < 129 → ∃ k < 121, C^[k] m = 1 := by
  refine ⟨C_delay_129, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_129 m hm), h1⟩

theorem C_delay_171 : IsDelay C 171 124 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_171 : ∀ x, x < 171 → RC x < 124 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(171, 124)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_171 : IsDelay C 171 124 ∧ ∀ m, 0 < m → m < 171 → ∃ k < 124, C^[k] m = 1 := by
  refine ⟨C_delay_171, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_171 m hm), h1⟩

theorem C_delay_231 : IsDelay C 231 127 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_231 : ∀ x, x < 231 → RC x < 127 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(231, 127)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_231 : IsDelay C 231 127 ∧ ∀ m, 0 < m → m < 231 → ∃ k < 127, C^[k] m = 1 := by
  refine ⟨C_delay_231, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_231 m hm), h1⟩

theorem C_delay_313 : IsDelay C 313 130 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_313 : ∀ x, x < 313 → RC x < 130 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(313, 130)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_313 : IsDelay C 313 130 ∧ ∀ m, 0 < m → m < 313 → ∃ k < 130, C^[k] m = 1 := by
  refine ⟨C_delay_313, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_313 m hm), h1⟩

theorem C_delay_327 : IsDelay C 327 143 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_327 : ∀ x, x < 327 → RC x < 143 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(327, 143)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_327 : IsDelay C 327 143 ∧ ∀ m, 0 < m → m < 327 → ∃ k < 143, C^[k] m = 1 := by
  refine ⟨C_delay_327, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_327 m hm), h1⟩

theorem C_delay_649 : IsDelay C 649 144 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_649 : ∀ x, x < 649 → RC x < 144 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(649, 144)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_649 : IsDelay C 649 144 ∧ ∀ m, 0 < m → m < 649 → ∃ k < 144, C^[k] m = 1 := by
  refine ⟨C_delay_649, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_649 m hm), h1⟩

theorem C_delay_703 : IsDelay C 703 170 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_703 : ∀ x, x < 703 → RC x < 170 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(703, 170)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_703 : IsDelay C 703 170 ∧ ∀ m, 0 < m → m < 703 → ∃ k < 170, C^[k] m = 1 := by
  refine ⟨C_delay_703, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_703 m hm), h1⟩

theorem C_delay_871 : IsDelay C 871 178 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_871 : ∀ x, x < 871 → RC x < 178 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(871, 178)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_871 : IsDelay C 871 178 ∧ ∀ m, 0 < m → m < 871 → ∃ k < 178, C^[k] m = 1 := by
  refine ⟨C_delay_871, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_871 m hm), h1⟩

theorem C_delay_1161 : IsDelay C 1161 181 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_1161 : ∀ x, x < 1161 → RC x < 181 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(1161, 181)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_1161 : IsDelay C 1161 181 ∧ ∀ m, 0 < m → m < 1161 → ∃ k < 181, C^[k] m = 1 := by
  refine ⟨C_delay_1161, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_1161 m hm), h1⟩

theorem C_delay_2223 : IsDelay C 2223 182 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_2223 : ∀ x, x < 2223 → RC x < 182 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(2223, 182)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_2223 : IsDelay C 2223 182 ∧ ∀ m, 0 < m → m < 2223 → ∃ k < 182, C^[k] m = 1 := by
  refine ⟨C_delay_2223, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_2223 m hm), h1⟩

theorem C_delay_2463 : IsDelay C 2463 208 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_2463 : ∀ x, x < 2463 → RC x < 208 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(2463, 208)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_2463 : IsDelay C 2463 208 ∧ ∀ m, 0 < m → m < 2463 → ∃ k < 208, C^[k] m = 1 := by
  refine ⟨C_delay_2463, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_2463 m hm), h1⟩

theorem C_delay_2919 : IsDelay C 2919 216 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_2919 : ∀ x, x < 2919 → RC x < 216 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(2919, 216)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_2919 : IsDelay C 2919 216 ∧ ∀ m, 0 < m → m < 2919 → ∃ k < 216, C^[k] m = 1 := by
  refine ⟨C_delay_2919, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_2919 m hm), h1⟩

theorem C_delay_3711 : IsDelay C 3711 237 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_3711 : ∀ x, x < 3711 → RC x < 237 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(3711, 237)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_3711 : IsDelay C 3711 237 ∧ ∀ m, 0 < m → m < 3711 → ∃ k < 237, C^[k] m = 1 := by
  refine ⟨C_delay_3711, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_3711 m hm), h1⟩

theorem C_delay_6171 : IsDelay C 6171 261 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_6171 : ∀ x, x < 6171 → RC x < 261 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(6171, 261)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_6171 : IsDelay C 6171 261 ∧ ∀ m, 0 < m → m < 6171 → ∃ k < 261, C^[k] m = 1 := by
  refine ⟨C_delay_6171, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_6171 m hm), h1⟩

theorem C_delay_10971 : IsDelay C 10971 267 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_10971 : ∀ x, x < 10971 → RC x < 267 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(10971, 267)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_10971 : IsDelay C 10971 267 ∧ ∀ m, 0 < m → m < 10971 → ∃ k < 267, C^[k] m = 1 := by
  refine ⟨C_delay_10971, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_10971 m hm), h1⟩

theorem C_delay_13255 : IsDelay C 13255 275 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_13255 : ∀ x, x < 13255 → RC x < 275 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(13255, 275)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_13255 : IsDelay C 13255 275 ∧ ∀ m, 0 < m → m < 13255 → ∃ k < 275, C^[k] m = 1 := by
  refine ⟨C_delay_13255, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_13255 m hm), h1⟩

theorem C_delay_17647 : IsDelay C 17647 278 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_17647 : ∀ x, x < 17647 → RC x < 278 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(17647, 278)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_17647 : IsDelay C 17647 278 ∧ ∀ m, 0 < m → m < 17647 → ∃ k < 278, C^[k] m = 1 := by
  refine ⟨C_delay_17647, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_17647 m hm), h1⟩

theorem C_delay_23529 : IsDelay C 23529 281 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_23529 : ∀ x, x < 23529 → RC x < 281 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(23529, 281)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_23529 : IsDelay C 23529 281 ∧ ∀ m, 0 < m → m < 23529 → ∃ k < 281, C^[k] m = 1 := by
  refine ⟨C_delay_23529, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_23529 m hm), h1⟩

theorem C_delay_26623 : IsDelay C 26623 307 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_26623 : ∀ x, x < 26623 → RC x < 307 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(26623, 307)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_26623 : IsDelay C 26623 307 ∧ ∀ m, 0 < m → m < 26623 → ∃ k < 307, C^[k] m = 1 := by
  refine ⟨C_delay_26623, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_26623 m hm), h1⟩

theorem C_delay_34239 : IsDelay C 34239 310 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_34239 : ∀ x, x < 34239 → RC x < 310 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(34239, 310)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_34239 : IsDelay C 34239 310 ∧ ∀ m, 0 < m → m < 34239 → ∃ k < 310, C^[k] m = 1 := by
  refine ⟨C_delay_34239, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_34239 m hm), h1⟩

theorem C_delay_35655 : IsDelay C 35655 323 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_35655 : ∀ x, x < 35655 → RC x < 323 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(35655, 323)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_35655 : IsDelay C 35655 323 ∧ ∀ m, 0 < m → m < 35655 → ∃ k < 323, C^[k] m = 1 := by
  refine ⟨C_delay_35655, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_35655 m hm), h1⟩

theorem C_delay_52527 : IsDelay C 52527 339 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_52527 : ∀ x, x < 52527 → RC x < 339 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(52527, 339)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_52527 : IsDelay C 52527 339 ∧ ∀ m, 0 < m → m < 52527 → ∃ k < 339, C^[k] m = 1 := by
  refine ⟨C_delay_52527, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_52527 m hm), h1⟩

theorem C_delay_77031 : IsDelay C 77031 350 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_77031 : ∀ x, x < 77031 → RC x < 350 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(77031, 350)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_77031 : IsDelay C 77031 350 ∧ ∀ m, 0 < m → m < 77031 → ∃ k < 350, C^[k] m = 1 := by
  refine ⟨C_delay_77031, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_77031 m hm), h1⟩

theorem C_delay_106239 : IsDelay C 106239 353 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_106239 : ∀ x, x < 106239 → RC x < 353 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(106239, 353)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_106239 : IsDelay C 106239 353 ∧ ∀ m, 0 < m → m < 106239 → ∃ k < 353, C^[k] m = 1 := by
  refine ⟨C_delay_106239, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_106239 m hm), h1⟩

theorem C_delay_142587 : IsDelay C 142587 374 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_142587 : ∀ x, x < 142587 → RC x < 374 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(142587, 374)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_142587 : IsDelay C 142587 374 ∧ ∀ m, 0 < m → m < 142587 → ∃ k < 374, C^[k] m = 1 := by
  refine ⟨C_delay_142587, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_142587 m hm), h1⟩

theorem C_delay_156159 : IsDelay C 156159 382 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_156159 : ∀ x, x < 156159 → RC x < 382 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(156159, 382)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_156159 : IsDelay C 156159 382 ∧ ∀ m, 0 < m → m < 156159 → ∃ k < 382, C^[k] m = 1 := by
  refine ⟨C_delay_156159, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_156159 m hm), h1⟩

theorem C_delay_216367 : IsDelay C 216367 385 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_216367 : ∀ x, x < 216367 → RC x < 385 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(216367, 385)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_216367 : IsDelay C 216367 385 ∧ ∀ m, 0 < m → m < 216367 → ∃ k < 385, C^[k] m = 1 := by
  refine ⟨C_delay_216367, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_216367 m hm), h1⟩

theorem C_delay_230631 : IsDelay C 230631 442 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_230631 : ∀ x, x < 230631 → RC x < 442 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(230631, 442)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_230631 : IsDelay C 230631 442 ∧ ∀ m, 0 < m → m < 230631 → ∃ k < 442, C^[k] m = 1 := by
  refine ⟨C_delay_230631, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_230631 m hm), h1⟩

theorem C_delay_410011 : IsDelay C 410011 448 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_410011 : ∀ x, x < 410011 → RC x < 448 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(410011, 448)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_410011 : IsDelay C 410011 448 ∧ ∀ m, 0 < m → m < 410011 → ∃ k < 448, C^[k] m = 1 := by
  refine ⟨C_delay_410011, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_410011 m hm), h1⟩

theorem C_delay_511935 : IsDelay C 511935 469 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_511935 : ∀ x, x < 511935 → RC x < 469 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(511935, 469)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_511935 : IsDelay C 511935 469 ∧ ∀ m, 0 < m → m < 511935 → ∃ k < 469, C^[k] m = 1 := by
  refine ⟨C_delay_511935, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_511935 m hm), h1⟩

theorem C_delay_626331 : IsDelay C 626331 508 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_626331 : ∀ x, x < 626331 → RC x < 508 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(626331, 508)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_626331 : IsDelay C 626331 508 ∧ ∀ m, 0 < m → m < 626331 → ∃ k < 508, C^[k] m = 1 := by
  refine ⟨C_delay_626331, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_626331 m hm), h1⟩

theorem C_delay_837799 : IsDelay C 837799 524 := ⟨by decide +kernel, by decide +kernel⟩

theorem RC_lt_837799 : ∀ x, x < 837799 → RC x < 524 := by
  intro x hx
  simp only [RC, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

/-- `(837799, 524)` is a delay record of `C`: every smaller seed has a smaller stopping time. -/
theorem C_record_837799 : IsDelay C 837799 524 ∧ ∀ m, 0 < m → m < 837799 → ∃ k < 524, C^[k] m = 1 := by
  refine ⟨C_delay_837799, fun m h0 hm => ?_⟩
  obtain ⟨k, hk, h1⟩ := C_census m h0 (by omega)
  exact ⟨k, lt_of_le_of_lt hk (RC_lt_837799 m hm), h1⟩

/-- All 44 delay records of `C` on the window `0 < n < 10^6`, ending at `(837799, 524)`. -/
theorem C_records :
    (IsDelay C 2 1 ∧ ∀ m, 0 < m → m < 2 → ∃ k < 1, C^[k] m = 1) ∧
    (IsDelay C 3 7 ∧ ∀ m, 0 < m → m < 3 → ∃ k < 7, C^[k] m = 1) ∧
    (IsDelay C 6 8 ∧ ∀ m, 0 < m → m < 6 → ∃ k < 8, C^[k] m = 1) ∧
    (IsDelay C 7 16 ∧ ∀ m, 0 < m → m < 7 → ∃ k < 16, C^[k] m = 1) ∧
    (IsDelay C 9 19 ∧ ∀ m, 0 < m → m < 9 → ∃ k < 19, C^[k] m = 1) ∧
    (IsDelay C 18 20 ∧ ∀ m, 0 < m → m < 18 → ∃ k < 20, C^[k] m = 1) ∧
    (IsDelay C 25 23 ∧ ∀ m, 0 < m → m < 25 → ∃ k < 23, C^[k] m = 1) ∧
    (IsDelay C 27 111 ∧ ∀ m, 0 < m → m < 27 → ∃ k < 111, C^[k] m = 1) ∧
    (IsDelay C 54 112 ∧ ∀ m, 0 < m → m < 54 → ∃ k < 112, C^[k] m = 1) ∧
    (IsDelay C 73 115 ∧ ∀ m, 0 < m → m < 73 → ∃ k < 115, C^[k] m = 1) ∧
    (IsDelay C 97 118 ∧ ∀ m, 0 < m → m < 97 → ∃ k < 118, C^[k] m = 1) ∧
    (IsDelay C 129 121 ∧ ∀ m, 0 < m → m < 129 → ∃ k < 121, C^[k] m = 1) ∧
    (IsDelay C 171 124 ∧ ∀ m, 0 < m → m < 171 → ∃ k < 124, C^[k] m = 1) ∧
    (IsDelay C 231 127 ∧ ∀ m, 0 < m → m < 231 → ∃ k < 127, C^[k] m = 1) ∧
    (IsDelay C 313 130 ∧ ∀ m, 0 < m → m < 313 → ∃ k < 130, C^[k] m = 1) ∧
    (IsDelay C 327 143 ∧ ∀ m, 0 < m → m < 327 → ∃ k < 143, C^[k] m = 1) ∧
    (IsDelay C 649 144 ∧ ∀ m, 0 < m → m < 649 → ∃ k < 144, C^[k] m = 1) ∧
    (IsDelay C 703 170 ∧ ∀ m, 0 < m → m < 703 → ∃ k < 170, C^[k] m = 1) ∧
    (IsDelay C 871 178 ∧ ∀ m, 0 < m → m < 871 → ∃ k < 178, C^[k] m = 1) ∧
    (IsDelay C 1161 181 ∧ ∀ m, 0 < m → m < 1161 → ∃ k < 181, C^[k] m = 1) ∧
    (IsDelay C 2223 182 ∧ ∀ m, 0 < m → m < 2223 → ∃ k < 182, C^[k] m = 1) ∧
    (IsDelay C 2463 208 ∧ ∀ m, 0 < m → m < 2463 → ∃ k < 208, C^[k] m = 1) ∧
    (IsDelay C 2919 216 ∧ ∀ m, 0 < m → m < 2919 → ∃ k < 216, C^[k] m = 1) ∧
    (IsDelay C 3711 237 ∧ ∀ m, 0 < m → m < 3711 → ∃ k < 237, C^[k] m = 1) ∧
    (IsDelay C 6171 261 ∧ ∀ m, 0 < m → m < 6171 → ∃ k < 261, C^[k] m = 1) ∧
    (IsDelay C 10971 267 ∧ ∀ m, 0 < m → m < 10971 → ∃ k < 267, C^[k] m = 1) ∧
    (IsDelay C 13255 275 ∧ ∀ m, 0 < m → m < 13255 → ∃ k < 275, C^[k] m = 1) ∧
    (IsDelay C 17647 278 ∧ ∀ m, 0 < m → m < 17647 → ∃ k < 278, C^[k] m = 1) ∧
    (IsDelay C 23529 281 ∧ ∀ m, 0 < m → m < 23529 → ∃ k < 281, C^[k] m = 1) ∧
    (IsDelay C 26623 307 ∧ ∀ m, 0 < m → m < 26623 → ∃ k < 307, C^[k] m = 1) ∧
    (IsDelay C 34239 310 ∧ ∀ m, 0 < m → m < 34239 → ∃ k < 310, C^[k] m = 1) ∧
    (IsDelay C 35655 323 ∧ ∀ m, 0 < m → m < 35655 → ∃ k < 323, C^[k] m = 1) ∧
    (IsDelay C 52527 339 ∧ ∀ m, 0 < m → m < 52527 → ∃ k < 339, C^[k] m = 1) ∧
    (IsDelay C 77031 350 ∧ ∀ m, 0 < m → m < 77031 → ∃ k < 350, C^[k] m = 1) ∧
    (IsDelay C 106239 353 ∧ ∀ m, 0 < m → m < 106239 → ∃ k < 353, C^[k] m = 1) ∧
    (IsDelay C 142587 374 ∧ ∀ m, 0 < m → m < 142587 → ∃ k < 374, C^[k] m = 1) ∧
    (IsDelay C 156159 382 ∧ ∀ m, 0 < m → m < 156159 → ∃ k < 382, C^[k] m = 1) ∧
    (IsDelay C 216367 385 ∧ ∀ m, 0 < m → m < 216367 → ∃ k < 385, C^[k] m = 1) ∧
    (IsDelay C 230631 442 ∧ ∀ m, 0 < m → m < 230631 → ∃ k < 442, C^[k] m = 1) ∧
    (IsDelay C 410011 448 ∧ ∀ m, 0 < m → m < 410011 → ∃ k < 448, C^[k] m = 1) ∧
    (IsDelay C 511935 469 ∧ ∀ m, 0 < m → m < 511935 → ∃ k < 469, C^[k] m = 1) ∧
    (IsDelay C 626331 508 ∧ ∀ m, 0 < m → m < 626331 → ∃ k < 508, C^[k] m = 1) ∧
    (IsDelay C 837799 524 ∧ ∀ m, 0 < m → m < 837799 → ∃ k < 524, C^[k] m = 1) :=
  ⟨C_record_2, C_record_3, C_record_6, C_record_7, C_record_9, C_record_18, C_record_25, C_record_27, C_record_54, C_record_73, C_record_97, C_record_129, C_record_171, C_record_231, C_record_313, C_record_327, C_record_649, C_record_703, C_record_871, C_record_1161, C_record_2223, C_record_2463, C_record_2919, C_record_3711, C_record_6171, C_record_10971, C_record_13255, C_record_17647, C_record_23529, C_record_26623, C_record_34239, C_record_35655, C_record_52527, C_record_77031, C_record_106239, C_record_142587, C_record_156159, C_record_216367, C_record_230631, C_record_410011, C_record_511935, C_record_626331, C_record_837799⟩

/-- The seed `27` under `C`: stopping time `111`, peak `9232`. -/
theorem C_seed_27 : IsDelay C 27 111 ∧ (∀ k ≤ 111, C^[k] 27 ≤ 9232) ∧ C^[77] 27 = 9232 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The seed `27` under `T`: stopping time `70`, peak `4616`. -/
theorem T_seed_27 : IsDelay T 27 70 ∧ (∀ k ≤ 70, T^[k] 27 ≤ 4616) ∧ T^[45] 27 = 4616 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- `837799` does not take `524` `T`-steps (it takes `329`). -/
theorem T_delay_837799_ne_524 : ¬ IsDelay T 837799 524 := fun h => by
  have := h.unique T_delay_837799; omega

/-- `27` does not take `111` `T`-steps (it takes `70`). -/
theorem T_delay_27_ne_111 : ¬ IsDelay T 27 111 := fun h => by
  have := h.unique T_delay_27; omega

end CollatzCensus
