/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Defs.AlgebraWeylAlgebra
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsAPBasic
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.DataSymSym2
import Defs.FieldTheoryMilnorKTheory
import Defs.GeometryEuclidean
import Defs.GeometryMetric
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Erdős problem 1088: Let $f_d(n)$ be the minimal $m$ such that any set of $m$ points in $\mathbb{R}^d$ contains a set of $n$ points for which any two determined distances are distinct. — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/1088.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter
open scoped EuclideanGeometry
open Erdos1088

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. Added a quantitative double-counting bound for distinct-distance subsets and integrated the exact registered statement. -/
-- Erdos Problem 1088: for fixed n >= 3, f_d(n) = 2^{o(d)}.
--
-- The mathematics below is NOT the work of the submitter. It is a port of the public proof
--   Source: https://github.com/H0W4RD-dev/erdos-1088-lean
--   Commit: d164b380cc372d2a446a2b2f81a9d47b9d709292
--   Authors: Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer (the repository says
--   the argument and the Lean code were produced by AI agents in sessions directed by
--   Will Howe).
--   Licence: Apache License, Version 2.0, http://www.apache.org/licenses/LICENSE-2.0
--   Used here under the terms of that licence.
--
-- Changes made to the source: the modules imported by E1088/Assembly.lean are concatenated
-- in dependency order into this one file, each module's sections closed; the module
-- E1088/Statement/Erdos1088.lean, a verbatim copy of the Formal Conjectures definitions, is
-- left out, so the proof runs against the definitions pinned on this site; comments and
-- blank lines are removed to fit the size limit; file-level options are attached to the
-- declarations they covered; one local tactic macro (memtac) is written out at its eight
-- uses, because this site forbids macros. Only the final theorem OMA.solution is new; it is
-- the body of the source's E1088/Final.lean.

private theorem E1088.sqrt_log_isLittleO :
    (fun x : ℝ => Real.sqrt x * Real.log (x + 2)) =o[Filter.atTop] (fun x => x) := by
  have h1 : (fun x : ℝ => Real.log x) =o[Filter.atTop] (fun x => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h2 : (fun x : ℝ => Real.log (x + 2)) =o[Filter.atTop] (fun x => (x + 2) ^ (1 / 2 : ℝ)) :=
    h1.comp_tendsto (Filter.tendsto_atTop_add_const_right _ 2 Filter.tendsto_id)
  have h3 : (fun x : ℝ => (x + 2) ^ (1 / 2 : ℝ)) =O[Filter.atTop] (fun x => Real.sqrt x) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have : Real.sqrt (x + 2) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    exact this
  have h4 := h2.trans_isBigO h3
  have h5 : (fun x : ℝ => Real.sqrt x * Real.log (x + 2)) =o[Filter.atTop]
      (fun x => Real.sqrt x * Real.sqrt x) := (Asymptotics.isBigO_refl _ _).mul_isLittleO h4
  refine h5.congr' Filter.EventuallyEq.rfl ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  exact Real.mul_self_sqrt hx

private theorem E1088.bound_isLittleO (c₀ c₁ : ℝ) :
    (fun d : ℕ => c₀ + c₁ * (Real.sqrt d * Real.logb 2 (d + 2))) =o[Filter.atTop]
      (fun d : ℕ => (d : ℝ)) := by
  have hA : (fun d : ℕ => c₀) =o[Filter.atTop] (fun d : ℕ => (d : ℝ)) :=
    (Asymptotics.isLittleO_const_id_atTop c₀).natCast_atTop
  have hB : (fun d : ℕ => Real.sqrt d * Real.log ((d : ℝ) + 2)) =o[Filter.atTop]
      (fun d : ℕ => (d : ℝ)) := E1088.sqrt_log_isLittleO.natCast_atTop
  have hB' : (fun d : ℕ => c₁ * (Real.sqrt d * Real.logb 2 (d + 2))) =o[Filter.atTop]
      (fun d : ℕ => (d : ℝ)) := by
    have := hB.const_mul_left (c₁ / Real.log 2)
    refine this.congr' (Filter.Eventually.of_forall fun d => ?_) Filter.EventuallyEq.rfl
    simp only [Real.logb]
    ring
  exact hA.add hB'

private noncomputable def E1088.RainbowFree (n : ℕ) {d : ℕ} (X : Finset (ℝ^d)) : Prop :=
  ¬ Erdos1088.HasSubsetWithDistinctDistances n X

private noncomputable def E1088.affDim {d : ℕ} (X : Finset (ℝ^d)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (X : Set (ℝ^d)))

private noncomputable def E1088.halvingExp (C : ℝ) (D : ℕ) : ℝ := C * (Real.sqrt D * Real.logb 2 (D + 2))

private noncomputable def E1088.HalvingStep (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d D B : ℕ) (X : Finset (ℝ^d)), E1088.RainbowFree n X → E1088.affDim X ≤ D →
    (∀ Y : Finset (ℝ^d), E1088.RainbowFree n Y → E1088.affDim Y ≤ D / 2 → Y.card ≤ B) →
    (X.card : ℝ) ≤ (2 : ℝ) ^ E1088.halvingExp C D * (B + 1)

private noncomputable def E1088.solvedExp (C : ℝ) (D : ℕ) : ℝ := 4 * (C + 1) * (Real.sqrt D * Real.logb 2 (D + 2)) + 1

private theorem E1088.card_le_one_of_affDim_zero {d : ℕ} (X : Finset (ℝ^d)) (h : E1088.affDim X = 0) :
    X.card ≤ 1 := by
  unfold E1088.affDim at h
  rw [Submodule.finrank_eq_zero, vectorSpan_eq_bot_iff_subsingleton] at h
  exact Finset.card_le_one.2 fun a ha b hb => h ha hb

private theorem E1088.sqrt_mul_logb_ge_one (D : ℕ) (hD : 1 ≤ D) : 1 ≤ Real.sqrt D * Real.logb 2 (D + 2) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt D := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hD)
  have h2 : (1 : ℝ) ≤ Real.logb 2 (D + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    rw [Real.rpow_one]; linarith
  nlinarith

private theorem E1088.sqrt_half_le (D : ℕ) : Real.sqrt ((D / 2 : ℕ) : ℝ) ≤ 3 / 4 * Real.sqrt D := by
  rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  have : ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self D 2
  have h0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  linarith

private theorem E1088.logb_half_le (D : ℕ) : Real.logb 2 (((D / 2 : ℕ) : ℝ) + 2) ≤ Real.logb 2 (D + 2) := by
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have : ((D / 2 : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.div_le_self D 2
  linarith

private theorem E1088.card_le_of_rainbowFree (n : ℕ) (C : ℝ) (hC : 0 < C)
    (hstep : ∀ (d D B : ℕ) (X : Finset (ℝ^d)), E1088.RainbowFree n X → E1088.affDim X ≤ D →
      (∀ Y : Finset (ℝ^d), E1088.RainbowFree n Y → E1088.affDim Y ≤ D / 2 → Y.card ≤ B) →
      (X.card : ℝ) ≤ (2 : ℝ) ^ E1088.halvingExp C D * (B + 1)) (d : ℕ) :
    ∀ D : ℕ, ∀ X : Finset (ℝ^d), E1088.RainbowFree n X → E1088.affDim X ≤ D →
      (X.card : ℝ) + 1 ≤ (2 : ℝ) ^ E1088.solvedExp C D := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro X hX hdim
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · have := E1088.card_le_one_of_affDim_zero X (by omega)
      have : (X.card : ℝ) ≤ 1 := by exact_mod_cast this
      simp [E1088.solvedExp]; linarith
    set E2 := E1088.solvedExp C (D / 2) with hE2
    have hE2nn : 0 ≤ E2 := by
      simp only [hE2, E1088.solvedExp]
      have : 0 ≤ Real.sqrt ((D / 2 : ℕ) : ℝ) * Real.logb 2 (((D / 2 : ℕ) : ℝ) + 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.logb_nonneg (by norm_num) (by
          have : (0 : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith))
      nlinarith
    have h2E : (1 : ℝ) ≤ 2 ^ E2 := Real.one_le_rpow (by norm_num) hE2nn
    set B := ⌊(2 : ℝ) ^ E2 - 1⌋₊ with hB
    have hYB : ∀ Y : Finset (ℝ^d), E1088.RainbowFree n Y → E1088.affDim Y ≤ D / 2 → Y.card ≤ B := by
      intro Y hY hYd
      have := ih (D / 2) (Nat.div_lt_self hD (by norm_num)) Y hY hYd
      exact Nat.le_floor (by linarith)
    have hBle : (B : ℝ) ≤ 2 ^ E2 - 1 := Nat.floor_le (by linarith)
    have hX' := hstep d D B X hX hdim hYB
    have hhE : E1088.halvingExp C D + E2 + 1 ≤ E1088.solvedExp C D := by
      simp only [E1088.halvingExp, hE2, E1088.solvedExp]
      have a1 := E1088.sqrt_half_le D
      have a2 := E1088.logb_half_le D
      have a3 := E1088.sqrt_mul_logb_ge_one D hD
      have a4 : 0 ≤ Real.logb 2 (((D / 2 : ℕ) : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by
          have : (0 : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith)
      have a5 : Real.sqrt ((D / 2 : ℕ) : ℝ) * Real.logb 2 (((D / 2 : ℕ) : ℝ) + 2) ≤
          3 / 4 * (Real.sqrt D * Real.logb 2 (D + 2)) := by
        calc Real.sqrt ((D / 2 : ℕ) : ℝ) * Real.logb 2 (((D / 2 : ℕ) : ℝ) + 2)
            ≤ 3 / 4 * Real.sqrt D * Real.logb 2 (((D / 2 : ℕ) : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right a1 a4
          _ ≤ 3 / 4 * Real.sqrt D * Real.logb 2 (D + 2) :=
              mul_le_mul_of_nonneg_left a2 (by positivity)
          _ = _ := by ring
      nlinarith
    have hpow : (2 : ℝ) ^ E1088.halvingExp C D * 2 ^ E2 * 2 ≤ 2 ^ E1088.solvedExp C D := by
      have e : (2 : ℝ) ^ (E1088.halvingExp C D + E2 + 1) = 2 ^ E1088.halvingExp C D * 2 ^ E2 * 2 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
      rw [← e]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hhE
    have h1 : (1 : ℝ) ≤ 2 ^ E1088.halvingExp C D := Real.one_le_rpow (by norm_num) (by
      simp only [E1088.halvingExp]
      exact mul_nonneg hC.le (mul_nonneg (Real.sqrt_nonneg _)
        (Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) D; linarith))))
    have : (X.card : ℝ) ≤ 2 ^ E1088.halvingExp C D * 2 ^ E2 := by
      calc (X.card : ℝ) ≤ 2 ^ E1088.halvingExp C D * (B + 1) := hX'
        _ ≤ 2 ^ E1088.halvingExp C D * 2 ^ E2 := by gcongr; linarith
    nlinarith

private theorem E1088.affDim_le {d : ℕ} (X : Finset (ℝ^d)) : E1088.affDim X ≤ d := by
  unfold E1088.affDim
  exact (Submodule.finrank_le _).trans (by simp)

private theorem E1088.erdos_1088_of_halving (hH : ∀ n ≥ 3, E1088.HalvingStep n) :
    ∀ n ≥ 3,
      (fun d : ℕ ↦ Real.logb 2 (Erdos1088.f d n : ℝ)) =o[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)) := by
  intro n hn
  obtain ⟨C, hC, hstep⟩ := hH n hn
  have hcard := E1088.card_le_of_rainbowFree n C hC hstep
  have hf : ∀ d : ℕ, (Erdos1088.f d n : ℝ) ≤ n * 2 ^ E1088.solvedExp C d := by
    intro d
    set m := Max.max n ⌊(2 : ℝ) ^ E1088.solvedExp C d⌋₊ with hm
    have hmem : m ∈ Erdos1088.cardSet d n := by
      refine ⟨le_max_left _ _, fun S hS => ?_⟩
      by_contra hcon
      have h1 := hcard d d S hcon (E1088.affDim_le S)
      have h2 : S.card + 1 ≤ ⌊(2 : ℝ) ^ E1088.solvedExp C d⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      have h3 : ⌊(2 : ℝ) ^ E1088.solvedExp C d⌋₊ ≤ m := le_max_right _ _
      omega
    have hle : Erdos1088.f d n ≤ m := Nat.sInf_le hmem
    have hE : (1 : ℝ) ≤ 2 ^ E1088.solvedExp C d := Real.one_le_rpow (by norm_num) (by
      simp only [E1088.solvedExp]
      have : 0 ≤ Real.sqrt d * Real.logb 2 (d + 2) := mul_nonneg (Real.sqrt_nonneg _)
        (Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) d; linarith))
      nlinarith)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hm' : (m : ℝ) ≤ n * 2 ^ E1088.solvedExp C d := by
      rcases le_total n ⌊(2 : ℝ) ^ E1088.solvedExp C d⌋₊ with h | h
      · rw [hm, max_eq_right h]
        have := Nat.floor_le (show (0 : ℝ) ≤ 2 ^ E1088.solvedExp C d by positivity)
        nlinarith
      · rw [hm, max_eq_left h]; nlinarith
    calc (Erdos1088.f d n : ℝ) ≤ m := by exact_mod_cast hle
      _ ≤ _ := hm'
  have hlog : ∀ d : ℕ, ‖Real.logb 2 (Erdos1088.f d n : ℝ)‖ ≤
      Real.logb 2 n + (1 + 4 * (C + 1) * (Real.sqrt d * Real.logb 2 (d + 2))) := by
    intro d
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rcases Nat.eq_zero_or_pos (Erdos1088.f d n) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, Real.logb_zero, norm_zero]
      have : 0 ≤ Real.sqrt d * Real.logb 2 (d + 2) := mul_nonneg (Real.sqrt_nonneg _)
        (Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) d; linarith))
      have : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn1
      nlinarith
    · have hf1 : (1 : ℝ) ≤ Erdos1088.f d n := by exact_mod_cast hpos
      have hnn : 0 ≤ Real.logb 2 (Erdos1088.f d n : ℝ) := Real.logb_nonneg (by norm_num) hf1
      rw [Real.norm_of_nonneg hnn]
      calc Real.logb 2 (Erdos1088.f d n : ℝ) ≤ Real.logb 2 (n * 2 ^ E1088.solvedExp C d) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) (hf d)
        _ = Real.logb 2 n + E1088.solvedExp C d := by
            rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num)
              (by norm_num)]
        _ = _ := by simp only [E1088.solvedExp]; ring
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun d : ℕ =>
    Real.logb 2 n + (1 + 4 * (C + 1) * (Real.sqrt d * Real.logb 2 (d + 2)))) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun d => ?_)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have : 0 ≤ Real.logb 2 n + (1 + 4 * (C + 1) * (Real.sqrt d * Real.logb 2 (d + 2))) := by
      have : 0 ≤ Real.sqrt d * Real.logb 2 (d + 2) := mul_nonneg (Real.sqrt_nonneg _)
        (Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) d; linarith))
      have : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn1
      nlinarith
    rw [one_mul, Real.norm_of_nonneg this]
    exact hlog d
  · have := E1088.bound_isLittleO (Real.logb 2 n + 1) (4 * (C + 1))
    refine this.congr' (Filter.Eventually.of_forall fun d => ?_) Filter.EventuallyEq.rfl
    ring

private theorem E1088.exists_factor {K : Type*} [Field K] {m : Type*} {n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K) :
    ∃ (r : ℕ) (U : Matrix m (Fin r) K) (V : Matrix (Fin r) n K), r = A.rank ∧ A = U * V := by
  classical
  set S := Submodule.span K (Set.range A.col) with hS
  have hcol : ∀ j, A.col j ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
  let b := Module.finBasis K S
  refine ⟨Module.finrank K S, Matrix.of fun i k => (b k : m → K) i,
    Matrix.of fun k j => b.repr ⟨A.col j, hcol j⟩ k, A.rank_eq_finrank_span_cols.symm, ?_⟩
  ext i j
  have h := congrArg (fun v : S => (v : m → K) i) (b.sum_repr ⟨A.col j, hcol j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  simp only [Matrix.mul_apply, Matrix.of_apply]
  change A.col j i = _
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem E1088.rank_mul_le_card {K : Type*} [Field K] {m : Type*} {n : Type*} [Fintype n] {k : Type*} [Fintype k] (U : Matrix m k K) (V : Matrix k n K) :
    (U * V).rank ≤ Fintype.card k :=
  (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

private theorem E1088.rank_submatrix_le' {K : Type*} [Field K] {m : Type*} {n : Type*} [Fintype m] [Fintype n] {m' n' : Type*} [Fintype m'] [Fintype n'] (A : Matrix m n K)
    (f : m' → m) (g : n' → n) : (A.submatrix f g).rank ≤ A.rank := by
  obtain ⟨r, U, V, hr, rfl⟩ := E1088.exists_factor A
  have : (U * V).submatrix f g = U.submatrix f id * V.submatrix id g := by
    ext i j; simp [Matrix.mul_apply]
  rw [this, hr.symm]
  exact (E1088.rank_mul_le_card _ _).trans_eq (by simp)

private theorem E1088.rank_hadamard_le {K : Type*} [Field K] {m : Type*} {n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n K) : (Matrix.hadamard A B).rank ≤ A.rank * B.rank := by
  obtain ⟨r, U, V, hr, rfl⟩ := E1088.exists_factor A
  obtain ⟨s, U', V', hs, hB⟩ := E1088.exists_factor B
  rw [← hr, ← hs]
  have : Matrix.hadamard (U * V) B = (Matrix.of fun i (p : Fin r × Fin s) => U i p.1 * U' i p.2) *
      (Matrix.of fun (p : Fin r × Fin s) j => V p.1 j * V' p.2 j) := by
    ext i j
    rw [hB]
    simp only [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [this]
  exact (E1088.rank_mul_le_card _ _).trans_eq (by simp)

private theorem E1088.rank_add_le' {K : Type*} [Field K] {m : Type*} {n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  obtain ⟨r, U, V, hr, rfl⟩ := E1088.exists_factor A
  obtain ⟨s, U', V', hs, hB⟩ := E1088.exists_factor B
  rw [← hr, ← hs]
  have : U * V + B = (Matrix.of fun i (p : Fin r ⊕ Fin s) => Sum.elim (U i) (U' i) p) *
      (Matrix.of fun (p : Fin r ⊕ Fin s) j => Sum.elim (fun k => V k j) (fun k => V' k j) p) := by
    ext i j
    rw [hB]
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [this]
  exact (E1088.rank_mul_le_card _ _).trans_eq (by simp)

private theorem E1088.rank_prod_le {K : Type*} [Field K] {m : Type*} {n : Type*} [Fintype m] [Fintype n] (e : ℕ) (M : Fin e → Matrix m n K) :
    (Matrix.of fun i j => ∏ k, M k i j).rank ≤ ∏ k, (M k).rank := by
  induction e with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : (Matrix.of fun (_ : m) (_ : n) => (1 : K)) = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
      ext; simp [Matrix.vecMulVec]
    rw [this]; exact Matrix.rank_vecMulVec_le _ _
  | succ e ih =>
    have : (Matrix.of fun i j => ∏ k : Fin (e + 1), M k i j) =
        Matrix.hadamard (M 0) (Matrix.of fun i j => ∏ k : Fin e, M k.succ i j) := by
      ext i j; simp [Fin.prod_univ_succ]
    rw [this, Fin.prod_univ_succ]
    exact (E1088.rank_hadamard_le _ _).trans (Nat.mul_le_mul_left _ (ih _))

private theorem E1088.card_le_rank_sq_of_kill {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m] (F : Matrix m m K) (hdiag : ∀ i, F i i ≠ 0)
    (hkill : ∀ i j, i ≠ j → F i j = 0 ∨ F j i = 0) : Fintype.card m ≤ F.rank ^ 2 := by
  classical
  have hD : Matrix.hadamard F (Matrix.transpose F) = Matrix.diagonal fun i => F i i * F i i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rcases hkill i j h with h' | h' <;> simp [h, h']
  have h1 : (Matrix.hadamard F (Matrix.transpose F)).rank = Fintype.card m := by
    rw [hD, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun i => mul_ne_zero (hdiag i) (hdiag i))
  have h2 := E1088.rank_hadamard_le F (Matrix.transpose F)
  rw [h1, Matrix.rank_transpose] at h2
  simpa [sq] using h2

private theorem E1088.rank_sqdist_le {m : Type*} {n : Type*} [Fintype n] {D : ℕ} (p : m → EuclideanSpace ℝ (Fin D)) (q : n → EuclideanSpace ℝ (Fin D))
    (f : m → ℝ) (g : n → ℝ) :
    (Matrix.of fun i j => ‖p i - q j‖ ^ 2 - f i - g j).rank ≤ D + 2 := by
  have : (Matrix.of fun i j => ‖p i - q j‖ ^ 2 - f i - g j) =
      (Matrix.of fun i (k : Fin D ⊕ Fin 2) =>
        Sum.elim (fun k => -2 * p i k) (fun t => if t = 0 then ‖p i‖ ^ 2 - f i else 1) k) *
      (Matrix.of fun (k : Fin D ⊕ Fin 2) j =>
        Sum.elim (fun k => q j k) (fun t => if t = 0 then 1 else ‖q j‖ ^ 2 - g j) k) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fin.sum_univ_two]
    rw [@norm_sub_sq_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, TrivialStar.star_trivial, if_true, if_false, one_ne_zero, mul_one, one_mul]
    have : ∑ x, -2 * (p i).ofLp x * (q j).ofLp x = -(2 * ∑ x, (q j).ofLp x * (p i).ofLp x) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  rw [this]
  exact (E1088.rank_mul_le_card _ _).trans_eq (by simp)

private theorem E1088.card_le_of_kill {m : Type*} [Fintype m] {D : ℕ} [DecidableEq m] (p : m → EuclideanSpace ℝ (Fin D)) (e : ℕ)
    (f : Fin e → m → ℝ) (g : Fin e → m → ℝ)
    (hdiag : ∀ i, ∏ k, (‖p i - p i‖ ^ 2 - f k i - g k i) ≠ 0)
    (hkill : ∀ i j, i ≠ j → ∏ k, (‖p i - p j‖ ^ 2 - f k i - g k j) = 0 ∨
      ∏ k, (‖p j - p i‖ ^ 2 - f k j - g k i) = 0) :
    Fintype.card m ≤ (D + 2) ^ (2 * e) := by
  set F : Matrix m m ℝ := Matrix.of fun i j => ∏ k, (‖p i - p j‖ ^ 2 - f k i - g k j)
  have hF : F.rank ≤ (D + 2) ^ e := by
    have := E1088.rank_prod_le e (fun k => Matrix.of fun i j => ‖p i - p j‖ ^ 2 - f k i - g k j)
    refine this.trans ?_
    calc ∏ k : Fin e, (Matrix.of fun i j => ‖p i - p j‖ ^ 2 - f k i - g k j).rank
        ≤ ∏ _k : Fin e, (D + 2) := Finset.prod_le_prod' fun k _ => E1088.rank_sqdist_le _ _ _ _
      _ = (D + 2) ^ e := by simp
  have := E1088.card_le_rank_sq_of_kill F hdiag hkill
  calc Fintype.card m ≤ F.rank ^ 2 := this
    _ ≤ ((D + 2) ^ e) ^ 2 := Nat.pow_le_pow_left hF 2
    _ = (D + 2) ^ (2 * e) := by ring

private noncomputable def E1088.rankOn {K : Type*} [Field K] {α : Type*} {β : Type*} (B : α → β → K) (X : Finset α) (Y : Finset β) : ℕ :=
  (Matrix.of fun (i : X) (j : Y) => B i j).rank

private theorem E1088.rankOn_mono {K : Type*} [Field K] {α : Type*} {β : Type*} (B : α → β → K) {X X' : Finset α} {Y Y' : Finset β} (hX : X' ⊆ X)
    (hY : Y' ⊆ Y) : E1088.rankOn B X' Y' ≤ E1088.rankOn B X Y := by
  unfold E1088.rankOn
  have : (Matrix.of fun (i : X') (j : Y') => B i j) =
      (Matrix.of fun (i : X) (j : Y) => B i j).submatrix (fun i => ⟨i.1, hX i.2⟩)
        (fun j => ⟨j.1, hY j.2⟩) := by ext; simp
  rw [this]; exact E1088.rank_submatrix_le' _ _ _

private noncomputable def E1088.supp {K : Type*} [Field K] [DecidableEq K] {α : Type*} {β : Type*} (B : α → β → K) (X : Finset α) (Y : Finset β) : Finset (α × β) :=
  (X ×ˢ Y).filter fun p => B p.1 p.2 ≠ 0

private theorem E1088.card_le_rankOn_of_induced {K : Type*} [Field K] [DecidableEq K] {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (B : α → β → K) (X : Finset α) (Y : Finset β)
    (F : Finset (α × β)) (hF : F ⊆ X ×ˢ Y) (hind : ∀ p ∈ F, ∀ q ∈ F, B p.1 q.2 ≠ 0 ↔ p = q) :
    (Finset.card F) ≤ E1088.rankOn B X Y := by
  classical
  have hmem : ∀ p ∈ F, p.1 ∈ X ∧ p.2 ∈ Y := fun p hp => Finset.mem_product.1 (hF hp)
  let G : Matrix F F K := (Matrix.of fun (i : X) (j : Y) => B i j).submatrix
    (fun p => ⟨p.1.1, (hmem p.1 p.2).1⟩) (fun q => ⟨q.1.2, (hmem q.1 q.2).2⟩)
  have hG : G = Matrix.diagonal fun p => B p.1.1 p.1.2 := by
    ext p q
    by_cases h : p = q
    · subst h; simp [G]
    · have : ¬ (B p.1.1 q.1.2 ≠ 0) := fun h' =>
        h (Subtype.ext ((hind p.1 p.2 q.1 q.2).1 h'))
      simp only [ne_eq, Classical.not_not] at this
      simp [G, h, this]
  have h1 : G.rank = (Finset.card F) := by
    rw [hG, Matrix.rank_diagonal]
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (p := fun p : F => B p.1.1 p.1.2 ≠ 0)
      fun p => ((hind p.1 p.2 p.1 p.2).2 rfl))]
    simp
  rw [← h1]
  exact E1088.rank_submatrix_le' _ _ _

private theorem E1088.card_supp_eq_sum {K : Type*} [Field K] [DecidableEq K] {α : Type*} {β : Type*} (B : α → β → K) (X : Finset α) (Y : Finset β) :
    (Finset.card (E1088.supp B X Y)) = ∑ i ∈ X, (Finset.card (Y.filter fun j => B i j ≠ 0)) := by
  unfold E1088.supp
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm

private theorem E1088.card_supp_eq_sum' {K : Type*} [Field K] [DecidableEq K] {α : Type*} {β : Type*} (B : α → β → K) (X : Finset α) (Y : Finset β) :
    (Finset.card (E1088.supp B X Y)) = ∑ j ∈ Y, (Finset.card (X.filter fun i => B i j ≠ 0)) := by
  unfold E1088.supp
  rw [Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm

private theorem E1088.heavy_rows {K : Type*} [Field K] [DecidableEq K] {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (B : α → β → K) (X : Finset α) (Y : Finset β) (R : ℕ)
    (hnz : 16 * R * (Finset.card (E1088.supp B X Y)) ≤ (Finset.card X) * (Finset.card Y)) (hY : 0 < (Finset.card Y)) :
    4 * (Finset.card (X.filter fun i => ¬ 4 * R * (Finset.card (Y.filter fun j => B i j ≠ 0)) ≤ (Finset.card Y))) ≤ (Finset.card X) := by
  set H := X.filter fun i => ¬ 4 * R * (Finset.card (Y.filter fun j => B i j ≠ 0)) ≤ (Finset.card Y)
  have h1 : (Finset.card H) * (Finset.card Y) ≤ 4 * R * (Finset.card (E1088.supp B X Y)) := by
    rw [E1088.card_supp_eq_sum, Finset.mul_sum, Finset.card_eq_sum_ones, Finset.sum_mul]
    calc ∑ i ∈ H, 1 * (Finset.card Y) ≤ ∑ i ∈ H, 4 * R * (Finset.card (Y.filter fun j => B i j ≠ 0)) :=
          Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.1 hi).2; omega
      _ ≤ ∑ i ∈ X, 4 * R * (Finset.card (Y.filter fun j => B i j ≠ 0)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have : 4 * (Finset.card H) * (Finset.card Y) ≤ (Finset.card X) * (Finset.card Y) := by nlinarith
  exact Nat.le_of_mul_le_mul_right this hY

private theorem E1088.heavy_cols {K : Type*} [Field K] [DecidableEq K] {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (B : α → β → K) (X : Finset α) (Y : Finset β) (R : ℕ)
    (hnz : 16 * R * (Finset.card (E1088.supp B X Y)) ≤ (Finset.card X) * (Finset.card Y)) (hX : 0 < (Finset.card X)) :
    4 * (Finset.card (Y.filter fun j => ¬ 4 * R * (Finset.card (X.filter fun i => B i j ≠ 0)) ≤ (Finset.card X))) ≤ (Finset.card Y) := by
  set H := Y.filter fun j => ¬ 4 * R * (Finset.card (X.filter fun i => B i j ≠ 0)) ≤ (Finset.card X)
  have h1 : (Finset.card H) * (Finset.card X) ≤ 4 * R * (Finset.card (E1088.supp B X Y)) := by
    rw [E1088.card_supp_eq_sum', Finset.mul_sum, Finset.card_eq_sum_ones, Finset.sum_mul]
    calc ∑ i ∈ H, 1 * (Finset.card X) ≤ ∑ j ∈ H, 4 * R * (Finset.card (X.filter fun i => B i j ≠ 0)) :=
          Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.1 hi).2; omega
      _ ≤ ∑ j ∈ Y, 4 * R * (Finset.card (X.filter fun i => B i j ≠ 0)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have : 4 * (Finset.card H) * (Finset.card X) ≤ (Finset.card Y) * (Finset.card X) := by nlinarith
  exact Nat.le_of_mul_le_mul_right this hX

private theorem E1088.cleaning {K : Type*} [Field K] [DecidableEq K] {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (B : α → β → K) (X : Finset α) (Y : Finset β) (R : ℕ) (hR : 1 ≤ R)
    (hrank : E1088.rankOn B X Y ≤ R) (hnz : 16 * R * (Finset.card (E1088.supp B X Y)) ≤ (Finset.card X) * (Finset.card Y)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 2 * (Finset.card X') ∧ (Finset.card Y) ≤ 2 * (Finset.card Y') ∧ ∀ i ∈ X', ∀ j ∈ Y', B i j = 0 := by
  classical
  rcases Nat.eq_zero_or_pos (Finset.card X) with hX | hX
  · refine ⟨X, subset_refl _, Y, subset_refl _, by omega, by omega, fun i hi => ?_⟩
    simp_all
  rcases Nat.eq_zero_or_pos (Finset.card Y) with hY | hY
  · refine ⟨X, subset_refl _, Y, subset_refl _, by omega, by omega, fun i _ j hj => ?_⟩
    simp_all
  set X0 := X.filter fun i => 4 * R * (Finset.card (Y.filter fun j => B i j ≠ 0)) ≤ (Finset.card Y) with hX0
  set Y0 := Y.filter fun j => 4 * R * (Finset.card (X.filter fun i => B i j ≠ 0)) ≤ (Finset.card X) with hY0
  have hX0c : 3 * (Finset.card X) ≤ 4 * (Finset.card X0) := by
    have h := E1088.heavy_rows B X Y R hnz hY
    have := Finset.card_filter_add_card_filter_not (s := X) (fun i => 4 * R * (Finset.card (Y.filter fun j => B i j ≠ 0)) ≤ (Finset.card Y))
    rw [hX0]; omega
  have hY0c : 3 * (Finset.card Y) ≤ 4 * (Finset.card Y0) := by
    have h := E1088.heavy_cols B X Y R hnz hX
    have := Finset.card_filter_add_card_filter_not (s := Y) (fun j => 4 * R * (Finset.card (X.filter fun i => B i j ≠ 0)) ≤ (Finset.card X))
    rw [hY0]; omega
  set Mset := (X0 ×ˢ Y0).powerset.filter
    (fun F => ∀ p ∈ F, ∀ q ∈ F, B p.1 q.2 ≠ 0 ↔ p = q) with hMset
  have hne : Mset.Nonempty := ⟨∅, by simp [hMset]⟩
  obtain ⟨F, hFM, hFmax⟩ := Finset.exists_max_image Mset (fun F => (Finset.card F)) hne
  obtain ⟨hFsub, hFind⟩ := Finset.mem_filter.1 hFM
  rw [Finset.mem_powerset] at hFsub
  have hFsub' : F ⊆ X ×ˢ Y := hFsub.trans (Finset.product_subset_product (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))
  have hFR : (Finset.card F) ≤ R := (E1088.card_le_rankOn_of_induced B X Y F hFsub' hFind).trans hrank
  set NC := X0.filter fun i => ∃ q ∈ F, B i q.2 ≠ 0 with hNC
  set NR := Y0.filter fun j => ∃ p ∈ F, B p.1 j ≠ 0 with hNR
  have hNCc : 4 * (Finset.card NC) ≤ (Finset.card X) := by
    have hsub : NC ⊆ F.biUnion fun q => X.filter fun i => B i q.2 ≠ 0 := by
      intro i hi
      obtain ⟨hi0, q, hq, hb⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi0).1, hb⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ q ∈ F, 4 * R * (Finset.card (X.filter fun i => B i q.2 ≠ 0)) ≤ (Finset.card X) := fun q hq =>
      (Finset.mem_filter.1 (Finset.mem_product.1 (hFsub hq)).2).2
    have h3 : 4 * R * (Finset.card NC) ≤ (Finset.card F) * (Finset.card X) := by
      calc 4 * R * (Finset.card NC) ≤ 4 * R * ∑ q ∈ F, (Finset.card (X.filter fun i => B i q.2 ≠ 0)) :=
            Nat.mul_le_mul_left _ h1
        _ = ∑ q ∈ F, 4 * R * (Finset.card (X.filter fun i => B i q.2 ≠ 0)) := by rw [Finset.mul_sum]
        _ ≤ ∑ q ∈ F, (Finset.card X) := Finset.sum_le_sum h2
        _ = (Finset.card F) * (Finset.card X) := by simp
    have h4 : 4 * R * (Finset.card NC) ≤ R * (Finset.card X) := h3.trans (Nat.mul_le_mul_right _ hFR)
    have : R * (4 * (Finset.card NC)) ≤ R * (Finset.card X) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hNRc : 4 * (Finset.card NR) ≤ (Finset.card Y) := by
    have hsub : NR ⊆ F.biUnion fun p => Y.filter fun j => B p.1 j ≠ 0 := by
      intro j hj
      obtain ⟨hj0, p, hp, hb⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj0).1, hb⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ p ∈ F, 4 * R * (Finset.card (Y.filter fun j => B p.1 j ≠ 0)) ≤ (Finset.card Y) := fun p hp =>
      (Finset.mem_filter.1 (Finset.mem_product.1 (hFsub hp)).1).2
    have h3 : 4 * R * (Finset.card NR) ≤ (Finset.card F) * (Finset.card Y) := by
      calc 4 * R * (Finset.card NR) ≤ 4 * R * ∑ p ∈ F, (Finset.card (Y.filter fun j => B p.1 j ≠ 0)) :=
            Nat.mul_le_mul_left _ h1
        _ = ∑ p ∈ F, 4 * R * (Finset.card (Y.filter fun j => B p.1 j ≠ 0)) := by rw [Finset.mul_sum]
        _ ≤ ∑ p ∈ F, (Finset.card Y) := Finset.sum_le_sum h2
        _ = (Finset.card F) * (Finset.card Y) := by simp
    have h4 : 4 * R * (Finset.card NR) ≤ R * (Finset.card Y) := h3.trans (Nat.mul_le_mul_right _ hFR)
    have : R * (4 * (Finset.card NR)) ≤ R * (Finset.card Y) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  refine ⟨X0 \ NC, Finset.sdiff_subset.trans (Finset.filter_subset _ _), Y0 \ NR,
    Finset.sdiff_subset.trans (Finset.filter_subset _ _), ?_, ?_, ?_⟩
  · have := Finset.le_card_sdiff NC X0; omega
  · have := Finset.le_card_sdiff NR Y0; omega
  · intro i hi j hj
    by_contra hb
    obtain ⟨hi0, hiN⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨hj0, hjN⟩ := Finset.mem_sdiff.1 hj
    have hiq : ∀ q ∈ F, B i q.2 = 0 := fun q hq => by
      by_contra h; exact hiN (Finset.mem_filter.2 ⟨hi0, q, hq, h⟩)
    have hjp : ∀ p ∈ F, B p.1 j = 0 := fun p hp => by
      by_contra h; exact hjN (Finset.mem_filter.2 ⟨hj0, p, hp, h⟩)
    have hnot : (i, j) ∉ F := fun h => hb (hiq _ h)
    have hmem : Insert.insert (i, j) F ∈ Mset := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset (Finset.mem_product.2 ⟨hi0, hj0⟩) hFsub), ?_⟩
      intro p hp q hq
      rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
      · simpa using hb
      · simp only [hiq q hq, ne_eq, not_true_eq_false, false_iff]
        rintro rfl; exact hnot hq
      · simp only [hjp p hp, ne_eq, not_true_eq_false, false_iff]
        rintro rfl; exact hnot hp
      · exact hFind p hp q hq
    have := hFmax _ hmem
    rw [Finset.card_insert_of_notMem hnot] at this
    omega

private theorem E1088.rank_sqdist_le_affine {d : ℕ} {m n : Type*} [Fintype m] [Fintype n] (X : Finset (ℝ^d)) (D : ℕ)
    (hD : E1088.affDim X ≤ D) (p : m → ℝ^d) (q : n → ℝ^d) (hp : ∀ i, p i ∈ X) (hq : ∀ j, q j ∈ X)
    (f : m → ℝ) (g : n → ℝ) :
    (Matrix.of fun i j => ‖p i - q j‖ ^ 2 - f i - g j).rank ≤ D + 2 := by
  classical
  rcases X.eq_empty_or_nonempty with hX | ⟨x0, hx0⟩
  ·
    rcases isEmpty_or_nonempty m with hm | ⟨⟨i⟩⟩
    · exact (Matrix.rank_le_card_height _).trans (by simp)
    · exact absurd (hp i) (by simp [hX])
  set V := vectorSpan ℝ (X : Set (ℝ^d)) with hV
  set b := stdOrthonormalBasis ℝ V with hb
  set k := Module.finrank ℝ V with hk
  have hkD : k ≤ D := hD
  have hmem : ∀ y ∈ X, y - x0 ∈ V := fun y hy =>
    vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx0)
  set a : m → V := fun i => ⟨p i - x0, hmem _ (hp i)⟩
  set c : n → V := fun j => ⟨q j - x0, hmem _ (hq j)⟩
  have hinner : ∀ i j, Inner.inner ℝ (p i - x0) (q j - x0) =
      ∑ t : Fin k, Inner.inner ℝ (a i) (b t) * Inner.inner ℝ (b t) (c j) := by
    intro i j
    rw [b.sum_inner_mul_inner (a i) (c j)]
    rfl
  have : (Matrix.of fun i j => ‖p i - q j‖ ^ 2 - f i - g j) =
      (Matrix.of fun i (t : Fin k ⊕ Fin 2) => Sum.elim (fun t => -2 * Inner.inner ℝ (a i) (b t))
        (fun t => if t = 0 then ‖p i - x0‖ ^ 2 - f i else 1) t) *
      (Matrix.of fun (t : Fin k ⊕ Fin 2) j => Sum.elim (fun t => Inner.inner ℝ (b t) (c j))
        (fun t => if t = 0 then 1 else ‖q j - x0‖ ^ 2 - g j) t) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false, mul_one,
      one_mul]
    have e : p i - q j = (p i - x0) - (q j - x0) := by abel
    rw [e, norm_sub_sq_real, hinner i j]
    have h2 : ∑ t : Fin k, -2 * Inner.inner ℝ (a i) (b t) * Inner.inner ℝ (b t) (c j) =
        -2 * ∑ t : Fin k, Inner.inner ℝ (a i) (b t) * Inner.inner ℝ (b t) (c j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]
    ring
  rw [this]
  exact (E1088.rank_mul_le_card _ _).trans (by simp; omega)

private noncomputable def E1088.degIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) : ℕ := (Finset.card (s.filter (G.Adj v)))

private theorem E1088.degIn_mono {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s s' : Finset V} (h : s' ⊆ s) (v : V) : E1088.degIn G s' v ≤ E1088.degIn G s v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

private theorem E1088.caro_wei_harmonic {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ∀ (s : Finset V), ∃ t ⊆ s, (t : Set V).Pairwise (fun a b => ¬ G.Adj a b) ∧
    ∑ v ∈ s, (1 : ℝ) / (E1088.degIn G s v + 1) ≤ (Finset.card t) := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_refl _, by simp, by simp⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image s (E1088.degIn G s) hne
    set Nv := s.filter (G.Adj v) with hNv
    set s' := s \ Insert.insert v Nv with hs'
    have hsub : s' ⊂ s := by
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      have := h hv
      simp [hs'] at this
    obtain ⟨t', ht's, hind, hsum⟩ := ih s' hsub
    have hvt' : v ∉ t' := fun h => by
      have := ht's h; simp [hs'] at this
    refine ⟨Insert.insert v t', Finset.insert_subset hv (ht's.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.coe_insert]
      refine hind.insert fun b hb hvb => ?_
      have hb' := ht's hb
      simp only [hs', Finset.mem_sdiff, Finset.mem_insert, hNv, Finset.mem_filter, not_or, not_and] at hb'
      constructor
      · intro hadj; exact hb'.2.2 hb'.1 hadj
      · intro hadj; exact hb'.2.2 hb'.1 (G.adj_symm hadj)
    · rw [Finset.card_insert_of_notMem hvt', Nat.cast_add, Nat.cast_one]
      have hsplit : s = Insert.insert v Nv ∪ s' := by
        rw [hs', Finset.union_sdiff_of_subset (Finset.insert_subset hv (Finset.filter_subset _ _))]
      have hdisj : Disjoint (Insert.insert v Nv) s' := Finset.disjoint_sdiff
      rw [hsplit, Finset.sum_union hdisj]
      rw [← hsplit]
      have hvN : v ∉ Nv := fun h => G.loopless.irrefl v (Finset.mem_filter.1 h).2
      have h1 : ∑ u ∈ Insert.insert v Nv, (1 : ℝ) / (E1088.degIn G s u + 1) ≤ 1 := by
        calc ∑ u ∈ Insert.insert v Nv, (1 : ℝ) / (E1088.degIn G s u + 1)
            ≤ ∑ _u ∈ Insert.insert v Nv, (1 : ℝ) / (E1088.degIn G s v + 1) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hus : u ∈ s := by
                rcases Finset.mem_insert.1 hu with rfl | hu
                · exact hv
                · exact (Finset.mem_filter.1 hu).1
              apply one_div_le_one_div_of_le (by positivity)
              have := hmin u hus
              exact_mod_cast Nat.add_le_add_right this 1
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_insert_of_notMem hvN, nsmul_eq_mul]
              have : (E1088.degIn G s v : ℝ) = (Finset.card Nv) := rfl
              rw [this]; push_cast
              exact mul_one_div_cancel (Nat.cast_add_one_ne_zero _)
      have h2 : ∑ u ∈ s', (1 : ℝ) / (E1088.degIn G s u + 1) ≤
          ∑ u ∈ s', (1 : ℝ) / (E1088.degIn G s' u + 1) := by
        refine Finset.sum_le_sum fun u _ => ?_
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right (E1088.degIn_mono G Finset.sdiff_subset u) 1
      linarith

private theorem E1088.caro_wei {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : ∃ t ⊆ s, (t : Set V).Pairwise (fun a b => ¬ G.Adj a b) ∧
    (((Finset.card s) : ℝ)) ^ 2 ≤ (Finset.card t) * ∑ v ∈ s, ((E1088.degIn G s v : ℝ) + 1) := by
  obtain ⟨t, hts, hind, hsum⟩ := E1088.caro_wei_harmonic G s
  refine ⟨t, hts, hind, ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hpos : 0 < ∑ v ∈ s, ((E1088.degIn G s v : ℝ) + 1) :=
    Finset.sum_pos (fun v _ => by positivity) hne
  have hCS := Finset.sq_sum_div_le_sum_sq_div s (fun _ => (1 : ℝ))
    (g := fun v => (E1088.degIn G s v : ℝ) + 1) (fun v _ => by positivity)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_pow] at hCS
  have : ((Finset.card s) : ℝ) ^ 2 / ∑ v ∈ s, ((E1088.degIn G s v : ℝ) + 1) ≤ (Finset.card t) := hCS.trans hsum
  rwa [div_le_iff₀ hpos] at this

private theorem E1088.kill_bound {ι : Type*} [DecidableEq ι] (W : Finset ι) (F : ι → ι → ℝ) (m Δ : ℕ) (hrank : E1088.rankOn F W W ≤ m)
    (hdiag : ∀ b ∈ W, F b b ≠ 0)
    (hsurv : ∀ b ∈ W, (Finset.card (W.filter fun x => x ≠ b ∧ F b x ≠ 0)) ≤ Δ) :
    (Finset.card W) ≤ m ^ 2 * (Δ + 1) := by
  classical
  let G : SimpleGraph ι := SimpleGraph.fromRel fun a b => F a b ≠ 0 ∧ F b a ≠ 0
  have hdeg : ∀ b ∈ W, E1088.degIn G W b ≤ Δ := by
    intro b hb
    refine (Finset.card_le_card fun x hx => ?_).trans (hsurv b hb)
    obtain ⟨hxW, hadj⟩ := Finset.mem_filter.1 hx
    rw [SimpleGraph.fromRel_adj] at hadj
    refine Finset.mem_filter.2 ⟨hxW, hadj.1.symm, ?_⟩
    rcases hadj.2 with h | h
    · exact h.1
    · exact h.2
  obtain ⟨I, hIW, hind, hcw⟩ := E1088.caro_wei G W
  have h1 : ((Finset.card W) : ℝ) ≤ (Finset.card I) * (Δ + 1) := by
    rcases W.eq_empty_or_nonempty with hW | hW
    · simp only [hW, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum : ∑ v ∈ W, ((E1088.degIn G W v : ℝ) + 1) ≤ (Finset.card W) * ((Δ : ℝ) + 1) := by
      calc ∑ v ∈ W, ((E1088.degIn G W v : ℝ) + 1) ≤ ∑ _v ∈ W, ((Δ : ℝ) + 1) :=
            Finset.sum_le_sum fun v hv => by have := hdeg v hv; push_cast; exact_mod_cast
              (show E1088.degIn G W v + 1 ≤ Δ + 1 by omega)
        _ = (Finset.card W) * ((Δ : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hWpos : (0 : ℝ) < (Finset.card W) := by exact_mod_cast Finset.card_pos.2 hW
    have : ((Finset.card W) : ℝ) ^ 2 ≤ (Finset.card I) * ((Finset.card W) * ((Δ : ℝ) + 1)) :=
      hcw.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
    nlinarith
  have h2 : (Finset.card I) ≤ m ^ 2 := by
    have hH := E1088.card_le_rank_sq_of_kill (Matrix.of fun (i : I) (j : I) => F i j)
      (fun i => hdiag i (hIW i.2)) (fun i j hij => by
        by_contra h
        push Not at h
        have hne : (i : ι) ≠ j := fun e => hij (Subtype.ext e)
        exact hind i.2 j.2 hne ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨h.1, h.2⟩⟩))
    have hr : (Matrix.of fun (i : I) (j : I) => F i j).rank ≤ m :=
      (E1088.rankOn_mono F hIW hIW).trans hrank
    simp only [Fintype.card_coe] at hH
    exact hH.trans (Nat.pow_le_pow_left hr 2)
  have h3 : (((Finset.card I) : ℕ) : ℝ) ≤ (m ^ 2 : ℕ) := by exact_mod_cast h2
  have : ((Finset.card W) : ℝ) ≤ (m ^ 2 : ℕ) * ((Δ : ℝ) + 1) :=
    h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  exact_mod_cast this

private theorem E1088.kill_bound_geometric {ι : Type*} [DecidableEq ι] {D : ℕ} (W : Finset ι) (p : ι → EuclideanSpace ℝ (Fin D)) (e Δ : ℕ)
    (f g : Fin e → ι → ℝ)
    (hdiag : ∀ b ∈ W, ∏ k, (‖p b - p b‖ ^ 2 - f k b - g k b) ≠ 0)
    (hsurv : ∀ b ∈ W, (Finset.card (W.filter fun x => x ≠ b ∧
      ∏ k, (‖p b - p x‖ ^ 2 - f k b - g k x) ≠ 0)) ≤ Δ) :
    (Finset.card W) ≤ ((D + 2) ^ e) ^ 2 * (Δ + 1) := by
  refine E1088.kill_bound W (fun b x => ∏ k, (‖p b - p x‖ ^ 2 - f k b - g k x)) ((D + 2) ^ e) Δ ?_
    hdiag hsurv
  unfold E1088.rankOn
  have := E1088.rank_prod_le e (fun k => Matrix.of fun (i : W) (j : W) =>
    ‖p i - p j‖ ^ 2 - f k i - g k j)
  refine this.trans ?_
  calc ∏ k : Fin e, (Matrix.of fun (i : W) (j : W) => ‖p i - p j‖ ^ 2 - f k i - g k j).rank
      ≤ ∏ _k : Fin e, (D + 2) := Finset.prod_le_prod' fun k _ =>
        E1088.rank_sqdist_le (fun i : W => p i) (fun j : W => p j) (fun i : W => f k i)
          (fun j : W => g k j)
    _ = (D + 2) ^ e := by simp

private theorem E1088.card_le_of_cover3 {α : Type*} [DecidableEq α] {X A B C : Finset α}
    (h : ∀ x ∈ X, x ∈ A ∨ x ∈ B ∨ x ∈ C) : (Finset.card X) ≤ (Finset.card A) + (Finset.card B) + (Finset.card C) := by
  have hsub : X ⊆ A ∪ B ∪ C := by
    intro x hx
    rcases h x hx with h | h | h <;> simp [h]
  calc (Finset.card X) ≤ (Finset.card (A ∪ B ∪ C)) := Finset.card_le_card hsub
    _ ≤ (Finset.card (A ∪ B)) + (Finset.card C) := Finset.card_union_le _ _
    _ ≤ (Finset.card A) + (Finset.card B) + (Finset.card C) := by have := Finset.card_union_le A B; omega

private theorem E1088.half_split {α : Type*} (X : Finset α) (p : α → Prop) [DecidablePred p] :
    (Finset.card X) ≤ 2 * (Finset.card (X.filter p)) ∨ (Finset.card X) ≤ 2 * (Finset.card (X.filter fun x => ¬ p x)) := by
  have := Finset.card_filter_add_card_filter_not (s := X) p
  omega

private theorem E1088.exists_median {α : Type*} (X : Finset α) (hX : X.Nonempty) (a : α → ℝ) :
    ∃ θ, 2 * (Finset.card (X.filter fun x => a x < θ)) ≤ (Finset.card X) ∧ 2 * (Finset.card (X.filter fun x => θ < a x)) ≤ (Finset.card X) := by
  classical
  set V := X.filter fun x => 2 * (Finset.card (X.filter fun y => a y < a x)) ≤ (Finset.card X) with hV
  have hVne : V.Nonempty := by
    obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image X a hX
    refine ⟨x0, Finset.mem_filter.2 ⟨hx0, ?_⟩⟩
    have : X.filter (fun y => a y < a x0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun y hy => not_lt.2 (hmin y hy)
    simp [this]
  obtain ⟨xs, hxs, hmax⟩ := Finset.exists_max_image V a hVne
  refine ⟨a xs, (Finset.mem_filter.1 hxs).2, ?_⟩
  by_contra hcon
  push Not at hcon
  have hne : (X.filter fun x => a xs < a x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hcon; simp at hcon
  obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image _ a hne
  obtain ⟨hyX, hya⟩ := Finset.mem_filter.1 hy
  have heq : X.filter (fun z => a z < a y) = X.filter (fun z => ¬ a xs < a z) := by
    ext z
    simp only [Finset.mem_filter, not_lt]
    constructor
    · rintro ⟨hz, hzy⟩
      refine ⟨hz, ?_⟩
      by_contra h
      push Not at h
      exact absurd (hymin z (Finset.mem_filter.2 ⟨hz, h⟩)) (not_le.2 hzy)
    · rintro ⟨hz, hzx⟩
      exact ⟨hz, lt_of_le_of_lt hzx hya⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := X) (fun z => a xs < a z)
  have hyV : y ∈ V := by
    refine Finset.mem_filter.2 ⟨hyX, ?_⟩
    rw [heq]; omega
  exact absurd (hmax y hyV) (not_le.2 hya)

private theorem E1088.card_trichotomy {α : Type*} (X : Finset α) (a : α → ℝ) (θ : ℝ) :
    (Finset.card (X.filter fun x => a x < θ)) + (Finset.card (X.filter fun x => a x = θ)) +
      (Finset.card (X.filter fun x => θ < a x)) = (Finset.card X) := by
  classical
  have e1 := Finset.card_filter_add_card_filter_not (s := X) (fun x => a x < θ)
  have e2 := Finset.card_filter_add_card_filter_not (s := X.filter fun x => ¬ a x < θ)
    (fun x => a x = θ)
  simp only [Finset.filter_filter] at e2
  have h1 : X.filter (fun x => ¬ a x < θ ∧ a x = θ) = X.filter (fun x => a x = θ) :=
    Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
  have h2 : X.filter (fun x => ¬ a x < θ ∧ ¬ a x = θ) = X.filter (fun x => θ < a x) :=
    Finset.filter_congr fun x _ => ⟨fun h => lt_of_le_of_ne (not_lt.1 h.1) (Ne.symm h.2),
      fun h => ⟨not_lt.2 h.le, h.ne'⟩⟩
  rw [h1, h2] at e2
  omega

private theorem E1088.lemmaA {α : Type*} {β : Type*} (X : Finset α) (Y : Finset β) (hX : X.Nonempty) (a : α → ℝ) (b : β → ℝ) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 4 * (Finset.card X') ∧ (Finset.card Y) ≤ 2 * (Finset.card Y') ∧
      ((∃ c, ∀ x ∈ X', a x = c) ∨
       (∃ θ, (∀ x ∈ X', θ < a x) ∧ ∀ w ∈ Y', b w ≤ θ) ∨
       (∃ θ, (∀ x ∈ X', a x < θ) ∧ ∀ w ∈ Y', θ ≤ b w)) := by
  classical
  obtain ⟨θ, h1, h2⟩ := E1088.exists_median X hX a
  have h3 := E1088.card_trichotomy X a θ
  by_cases hc : (Finset.card X) ≤ 4 * (Finset.card (X.filter fun x => a x = θ))
  · exact ⟨_, Finset.filter_subset _ _, Y, subset_refl _, hc, by omega,
      Or.inl ⟨θ, fun x hx => (Finset.mem_filter.1 hx).2⟩⟩
  rcases E1088.half_split Y (fun w => b w ≤ θ) with hY | hY
  · refine ⟨X.filter fun x => θ < a x, Finset.filter_subset _ _, _, Finset.filter_subset _ _, by omega, hY,
      Or.inr (Or.inl ⟨θ, fun x hx => (Finset.mem_filter.1 hx).2, fun w hw => (Finset.mem_filter.1 hw).2⟩)⟩
  · refine ⟨X.filter fun x => a x < θ, Finset.filter_subset _ _, _, Finset.filter_subset _ _, by omega, hY,
      Or.inr (Or.inr ⟨θ, fun x hx => (Finset.mem_filter.1 hx).2,
        fun w hw => le_of_lt (not_le.1 (Finset.mem_filter.1 hw).2)⟩)⟩

private theorem E1088.lemmaB {α : Type*} {β : Type*} (X : Finset α) (Y : Finset β) (hY : Y.Nonempty) (D : α → ℝ) (E : β → ℝ)
    (hD : ∀ x ∈ X, 0 < D x) (_hE : ∀ w ∈ Y, 0 ≤ E w) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 4 * (Finset.card X') ∧ (Finset.card Y) ≤ 4 * (Finset.card Y') ∧
      ((∀ x ∈ X', ∀ w ∈ Y', 2 * E w ≤ D x) ∨
       (∀ x ∈ X', ∀ w ∈ Y', 2 * D x ≤ E w) ∨
       (∃ s > 0, (∀ x ∈ X', s / 4 < D x ∧ D x < 4 * s) ∧
          ∀ w ∈ Y', s / 4 < E w ∧ E w < 4 * s)) := by
  classical
  obtain ⟨s, h1, h2⟩ := E1088.exists_median Y hY E
  have h3 := E1088.card_trichotomy Y E s
  have hle : (Finset.card Y) ≤ 2 * (Finset.card (Y.filter fun w => E w ≤ s)) := by
    have := E1088.card_le_of_cover3 (X := Y) (A := Y.filter fun w => E w ≤ s)
      (B := Y.filter fun w => s < E w) (C := ∅) (fun w hw => by
        rcases le_or_gt (E w) s with h | h
        · exact Or.inl (Finset.mem_filter.2 ⟨hw, h⟩)
        · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hw, h⟩)))
    simp at this; omega
  have hge : (Finset.card Y) ≤ 2 * (Finset.card (Y.filter fun w => s ≤ E w)) := by
    have := E1088.card_le_of_cover3 (X := Y) (A := Y.filter fun w => s ≤ E w)
      (B := Y.filter fun w => E w < s) (C := ∅) (fun w hw => by
        rcases le_or_gt s (E w) with h | h
        · exact Or.inl (Finset.mem_filter.2 ⟨hw, h⟩)
        · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hw, h⟩)))
    simp at this; omega
  rcases le_or_gt s 0 with hs | hs
  · refine ⟨X, subset_refl _, Y.filter fun w => E w ≤ s, Finset.filter_subset _ _, by omega, by omega,
      Or.inl ?_⟩
    intro x hx w hw
    have := (Finset.mem_filter.1 hw).2
    have := hD x hx
    linarith
  by_cases hA : (Finset.card X) ≤ 4 * (Finset.card (X.filter fun x => 2 * s ≤ D x))
  · refine ⟨_, Finset.filter_subset _ _, Y.filter fun w => E w ≤ s, Finset.filter_subset _ _, hA, by omega,
      Or.inl ?_⟩
    intro x hx w hw
    have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hw).2; linarith
  by_cases hB : (Finset.card X) ≤ 4 * (Finset.card (X.filter fun x => D x ≤ s / 2))
  · refine ⟨_, Finset.filter_subset _ _, Y.filter fun w => s ≤ E w, Finset.filter_subset _ _, hB, by omega,
      Or.inr (Or.inl ?_)⟩
    intro x hx w hw
    have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hw).2; linarith
  set R1 := X.filter fun x => s / 2 < D x ∧ D x < 2 * s with hR1
  have hR1c : (Finset.card X) ≤ 2 * (Finset.card R1) := by
    have := E1088.card_le_of_cover3 (X := X) (A := R1) (B := X.filter fun x => 2 * s ≤ D x)
      (C := X.filter fun x => D x ≤ s / 2) (fun x hx => by
        by_cases h1 : 2 * s ≤ D x
        · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hx, h1⟩))
        by_cases h2 : D x ≤ s / 2
        · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨hx, h2⟩))
        exact Or.inl (Finset.mem_filter.2 ⟨hx, not_le.1 h2, not_le.1 h1⟩))
    omega
  by_cases hC : (Finset.card Y) ≤ 4 * (Finset.card (Y.filter fun w => E w ≤ s / 4))
  · refine ⟨R1, Finset.filter_subset _ _, _, Finset.filter_subset _ _, by omega, hC, Or.inl ?_⟩
    intro x hx w hw
    have := (Finset.mem_filter.1 hx).2.1; have := (Finset.mem_filter.1 hw).2; linarith
  by_cases hC' : (Finset.card Y) ≤ 4 * (Finset.card (Y.filter fun w => 4 * s ≤ E w))
  · refine ⟨R1, Finset.filter_subset _ _, _, Finset.filter_subset _ _, by omega, hC', Or.inr (Or.inl ?_)⟩
    intro x hx w hw
    have := (Finset.mem_filter.1 hx).2.2; have := (Finset.mem_filter.1 hw).2; linarith
  set C1 := Y.filter fun w => s / 4 < E w ∧ E w < 4 * s with hC1
  have hC1c : (Finset.card Y) ≤ 2 * (Finset.card C1) := by
    have := E1088.card_le_of_cover3 (X := Y) (A := C1) (B := Y.filter fun w => E w ≤ s / 4)
      (C := Y.filter fun w => 4 * s ≤ E w) (fun w hw => by
        by_cases h1 : E w ≤ s / 4
        · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hw, h1⟩))
        by_cases h2 : 4 * s ≤ E w
        · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨hw, h2⟩))
        exact Or.inl (Finset.mem_filter.2 ⟨hw, not_le.1 h1, not_le.1 h2⟩))
    omega
  refine ⟨R1, Finset.filter_subset _ _, C1, Finset.filter_subset _ _, by omega, by omega,
    Or.inr (Or.inr ⟨s, hs, fun x hx => ?_, fun w hw => (Finset.mem_filter.1 hw).2⟩)⟩
  have := (Finset.mem_filter.1 hx).2
  constructor <;> linarith [this.1, this.2]

private abbrev E1088.TF (α β : Type*) := Sum (α → ℝ) (β → ℝ)

private abbrev E1088.TF.row {α β : Type*} (a : α → ℝ) : E1088.TF α β := Sum.inl a

private abbrev E1088.TF.col {α β : Type*} (b : β → ℝ) : E1088.TF α β := Sum.inr b

private noncomputable def E1088.TF.eval {α : Type*} {β : Type*} : E1088.TF α β → α → β → ℝ
  | Sum.inl a => fun x _ => a x
  | Sum.inr b => fun _ w => b w

private noncomputable def E1088.TF.rp {α : Type*} {β : Type*} : E1088.TF α β → α → ℝ
  | Sum.inl a => a
  | Sum.inr _ => 0

private noncomputable def E1088.TF.cp {α : Type*} {β : Type*} : E1088.TF α β → β → ℝ
  | Sum.inl _ => 0
  | Sum.inr b => b

private theorem E1088.TF.eval_eq {α : Type*} {β : Type*} (t : E1088.TF α β) (x : α) (w : β) : t.eval x w = t.rp x + t.cp w := by
  cases t <;> simp [E1088.TF.eval, E1088.TF.rp, E1088.TF.cp]

private noncomputable def E1088.Covers {α : Type*} {β : Type*} {ι : Type*} (M : α → β → ℝ) (τ : ι → E1088.TF α β) (S : Finset ι) (X : Finset α) (Y : Finset β) :
    Prop :=
  ∀ x ∈ X, ∀ w ∈ Y, ∃ t ∈ S, M x w = (τ t).eval x w

private theorem E1088.Covers.mono {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] {M : α → β → ℝ} {τ : ι → E1088.TF α β} {S : Finset ι} {X X' : Finset α}
    {Y Y' : Finset β} (h : E1088.Covers M τ S X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    E1088.Covers M τ S X' Y' := fun x hx w hw => h x (hX hx) w (hY hw)

private noncomputable def E1088.Comparable {α : Type*} {β : Type*} (g : α → β → ℝ) (c : ℝ) (X : Finset α) (Y : Finset β) : Prop :=
  ∃ qr : α → ℝ, ∃ qc : β → ℝ, (∀ x ∈ X, 0 < qr x) ∧ (∀ w ∈ Y, 0 < qc w) ∧
    ∀ x ∈ X, ∀ w ∈ Y, qr x * qc w ≤ |g x w| ∧ |g x w| ≤ c * (qr x * qc w)

private theorem E1088.Comparable.mono {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β → ℝ} {c : ℝ} {X X' : Finset α} {Y Y' : Finset β}
    (h : E1088.Comparable g c X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : E1088.Comparable g c X' Y' := by
  obtain ⟨qr, qc, h1, h2, h3⟩ := h
  exact ⟨qr, qc, fun x hx => h1 x (hX hx), fun w hw => h2 w (hY hw),
    fun x hx w hw => h3 x (hX hx) w (hY hw)⟩

private noncomputable def E1088.StrictSign {α : Type*} {β : Type*} (g : α → β → ℝ) (X : Finset α) (Y : Finset β) : Prop :=
  (∀ x ∈ X, ∀ w ∈ Y, 0 < g x w) ∨ (∀ x ∈ X, ∀ w ∈ Y, g x w < 0)

private theorem E1088.StrictSign.mono {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β → ℝ} {X X' : Finset α} {Y Y' : Finset β}
    (h : E1088.StrictSign g X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : E1088.StrictSign g X' Y' := by
  rcases h with h | h
  · exact Or.inl fun x hx w hw => h x (hX hx) w (hY hw)
  · exact Or.inr fun x hx w hw => h x (hX hx) w (hY hw)

private theorem E1088.sum_comparable {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β) (hY : Y.Nonempty) (D : α → ℝ)
    (E : β → ℝ) (hD : ∀ x ∈ X, 0 < D x) (hE : ∀ w ∈ Y, 0 ≤ E w) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 4 * (Finset.card X') ∧ (Finset.card Y) ≤ 4 * (Finset.card Y') ∧
      E1088.Comparable (fun x w => D x + E w) 32 X' Y' := by
  obtain ⟨X', hX', Y', hY', h1, h2, h⟩ := E1088.lemmaB X Y hY D E hD hE
  refine ⟨X', hX', Y', hY', h1, h2, ?_⟩
  rcases X'.eq_empty_or_nonempty with hXe | hX0
  · exact ⟨fun _ => 1, fun _ => 1, fun _ _ => one_pos, fun _ _ => one_pos, by simp [hXe]⟩
  rcases h with h | h | ⟨s, hs, hDs, hEs⟩
  · refine ⟨D, fun _ => 1, fun x hx => hD x (hX' hx), fun _ _ => one_pos, fun x hx w hw => ?_⟩
    have := hD x (hX' hx); have := hE w (hY' hw); have := h x hx w hw
    rw [abs_of_pos (by linarith)]
    constructor <;> nlinarith
  · refine ⟨fun _ => 1, E, fun _ _ => one_pos, fun w hw => ?_, fun x hx w hw => ?_⟩
    · obtain ⟨x, hx⟩ := hX0
      have := hD x (hX' hx); have := h x hx w hw; linarith
    · have := hD x (hX' hx); have := hE w (hY' hw); have := h x hx w hw
      rw [abs_of_pos (by linarith)]
      constructor <;> nlinarith
  · refine ⟨fun _ => s / 4, fun _ => 1, fun _ _ => by positivity, fun _ _ => one_pos,
      fun x hx w hw => ?_⟩
    have := hDs x hx; have := hEs w hw
    rw [abs_of_pos (by linarith)]
    constructor <;> nlinarith

private theorem E1088.three_split {α : Type*} [DecidableEq α] (X : Finset α) (g : α → ℝ) :
    (Finset.card X) ≤ 3 * (Finset.card (X.filter fun x => g x < 0)) ∨ (Finset.card X) ≤ 3 * (Finset.card (X.filter fun x => g x = 0)) ∨
      (Finset.card X) ≤ 3 * (Finset.card (X.filter fun x => 0 < g x)) := by
  have := E1088.card_trichotomy X g 0
  omega

private theorem E1088.comparable_row {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β) (g : α → ℝ) (hg : ∀ x ∈ X, g x ≠ 0) :
    E1088.Comparable (fun x _ => g x) 32 X Y :=
  ⟨fun x => |g x|, fun _ => 1, fun x hx => abs_pos.2 (hg x hx), fun _ _ => one_pos,
    fun x hx w hw => by
      have := abs_nonneg (g x)
      simp only [mul_one]; constructor <;> linarith⟩

private theorem E1088.comparable_col {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β) (g : β → ℝ) (hg : ∀ w ∈ Y, g w ≠ 0) :
    E1088.Comparable (fun _ w => g w) 32 X Y :=
  ⟨fun _ => 1, fun w => |g w|, fun _ _ => one_pos, fun w hw => abs_pos.2 (hg w hw),
    fun x hx w hw => by
      have := abs_nonneg (g w)
      simp only [one_mul]; constructor <;> linarith⟩

private theorem E1088.gap_lemma {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β) (hX : X.Nonempty) (hY : Y.Nonempty)
    (A : α → ℝ) (B : β → ℝ) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 16 * (Finset.card X') ∧ (Finset.card Y) ≤ 16 * (Finset.card Y') ∧
      ((∀ x ∈ X', ∀ w ∈ Y', A x + B w = 0) ∨
        (E1088.StrictSign (fun x w => A x + B w) X' Y' ∧
          E1088.Comparable (fun x w => A x + B w) 32 X' Y')) := by
  obtain ⟨X1, hX1, Y1, hY1, c1, c2, h⟩ := E1088.lemmaA X Y hX A (fun w => -B w)
  have hY1ne : Y1.Nonempty := by
    rw [← Finset.card_pos]; have := Finset.card_pos.2 hY; omega
  rcases h with ⟨c, hc⟩ | ⟨θ, hA, hB⟩ | ⟨θ, hA, hB⟩
  ·
    rcases E1088.three_split Y1 (fun w => c + B w) with h | h | h
    · refine ⟨X1, hX1, Y1.filter fun w => c + B w < 0, (Finset.filter_subset _ _).trans hY1, by omega,
        by omega, Or.inr ⟨?_, ?_⟩⟩
      · exact Or.inr fun x hx w hw => by show A x + B w < 0; rw [hc x hx]; exact (Finset.mem_filter.1 hw).2
      · obtain ⟨qr, qc, h1, h2, h3⟩ := E1088.comparable_col X1 (Y1.filter fun w => c + B w < 0)
          (fun w => c + B w) (fun w hw => (Finset.mem_filter.1 hw).2.ne)
        exact ⟨qr, qc, h1, h2, fun x hx w hw => by
          show _ ≤ |A x + B w| ∧ |A x + B w| ≤ _; rw [hc x hx]; exact h3 x hx w hw⟩
    · refine ⟨X1, hX1, Y1.filter fun w => c + B w = 0, (Finset.filter_subset _ _).trans hY1, by omega,
        by omega, Or.inl ?_⟩
      intro x hx w hw; rw [hc x hx]; exact (Finset.mem_filter.1 hw).2
    · refine ⟨X1, hX1, Y1.filter fun w => 0 < c + B w, (Finset.filter_subset _ _).trans hY1, by omega,
        by omega, Or.inr ⟨?_, ?_⟩⟩
      · exact Or.inl fun x hx w hw => by show 0 < A x + B w; rw [hc x hx]; exact (Finset.mem_filter.1 hw).2
      · obtain ⟨qr, qc, h1, h2, h3⟩ := E1088.comparable_col X1 (Y1.filter fun w => 0 < c + B w)
          (fun w => c + B w) (fun w hw => (Finset.mem_filter.1 hw).2.ne')
        exact ⟨qr, qc, h1, h2, fun x hx w hw => by
          show _ ≤ |A x + B w| ∧ |A x + B w| ≤ _; rw [hc x hx]; exact h3 x hx w hw⟩
  ·
    obtain ⟨X2, hX2, Y2, hY2, d1, d2, hcmp⟩ := E1088.sum_comparable X1 Y1 hY1ne (fun x => A x - θ)
      (fun w => θ + B w) (fun x hx => by linarith [hA x hx]) (fun w hw => by linarith [hB w hw])
    refine ⟨X2, hX2.trans hX1, Y2, hY2.trans hY1, by omega, by omega, Or.inr ⟨?_, ?_⟩⟩
    · exact Or.inl fun x hx w hw => by linarith [hA x (hX2 hx), hB w (hY2 hw)]
    · obtain ⟨qr, qc, h1, h2, h3⟩ := hcmp
      exact ⟨qr, qc, h1, h2, fun x hx w hw => by
        have := h3 x hx w hw; simp only at this; ring_nf at this ⊢; exact this⟩
  ·
    obtain ⟨X2, hX2, Y2, hY2, d1, d2, hcmp⟩ := E1088.sum_comparable X1 Y1 hY1ne (fun x => θ - A x)
      (fun w => -B w - θ) (fun x hx => by linarith [hA x hx]) (fun w hw => by linarith [hB w hw])
    refine ⟨X2, hX2.trans hX1, Y2, hY2.trans hY1, by omega, by omega, Or.inr ⟨?_, ?_⟩⟩
    · exact Or.inr fun x hx w hw => by linarith [hA x (hX2 hx), hB w (hY2 hw)]
    · obtain ⟨qr, qc, h1, h2, h3⟩ := hcmp
      refine ⟨qr, qc, h1, h2, fun x hx w hw => ?_⟩
      have := h3 x hx w hw
      have e : |A x + B w| = |θ - A x + (-B w - θ)| := by
        rw [← abs_neg]; ring_nf
      rw [e]; exact this

private noncomputable def E1088.gap {α : Type*} {β : Type*} {ι : Type*} (τ : ι → E1088.TF α β) (t t' : ι) (x : α) (w : β) : ℝ := (τ t).eval x w - (τ t').eval x w

private noncomputable def E1088.PairGood {α : Type*} {β : Type*} {ι : Type*} (τ : ι → E1088.TF α β) (t t' : ι) (X : Finset α) (Y : Finset β) : Prop :=
  E1088.StrictSign (E1088.gap τ t t') X Y ∧ E1088.Comparable (E1088.gap τ t t') 32 X Y

private theorem E1088.PairGood.mono {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] {τ : ι → E1088.TF α β} {t t' : ι} {X X' : Finset α} {Y Y' : Finset β}
    (h : E1088.PairGood τ t t' X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : E1088.PairGood τ t t' X' Y' :=
  ⟨h.1.mono hX hY, h.2.mono hX hY⟩

private theorem E1088.gap_eq {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] (τ : ι → E1088.TF α β) (t t' : ι) (x : α) (w : β) :
    E1088.gap τ t t' x w = ((τ t).rp x - (τ t').rp x) + ((τ t).cp w - (τ t').cp w) := by
  simp only [E1088.gap, E1088.TF.eval_eq]; ring

private theorem E1088.pair_step {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] (M : α → β → ℝ) (τ : ι → E1088.TF α β) (S : Finset ι) (X : Finset α)
    (Y : Finset β) (hX : X.Nonempty) (hY : Y.Nonempty) (hcov : E1088.Covers M τ S X Y) (t t' : ι) (ht : t ∈ S) (htt : t ≠ t') :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 16 * (Finset.card X') ∧ (Finset.card Y) ≤ 16 * (Finset.card Y') ∧ ∃ S' ⊆ S, E1088.Covers M τ S' X' Y' ∧
      (t' ∉ S' ∨ E1088.PairGood τ t t' X' Y') := by
  obtain ⟨X', hX', Y', hY', h1, h2, h⟩ := E1088.gap_lemma X Y hX hY
    (fun x => (τ t).rp x - (τ t').rp x) (fun w => (τ t).cp w - (τ t').cp w)
  refine ⟨X', hX', Y', hY', h1, h2, ?_⟩
  rcases h with h | ⟨hs, hc⟩
  · refine ⟨S.erase t', Finset.erase_subset _ _, fun x hx w hw => ?_, Or.inl (Finset.notMem_erase _ _)⟩
    obtain ⟨u, hu, hM⟩ := hcov x (hX' hx) w (hY' hw)
    by_cases hut : u = t'
    · subst hut
      have hg := h x hx w hw
      have : (τ t).eval x w = (τ u).eval x w := by
        have := E1088.gap_eq τ t u x w; simp only [E1088.gap] at this; linarith
      exact ⟨t, Finset.mem_erase.2 ⟨htt, ht⟩, by rw [hM, this]⟩
    · exact ⟨u, Finset.mem_erase.2 ⟨hut, hu⟩, hM⟩
  · refine ⟨S, subset_refl _, hcov.mono hX' hY', Or.inr ⟨?_, ?_⟩⟩
    · rcases hs with hs | hs
      · exact Or.inl fun x hx w hw => by rw [E1088.gap_eq]; exact hs x hx w hw
      · exact Or.inr fun x hx w hw => by rw [E1088.gap_eq]; exact hs x hx w hw
    · obtain ⟨qr, qc, a1, a2, a3⟩ := hc
      exact ⟨qr, qc, a1, a2, fun x hx w hw => by rw [E1088.gap_eq]; exact a3 x hx w hw⟩

private theorem E1088.process_pairs {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] (M : α → β → ℝ) (τ : ι → E1088.TF α β) (P : Finset (ι × ι)) :
    ∀ (S : Finset ι) (X : Finset α) (Y : Finset β), X.Nonempty → Y.Nonempty →
      E1088.Covers M τ S X Y →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 16 ^ (Finset.card P) * (Finset.card X') ∧ (Finset.card Y) ≤ 16 ^ (Finset.card P) * (Finset.card Y') ∧ ∃ S' ⊆ S,
        E1088.Covers M τ S' X' Y' ∧
        ∀ p ∈ P, p.1 ∈ S' → p.2 ∈ S' → p.1 ≠ p.2 → E1088.PairGood τ p.1 p.2 X' Y' := by
  induction P using Finset.induction_on with
  | empty =>
    intro S X Y _ _ hcov
    exact ⟨X, subset_refl _, Y, subset_refl _, by simp, by simp, S, subset_refl _, hcov,
      by simp⟩
  | insert a P haP ih =>
    intro S X Y hX hY hcov
    obtain ⟨X1, hX1, Y1, hY1, c1, c2, S1, hS1, hcov1, hgood1⟩ := ih S X Y hX hY hcov
    have hX1ne : X1.Nonempty := by
      rw [← Finset.card_pos]; have := Finset.card_pos.2 hX
      rcases Nat.eq_zero_or_pos (Finset.card X1) with h | h
      · rw [h] at c1; omega
      · exact h
    have hY1ne : Y1.Nonempty := by
      rw [← Finset.card_pos]; have := Finset.card_pos.2 hY
      rcases Nat.eq_zero_or_pos (Finset.card Y1) with h | h
      · rw [h] at c2; omega
      · exact h
    rw [Finset.card_insert_of_notMem haP, pow_succ]
    by_cases hcase : a.1 ∈ S1 ∧ a.1 ≠ a.2
    · obtain ⟨X2, hX2, Y2, hY2, d1, d2, S2, hS2, hcov2, h2⟩ :=
        E1088.pair_step M τ S1 X1 Y1 hX1ne hY1ne hcov1 a.1 a.2 hcase.1 hcase.2
      refine ⟨X2, hX2.trans hX1, Y2, hY2.trans hY1, ?_, ?_, S2, hS2.trans hS1, hcov2, ?_⟩
      · calc (Finset.card X) ≤ 16 ^ (Finset.card P) * (Finset.card X1) := c1
          _ ≤ 16 ^ (Finset.card P) * (16 * (Finset.card X2)) := Nat.mul_le_mul_left _ d1
          _ = 16 ^ (Finset.card P) * 16 * (Finset.card X2) := by ring
      · calc (Finset.card Y) ≤ 16 ^ (Finset.card P) * (Finset.card Y1) := c2
          _ ≤ 16 ^ (Finset.card P) * (16 * (Finset.card Y2)) := Nat.mul_le_mul_left _ d2
          _ = 16 ^ (Finset.card P) * 16 * (Finset.card Y2) := by ring
      · intro p hp hp1 hp2 hne
        rcases Finset.mem_insert.1 hp with rfl | hp
        · rcases h2 with h2 | h2
          · exact absurd hp2 h2
          · exact h2
        · exact (hgood1 p hp (hS2 hp1) (hS2 hp2) hne).mono hX2 hY2
    · refine ⟨X1, hX1, Y1, hY1, ?_, ?_, S1, hS1, hcov1, ?_⟩
      · calc (Finset.card X) ≤ 16 ^ (Finset.card P) * (Finset.card X1) := c1
          _ ≤ 16 ^ (Finset.card P) * 16 * (Finset.card X1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by norm_num))
      · calc (Finset.card Y) ≤ 16 ^ (Finset.card P) * (Finset.card Y1) := c2
          _ ≤ 16 ^ (Finset.card P) * 16 * (Finset.card Y1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by norm_num))
      · intro p hp hp1 hp2 hne
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact absurd ⟨hp1, hne⟩ hcase
        · exact hgood1 p hp hp1 hp2 hne

private theorem E1088.nonempty_of_card_le {γ : Type*} {X X' : Finset γ} {c : ℕ} (hX : X.Nonempty)
    (h : (Finset.card X) ≤ c * (Finset.card X')) : X'.Nonempty := by
  rw [← Finset.card_pos]
  have := Finset.card_pos.2 hX
  rcases Nat.eq_zero_or_pos (Finset.card X') with h0 | h0
  · rw [h0] at h; omega
  · exact h0

private theorem E1088.cross_le {a b c d k : ℝ} (hb : 0 < b) (hd : 0 < d) (h : k * (c / d) ≤ a / b) :
    k * c * b ≤ a * d := by
  have := mul_le_mul_of_nonneg_right h (mul_pos hb hd).le
  have e1 : k * (c / d) * (b * d) = k * c * b := by field_simp
  have e2 : a / b * (b * d) = a * d := by field_simp
  linarith

private theorem E1088.cross_lt {a b c d k : ℝ} (hb : 0 < b) (hd : 0 < d) (h : c / d < k * (a / b)) :
    c * b < k * a * d := by
  have := mul_lt_mul_of_pos_right h (mul_pos hb hd)
  have e1 : k * (a / b) * (b * d) = k * a * d := by field_simp
  have e2 : c / d * (b * d) = c * b := by field_simp
  linarith

private theorem E1088.compare_basic {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β) (hY : Y.Nonempty)
    (qr qr' : α → ℝ) (qc qc' : β → ℝ) (h1 : ∀ x ∈ X, 0 < qr x) (h2 : ∀ x ∈ X, 0 < qr' x)
    (h3 : ∀ w ∈ Y, 0 < qc w) (h4 : ∀ w ∈ Y, 0 < qc' w) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 4 * (Finset.card X') ∧ (Finset.card Y) ≤ 4 * (Finset.card Y') ∧
      ((∀ x ∈ X', ∀ w ∈ Y', qr' x * qc' w ≤ 16 * (qr x * qc w)) ∨
       (∀ x ∈ X', ∀ w ∈ Y', qr x * qc w ≤ 16 * (qr' x * qc' w))) := by
  obtain ⟨X', hX', Y', hY', c1, c2, h⟩ := E1088.lemmaB X Y hY (fun x => qr x / qr' x)
    (fun w => qc' w / qc w) (fun x hx => div_pos (h1 x hx) (h2 x hx))
    (fun w hw => (div_pos (h4 w hw) (h3 w hw)).le)
  refine ⟨X', hX', Y', hY', c1, c2, ?_⟩
  rcases h with h | h | ⟨s, hs, hD, hE⟩
  · refine Or.inl fun x hx w hw => ?_
    have a1 := h1 x (hX' hx); have a2 := h2 x (hX' hx)
    have a3 := h3 w (hY' hw); have a4 := h4 w (hY' hw)
    have := E1088.cross_le a2 a3 (h x hx w hw)
    nlinarith [mul_pos a1 a3, mul_pos a2 a4]
  · refine Or.inr fun x hx w hw => ?_
    have a1 := h1 x (hX' hx); have a2 := h2 x (hX' hx)
    have a3 := h3 w (hY' hw); have a4 := h4 w (hY' hw)
    have := E1088.cross_le a3 a2 (h x hx w hw)
    nlinarith [mul_pos a1 a3, mul_pos a2 a4]
  · refine Or.inl fun x hx w hw => ?_
    have a1 := h1 x (hX' hx); have a2 := h2 x (hX' hx)
    have a3 := h3 w (hY' hw); have a4 := h4 w (hY' hw)
    obtain ⟨d1, d2⟩ := hD x hx
    obtain ⟨e1, e2⟩ := hE w hw
    have : qc' w / qc w < 16 * (qr x / qr' x) := by linarith
    have := E1088.cross_lt a2 a3 this
    nlinarith [mul_pos a1 a3, mul_pos a2 a4]

private theorem E1088.tournament {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] {κ : Type*} [DecidableEq κ] (qr : κ → α → ℝ) (qc : κ → β → ℝ)
    (J : Finset κ) :
    ∀ (X : Finset α) (Y : Finset β), Y.Nonempty → J.Nonempty →
      (∀ j ∈ J, ∀ x ∈ X, 0 < qr j x) → (∀ j ∈ J, ∀ w ∈ Y, 0 < qc j w) →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 4 ^ (Finset.card J) * (Finset.card X') ∧ (Finset.card Y) ≤ 4 ^ (Finset.card J) * (Finset.card Y') ∧ ∃ j₀ ∈ J,
        ∀ j ∈ J, ∀ x ∈ X', ∀ w ∈ Y', qr j x * qc j w ≤ 16 ^ (Finset.card J) * (qr j₀ x * qc j₀ w) := by
  induction J using Finset.induction_on with
  | empty => intro X Y _ h; exact absurd h (by simp)
  | insert a J haJ ih =>
    intro X Y hY _ hqr hqc
    rw [Finset.card_insert_of_notMem haJ]
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · subst hJ
      refine ⟨X, subset_refl _, Y, subset_refl _, by simp; omega, by simp; omega, a,
        Finset.mem_insert_self _ _, fun j hj x hx w hw => ?_⟩
      simp only [Finset.insert_empty, Finset.mem_singleton] at hj
      subst hj
      have := mul_pos (hqr j (Finset.mem_insert_self _ _) x hx) (hqc j (Finset.mem_insert_self _ _) w hw)
      simp; linarith
    obtain ⟨X1, hX1, Y1, hY1, c1, c2, j₁, hj₁, hdom⟩ := ih X Y hY hJ
      (fun j hj => hqr j (Finset.mem_insert_of_mem hj)) (fun j hj => hqc j (Finset.mem_insert_of_mem hj))
    have hY1ne : Y1.Nonempty := E1088.nonempty_of_card_le hY c2
    obtain ⟨X2, hX2, Y2, hY2, d1, d2, hc⟩ := E1088.compare_basic X1 Y1 hY1ne (qr j₁) (qr a) (qc j₁)
      (qc a) (fun x hx => hqr j₁ (Finset.mem_insert_of_mem hj₁) x (hX1 hx))
      (fun x hx => hqr a (Finset.mem_insert_self _ _) x (hX1 hx))
      (fun w hw => hqc j₁ (Finset.mem_insert_of_mem hj₁) w (hY1 hw))
      (fun w hw => hqc a (Finset.mem_insert_self _ _) w (hY1 hw))
    have cX : (Finset.card X) ≤ 4 ^ ((Finset.card J) + 1) * (Finset.card X2) := by
      calc (Finset.card X) ≤ 4 ^ (Finset.card J) * (Finset.card X1) := c1
        _ ≤ 4 ^ (Finset.card J) * (4 * (Finset.card X2)) := Nat.mul_le_mul_left _ d1
        _ = 4 ^ ((Finset.card J) + 1) * (Finset.card X2) := by ring
    have cY : (Finset.card Y) ≤ 4 ^ ((Finset.card J) + 1) * (Finset.card Y2) := by
      calc (Finset.card Y) ≤ 4 ^ (Finset.card J) * (Finset.card Y1) := c2
        _ ≤ 4 ^ (Finset.card J) * (4 * (Finset.card Y2)) := Nat.mul_le_mul_left _ d2
        _ = 4 ^ ((Finset.card J) + 1) * (Finset.card Y2) := by ring
    have h16 : (16 : ℝ) ^ (Finset.card J) ≤ 16 ^ ((Finset.card J) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rcases hc with hc | hc
    ·
      refine ⟨X2, hX2.trans hX1, Y2, hY2.trans hY1, cX, cY, j₁, Finset.mem_insert_of_mem hj₁,
        fun j hj x hx w hw => ?_⟩
      have hpos := mul_pos (hqr j₁ (Finset.mem_insert_of_mem hj₁) x (hX1 (hX2 hx)))
        (hqc j₁ (Finset.mem_insert_of_mem hj₁) w (hY1 (hY2 hw)))
      rcases Finset.mem_insert.1 hj with rfl | hj
      · have := hc x hx w hw
        have : (16 : ℝ) ≤ 16 ^ ((Finset.card J) + 1) := by
          calc (16 : ℝ) = 16 ^ 1 := by norm_num
            _ ≤ 16 ^ ((Finset.card J) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      · have := hdom j hj x (hX2 hx) w (hY2 hw)
        nlinarith
    ·
      refine ⟨X2, hX2.trans hX1, Y2, hY2.trans hY1, cX, cY, a, Finset.mem_insert_self _ _,
        fun j hj x hx w hw => ?_⟩
      have hpos := mul_pos (hqr a (Finset.mem_insert_self _ _) x (hX1 (hX2 hx)))
        (hqc a (Finset.mem_insert_self _ _) w (hY1 (hY2 hw)))
      rcases Finset.mem_insert.1 hj with rfl | hj
      · have : (1 : ℝ) ≤ 16 ^ ((Finset.card J) + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      · have h1 := hdom j hj x (hX2 hx) w (hY2 hw)
        have h2 := hc x hx w hw
        have hp16 : (0 : ℝ) ≤ 16 ^ (Finset.card J) := by positivity
        calc qr j x * qc j w ≤ 16 ^ (Finset.card J) * (qr j₁ x * qc j₁ w) := h1
          _ ≤ 16 ^ (Finset.card J) * (16 * (qr a x * qc a w)) := mul_le_mul_of_nonneg_left h2 hp16
          _ = 16 ^ ((Finset.card J) + 1) * (qr a x * qc a w) := by ring

private noncomputable def E1088.CutData {α : Type*} {β : Type*} {ι : Type*} [DecidableEq ι] (τ : ι → E1088.TF α β) (S' : Finset ι) (K : ℝ) (X : Finset α) (Y : Finset β) : Prop :=
  ∃ Lo Hi : Finset ι, Lo ∪ Hi = S' ∧ Disjoint Lo Hi ∧ Lo.Nonempty ∧ Hi.Nonempty ∧
  ∃ (φ : α → ℝ) (θ : β → ℝ) (qr : α → ℝ) (qc : β → ℝ),
    (∀ x ∈ X, 0 < qr x) ∧ (∀ w ∈ Y, 0 < qc w) ∧
    ∀ x ∈ X, ∀ w ∈ Y,
      (∀ t ∈ Lo, -(K * (qr x * qc w)) ≤ (τ t).eval x w - (φ x + θ w) ∧
          (τ t).eval x w - (φ x + θ w) ≤ -(qr x * qc w) / 2) ∧
      (∀ t ∈ Hi, (qr x * qc w) / 2 ≤ (τ t).eval x w - (φ x + θ w) ∧
          (τ t).eval x w - (φ x + θ w) ≤ K * (qr x * qc w))

private theorem E1088.cut_of_good {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] (τ : ι → E1088.TF α β) (S : Finset ι) (X : Finset α) (Y : Finset β)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hS : 2 ≤ (Finset.card S))
    (hgood : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → E1088.PairGood τ t t' X Y) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, (Finset.card X) ≤ 4 ^ (Finset.card S) * (Finset.card X') ∧ (Finset.card Y) ≤ 4 ^ (Finset.card S) * (Finset.card Y') ∧
      E1088.CutData τ S (32 * (Finset.card S) * 16 ^ (Finset.card S)) X' Y' := by
  classical
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨w0, hw0⟩ := hY
  set q := (Finset.card S) with hq
  set val : ι → ℝ := fun t => (τ t).eval x0 w0 with hval
  have transfer : ∀ t ∈ S, ∀ t' ∈ S, val t < val t' →
      ∀ x ∈ X, ∀ w ∈ Y, (τ t).eval x w < (τ t').eval x w := by
    intro t ht t' ht' hlt x hx w hw
    have hne : t ≠ t' := by rintro rfl; exact lt_irrefl _ hlt
    rcases (hgood t ht t' ht' hne).1 with h | h
    · have := h x0 hx0 w0 hw0; simp only [E1088.gap] at this; simp only [hval] at hlt; linarith
    · have := h x hx w hw; simp only [E1088.gap] at this; linarith
  have inj : Set.InjOn val S := by
    intro t ht t' ht' heq
    by_contra hne
    rcases (hgood t ht t' ht' hne).1 with h | h
    · have := h x0 hx0 w0 hw0; simp only [E1088.gap] at this; simp only [hval] at heq; linarith
    · have := h x0 hx0 w0 hw0; simp only [E1088.gap] at this; simp only [hval] at heq; linarith
  set V := S.image val with hV
  have hVc : (Finset.card V) = q := Finset.card_image_of_injOn inj
  set emb := V.orderEmbOfFin hVc with hemb
  have hch : ∀ i : Fin q, ∃ t ∈ S, val t = emb i := by
    intro i
    have := Finset.orderEmbOfFin_mem V hVc i
    obtain ⟨t, ht, h⟩ := Finset.mem_image.1 this
    exact ⟨t, ht, h⟩
  choose f hfS hfv using hch
  have hq0 : 0 < q := by omega
  let e : ℕ → ι := fun i => if h : i < q then f ⟨i, h⟩ else f ⟨0, hq0⟩
  have heS : ∀ i, e i ∈ S := by
    intro i; simp only [e]; split_ifs <;> exact hfS _
  have hev : ∀ i (h : i < q), val (e i) = emb ⟨i, h⟩ := by
    intro i h; simp only [e, dif_pos h]; exact hfv _
  have hmono : ∀ i j, i < j → j < q → val (e i) < val (e j) := by
    intro i j hij hj
    rw [hev i (by omega), hev j hj]
    exact emb.strictMono (Fin.mk_lt_mk.2 hij)
  have hsurj : ∀ t ∈ S, ∃ i < q, e i = t := by
    intro t ht
    have hmem : val t ∈ Set.range emb := by
      rw [hemb, Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht)
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, i.2, inj (heS _) ht ?_⟩
    rw [hev i i.2]; exact hi
  have hle : ∀ i j, i ≤ j → j < q → ∀ x ∈ X, ∀ w ∈ Y,
      (τ (e i)).eval x w ≤ (τ (e j)).eval x w := by
    intro i j hij hj x hx w hw
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (transfer _ (heS i) _ (heS j) (hmono i j hlt hj) x hx w hw).le
  have hgap : ∀ i : ℕ, ∃ qr : α → ℝ, ∃ qc : β → ℝ, i < q - 1 →
      (∀ x ∈ X, 0 < qr x) ∧ (∀ w ∈ Y, 0 < qc w) ∧ ∀ x ∈ X, ∀ w ∈ Y,
        qr x * qc w ≤ E1088.gap τ (e (i + 1)) (e i) x w ∧
          E1088.gap τ (e (i + 1)) (e i) x w ≤ 32 * (qr x * qc w) := by
    intro i
    by_cases hi : i < q - 1
    · have hne : e (i + 1) ≠ e i := by
        intro h; have := hmono i (i + 1) (by omega) (by omega); rw [h] at this
        exact lt_irrefl _ this
      obtain ⟨qr, qc, h1, h2, h3⟩ := (hgood _ (heS _) _ (heS _) hne).2
      refine ⟨qr, qc, fun _ => ⟨h1, h2, fun x hx w hw => ?_⟩⟩
      have hpos : 0 < E1088.gap τ (e (i + 1)) (e i) x w := by
        have := transfer _ (heS i) _ (heS (i + 1)) (hmono i (i + 1) (by omega) (by omega))
          x hx w hw
        simp only [E1088.gap]; linarith
      have := h3 x hx w hw
      rwa [abs_of_pos hpos] at this
    · exact ⟨fun _ => 1, fun _ => 1, fun h => absurd h hi⟩
  choose qr qc hQ using hgap
  have hJ : (Finset.range (q - 1)).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  obtain ⟨X', hX', Y', hY', c1, c2, i0, hi0, hdom⟩ := E1088.tournament qr qc (Finset.range (q - 1)) X Y
    ⟨w0, hw0⟩ hJ (fun j hj x hx => (hQ j (Finset.mem_range.1 hj)).1 x hx)
    (fun j hj w hw => (hQ j (Finset.mem_range.1 hj)).2.1 w hw)
  rw [Finset.card_range] at c1 c2 hdom
  have hi0q : i0 < q - 1 := Finset.mem_range.1 hi0
  have h4 : 4 ^ (q - 1) ≤ 4 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨X', hX', Y', hY', c1.trans (Nat.mul_le_mul_right _ h4),
    c2.trans (Nat.mul_le_mul_right _ h4), ?_⟩
  refine ⟨(Finset.range (i0 + 1)).image e, (Finset.Ico (i0 + 1) q).image e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.image_union, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    ext t
    simp only [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨i, _, rfl⟩; exact heS i
    · intro ht; obtain ⟨i, hi, rfl⟩ := hsurj t ht; exact ⟨i, ⟨by omega, hi⟩, rfl⟩
  · rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 ht'
    rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj
    have := hmono i j (by omega) hj.2
    rw [hji] at this; exact lt_irrefl _ this
  · exact ⟨e 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
  · exact ⟨e (i0 + 1), Finset.mem_image.2 ⟨i0 + 1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, rfl⟩⟩
  refine ⟨fun x => ((τ (e i0)).rp x + (τ (e (i0 + 1))).rp x) / 2,
    fun w => ((τ (e i0)).cp w + (τ (e (i0 + 1))).cp w) / 2, qr i0, qc i0,
    fun x hx => (hQ i0 hi0q).1 x (hX' hx), fun w hw => (hQ i0 hi0q).2.1 w (hY' hw), ?_⟩
  intro x hx w hw
  have hxX := hX' hx
  have hwY := hY' hw
  have hz : ((τ (e i0)).rp x + (τ (e (i0 + 1))).rp x) / 2 +
      ((τ (e i0)).cp w + (τ (e (i0 + 1))).cp w) / 2 =
      ((τ (e i0)).eval x w + (τ (e (i0 + 1))).eval x w) / 2 := by
    rw [E1088.TF.eval_eq, E1088.TF.eval_eq]; ring
  rw [hz]
  set σ := qr i0 x * qc i0 w with hσ
  have hσpos : 0 < σ := mul_pos ((hQ i0 hi0q).1 x hxX) ((hQ i0 hi0q).2.1 w hwY)
  have hg0 := ((hQ i0 hi0q).2.2 x hxX w hwY).1
  simp only [E1088.gap] at hg0
  have htel : (τ (e (q - 1))).eval x w - (τ (e 0)).eval x w =
      ∑ i ∈ Finset.range (q - 1), E1088.gap τ (e (i + 1)) (e i) x w := by
    simp only [E1088.gap]
    rw [Finset.sum_range_sub (fun i => (τ (e i)).eval x w)]
  have hspread : (τ (e (q - 1))).eval x w - (τ (e 0)).eval x w ≤ 32 * (Finset.card S) * 16 ^ (Finset.card S) * σ := by
    rw [htel]
    calc ∑ i ∈ Finset.range (q - 1), E1088.gap τ (e (i + 1)) (e i) x w
        ≤ ∑ _i ∈ Finset.range (q - 1), 32 * (16 ^ (q - 1) * σ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 := ((hQ i (Finset.mem_range.1 hi)).2.2 x hxX w hwY).2
          have h2 := hdom i hi x hx w hw
          nlinarith
      _ = (q - 1 : ℕ) * (32 * (16 ^ (q - 1) * σ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 32 * (Finset.card S) * 16 ^ (Finset.card S) * σ := by
          have a1 : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
          have a2 : (16 : ℝ) ^ (q - 1) ≤ 16 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
          have a3 : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [← hq]
          have : ((q - 1 : ℕ) : ℝ) * 16 ^ (q - 1) ≤ q * 16 ^ q :=
            mul_le_mul a1 a2 (by positivity) (by positivity)
          nlinarith
  have hbot : ∀ j, j < q → (τ (e 0)).eval x w ≤ (τ (e j)).eval x w :=
    fun j hj => hle 0 j (Nat.zero_le _) hj x hxX w hwY
  have htop : ∀ j, j < q → (τ (e j)).eval x w ≤ (τ (e (q - 1))).eval x w :=
    fun j hj => hle j (q - 1) (by omega) (by omega) x hxX w hwY
  have hA := hbot i0 (by omega)
  have hB := htop (i0 + 1) (by omega)
  have hA' := htop i0 (by omega)
  have hB' := hbot (i0 + 1) (by omega)
  constructor
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_range] at hj
    have h1 := hle j i0 (by omega) (by omega) x hxX w hwY
    have h2 := hbot j (by omega)
    constructor <;> linarith
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_Ico] at hj
    have h1 := hle (i0 + 1) j hj.1 hj.2 x hxX w hwY
    have h2 := htop j hj.2
    constructor <;> linarith

private theorem E1088.integral_mul_exp_half :
    ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(1 / 2) * r ^ 2) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num)
  have e : (fun r : ℝ => (r : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (r : ℂ) ^ 2)) =
      fun r : ℝ => ((r * Real.exp (-(1 / 2) * r ^ 2) : ℝ) : ℂ) := by
    funext r
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [e, integral_complex_ofReal] at h
  have h2 : (2 * (1 / 2 : ℂ))⁻¹ = ((1 : ℝ) : ℂ) := by norm_num
  rw [h2] at h
  exact_mod_cast h

private theorem E1088.volume_arc (φ : ℝ) (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) :
    MeasureTheory.MeasureSpace.volume ({θ : ℝ | 0 ≤ Real.cos θ ∧ 0 ≤ Real.cos (θ - φ)} ∩ Set.Ioo (-Real.pi) Real.pi) =
      ENNReal.ofReal (Real.pi - φ) := by
  have hpi := Real.pi_pos
  set A := {θ : ℝ | 0 ≤ Real.cos θ ∧ 0 ≤ Real.cos (θ - φ)} ∩ Set.Ioo (-Real.pi) Real.pi with hA
  have h1 : Set.Icc (φ - Real.pi / 2) (Real.pi / 2) ⊆ A := by
    rintro θ ⟨ha, hb⟩
    refine ⟨⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, hb⟩,
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩⟩, by linarith, by linarith⟩
  have h2 : A ⊆ Set.Icc (φ - Real.pi / 2) (Real.pi / 2) ∪ {-(Real.pi / 2)} := by
    rintro θ ⟨⟨hc1, hc2⟩, hlo, hhi⟩
    have hθ1 : θ ≤ Real.pi / 2 := by
      by_contra h
      push Not at h
      exact absurd hc1 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith)))
    have hθ2 : -(Real.pi / 2) ≤ θ := by
      by_contra h
      push Not at h
      have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -θ) (by linarith) (by linarith)
      rw [Real.cos_neg] at this
      exact absurd hc1 (not_le.2 this)
    by_cases h3 : φ - Real.pi / 2 ≤ θ
    · exact Or.inl ⟨h3, hθ1⟩
    · push Not at h3
      by_cases h4 : θ - φ = -(3 * Real.pi / 2)
      · right
        rw [Set.mem_singleton_iff]
        linarith
      · exfalso
        have h5 : -(3 * Real.pi / 2) < θ - φ := lt_of_le_of_ne (by linarith) (Ne.symm h4)
        have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := θ - φ + 2 * Real.pi) (by linarith)
          (by linarith)
        rw [Real.cos_add_two_pi] at this
        exact absurd hc2 (not_le.2 this)
  apply le_antisymm
  · calc MeasureTheory.MeasureSpace.volume A ≤ MeasureTheory.MeasureSpace.volume (Set.Icc (φ - Real.pi / 2) (Real.pi / 2) ∪ {-(Real.pi / 2)}) := MeasureTheory.measure_mono h2
      _ ≤ MeasureTheory.MeasureSpace.volume (Set.Icc (φ - Real.pi / 2) (Real.pi / 2)) + MeasureTheory.MeasureSpace.volume ({-(Real.pi / 2)} : Set ℝ) := MeasureTheory.measure_union_le _ _
      _ = ENNReal.ofReal (Real.pi - φ) := by
          rw [Real.volume_singleton, add_zero, Real.volume_Icc]; congr 1; ring
  · calc ENNReal.ofReal (Real.pi - φ) = MeasureTheory.MeasureSpace.volume (Set.Icc (φ - Real.pi / 2) (Real.pi / 2)) := by
          rw [Real.volume_Icc]; congr 1; ring
      _ ≤ MeasureTheory.MeasureSpace.volume A := MeasureTheory.measure_mono h1

private noncomputable abbrev E1088.gauss2 : MeasureTheory.Measure (ℝ × ℝ) := (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)

private theorem E1088.gauss_pdf_prod (r θ : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 (r * Real.cos θ) * ProbabilityTheory.gaussianPDFReal 0 1 (r * Real.sin θ) =
      Real.exp (-(1 / 2) * r ^ 2) / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have h2 : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have h3 : Real.exp (-(r * Real.cos θ) ^ 2 / 2) * Real.exp (-(r * Real.sin θ) ^ 2 / 2) =
      Real.exp (-(1 / 2) * r ^ 2) := by
    rw [← Real.exp_add]; congr 1
    have := Real.cos_sq_add_sin_sq θ
    nlinarith [this]
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-(r * Real.cos θ) ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(r * Real.sin θ) ^ 2 / 2))
      = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) * (Real.exp (-(r * Real.cos θ) ^ 2 / 2) *
          Real.exp (-(r * Real.sin θ) ^ 2 / 2)) := by ring
    _ = _ := by rw [h2, h3]; field_simp

private theorem E1088.gauss2_sector (a : ℝ) (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    E1088.gauss2 {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ a * p.1 + √(1 - a ^ 2) * p.2} =
      ENNReal.ofReal (1 / 2 - Real.arccos a / (2 * Real.pi)) := by
  have hpi := Real.pi_pos
  set φ := Real.arccos a with hφ
  have hc : Real.cos φ = a := Real.cos_arccos ha1 ha2
  have hs : Real.sin φ = √(1 - a ^ 2) := Real.sin_arccos a
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg a
  have hφπ : φ ≤ Real.pi := Real.arccos_le_pi a
  rw [← hs, ← hc]
  set S := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ Real.cos φ * p.1 + Real.sin φ * p.2} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_le (f := fun _ : ℝ × ℝ => (0 : ℝ)) measurable_const measurable_fst).inter
      (measurableSet_le (f := fun _ : ℝ × ℝ => (0 : ℝ))
        (g := fun p : ℝ × ℝ => Real.cos φ * p.1 + Real.sin φ * p.2) measurable_const
        (by fun_prop))
  set f : ℝ × ℝ → ENNReal := fun z => ProbabilityTheory.gaussianPDF 0 1 z.1 * ProbabilityTheory.gaussianPDF 0 1 z.2 with hf
  have hν : E1088.gauss2 = MeasureTheory.MeasureSpace.volume.withDensity f := by
    simp only [E1088.gauss2]
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      MeasureTheory.prod_withDensity (ProbabilityTheory.measurable_gaussianPDF 0 1) (ProbabilityTheory.measurable_gaussianPDF 0 1),
      ← MeasureTheory.Measure.volume_eq_prod]
  rw [hν, MeasureTheory.withDensity_apply _ hSm, ← MeasureTheory.lintegral_indicator hSm, ← lintegral_comp_polarCoord_symm]
  set A := {θ : ℝ | 0 ≤ Real.cos θ ∧ 0 ≤ Real.cos (θ - φ)} with hA
  set F : ℝ → ENNReal := fun r => ENNReal.ofReal (r * Real.exp (-(1 / 2) * r ^ 2) / (2 * Real.pi))
    with hF
  have hpt : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • S.indicator f (polarCoord.symm p) =
      F p.1 * A.indicator 1 p.2 := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr0 : 0 < r := hr
    simp only [polarCoord_symm_apply]
    have hiff : (r * Real.cos θ, r * Real.sin θ) ∈ S ↔ θ ∈ A := by
      simp only [hS, hA, Set.mem_ofPred_eq, Real.cos_sub]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨nonneg_of_mul_nonneg_right (by linarith [h1]) hr0, ?_⟩
        have : 0 ≤ r * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by nlinarith
        exact nonneg_of_mul_nonneg_right (by linarith) hr0
      · rintro ⟨h1, h2⟩
        exact ⟨mul_nonneg hr0.le h1, by nlinarith⟩
    by_cases hθA : θ ∈ A
    · rw [Set.indicator_of_mem (hiff.2 hθA), Set.indicator_of_mem hθA]
      simp only [hf, ProbabilityTheory.gaussianPDF, Pi.one_apply, mul_one, smul_eq_mul, hF]
      rw [← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul hr0.le, E1088.gauss_pdf_prod]
      congr 1; ring
    · rw [Set.indicator_of_notMem (fun h => hθA (hiff.1 h)), Set.indicator_of_notMem hθA]
      simp
  rw [MeasureTheory.setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt, polarCoord_target,
    MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
  have hAm : MeasurableSet A :=
    (measurableSet_le (f := fun _ : ℝ => (0 : ℝ)) measurable_const
      Real.continuous_cos.measurable).inter
      (measurableSet_le (f := fun _ : ℝ => (0 : ℝ)) (g := fun θ => Real.cos (θ - φ))
        measurable_const (by fun_prop))
  rw [MeasureTheory.lintegral_prod_mul (by fun_prop) ((measurable_one.indicator hAm).aemeasurable)]
  have hrad : ∫⁻ r in Set.Ioi (0 : ℝ), F r = ENNReal.ofReal (1 / (2 * Real.pi)) := by
    simp only [hF]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · rw [MeasureTheory.integral_div, E1088.integral_mul_exp_half]
    · exact ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn).div_const _
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
      have : (0 : ℝ) < r := hr
      positivity
  have hang : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, A.indicator 1 θ = ENNReal.ofReal (Real.pi - φ) := by
    rw [MeasureTheory.lintegral_indicator_one hAm, MeasureTheory.Measure.restrict_apply hAm]
    exact E1088.volume_arc φ hφ0 hφπ
  rw [hrad, hang, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

private theorem E1088.pi_map_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)] (i j : ι) (hij : i ≠ j) :
    (MeasureTheory.Measure.pi μ).map (fun x => (x i, x j)) = (μ i).prod (μ j) := by
  refine (MeasureTheory.Measure.prod_eq fun s t hs ht => ?_).symm
  rw [MeasureTheory.Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hset : (fun x : ι → ℝ => (x i, x j)) ⁻¹' (s ×ˢ t) =
      Set.pi Set.univ (fun k => if k = i then s else if k = j then t else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hki : k = i
      · subst hki; simpa using h1
      · by_cases hkj : k = j
        · subst hkj; simpa [hki] using h2
        · simp [hki, hkj]
    · intro h
      exact ⟨by simpa using h i, by simpa [Ne.symm hij] using h j⟩
  rw [hset, MeasureTheory.Measure.pi_pi,
    Fintype.prod_eq_mul i j hij (fun k hk => by simp [hk.1, hk.2])]
  simp [Ne.symm hij]

private theorem E1088.inner_sum_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (x : ι → ℝ) (j : ι) : Inner.inner ℝ (∑ i, x i • b i) (b j) = x j := by
  simp [sum_inner, real_inner_smul_left, orthonormal_iff_ite.1 b.orthonormal]

private theorem E1088.stdGaussian_map_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : Inner.inner ℝ u w = 0) :
    (ProbabilityTheory.stdGaussian E).map (fun g => (Inner.inner ℝ g u, Inner.inner ℝ g w)) = E1088.gauss2 := by
  classical
  have huw' : u ≠ w := by
    rintro rfl; rw [real_inner_self_eq_norm_sq, hu] at huw; norm_num at huw
  have hon : Orthonormal ℝ (Subtype.val : ({u, w} : Set E) → E) := by
    rw [orthonormal_subtype_iff_ite]
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [real_inner_self_eq_norm_sq, hu]
    · simp [huw, huw']
    · rw [real_inner_comm]; simp [huw, Ne.symm huw']
    · simp [real_inner_self_eq_norm_sq, hw]
  obtain ⟨U, b, hsub, hb⟩ := hon.exists_orthonormalBasis_extension
  have hu' : u ∈ U := hsub (by simp)
  have hw' : w ∈ U := hsub (by simp)
  have hbu : b ⟨u, hu'⟩ = u := by rw [hb]
  have hbw : b ⟨w, hw'⟩ = w := by rw [hb]
  rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b, MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)]
  have : (fun g => (Inner.inner ℝ g u, Inner.inner ℝ g w)) ∘ (fun x : U → ℝ => ∑ i, x i • b i) =
      fun x => (x ⟨u, hu'⟩, x ⟨w, hw'⟩) := by
    funext x
    simp only [Function.comp]
    conv_lhs => rw [← hbu, ← hbw]
    rw [E1088.inner_sum_basis, E1088.inner_sum_basis]
  rw [this, E1088.pi_map_pair _ _ _ (fun h => huw' (congrArg Subtype.val h))]

private theorem E1088.stdGaussian_map_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u : E) (hu : ‖u‖ = 1) :
    (ProbabilityTheory.stdGaussian E).map (fun g => Inner.inner ℝ g u) = ProbabilityTheory.gaussianReal 0 1 := by
  classical
  have hon : Orthonormal ℝ (Subtype.val : ({u} : Set E) → E) := by
    rw [orthonormal_subtype_iff_ite]
    intro x hx y hy
    simp only [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy
    simp [real_inner_self_eq_norm_sq, hu]
  obtain ⟨U, b, hsub, hb⟩ := hon.exists_orthonormalBasis_extension
  have hu' : u ∈ U := hsub (by simp)
  have hbu : b ⟨u, hu'⟩ = u := by rw [hb]
  rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b, MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)]
  have : (fun g => Inner.inner ℝ g u) ∘ (fun x : U → ℝ => ∑ i, x i • b i) = fun x => x ⟨u, hu'⟩ := by
    funext x
    simp only [Function.comp]
    conv_lhs => rw [← hbu]
    rw [E1088.inner_sum_basis]
  rw [this]
  exact (MeasureTheory.measurePreserving_eval (fun _ : U => ProbabilityTheory.gaussianReal 0 1) ⟨u, hu'⟩).map_eq

private theorem E1088.sheppard_general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (ProbabilityTheory.stdGaussian E).real {g | 0 ≤ Inner.inner ℝ g u ∧ 0 ≤ Inner.inner ℝ g v} =
      1 / 2 - Real.arccos (Inner.inner ℝ u v) / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  set a := Inner.inner ℝ u v with ha
  have hab : |a| ≤ 1 := by
    have := abs_real_inner_le_norm u v; rw [hu, hv, one_mul] at this; exact this
  have ha1 : -1 ≤ a := (abs_le.1 hab).1
  have ha2 : a ≤ 1 := (abs_le.1 hab).2
  set c := √(1 - a ^ 2) with hc
  set S := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ a * p.1 + c * p.2} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_le (f := fun _ : ℝ × ℝ => (0 : ℝ)) measurable_const measurable_fst).inter
      (measurableSet_le (f := fun _ : ℝ × ℝ => (0 : ℝ))
        (g := fun p : ℝ × ℝ => a * p.1 + c * p.2) measurable_const (by fun_prop))
  have hnorm : ‖v - a • u‖ ^ 2 = 1 - a ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, real_inner_comm, hu, hv]
    rw [Real.norm_eq_abs, mul_one, sq_abs, ← ha]; ring
  have key : ProbabilityTheory.stdGaussian E {g | 0 ≤ Inner.inner ℝ g u ∧ 0 ≤ Inner.inner ℝ g v} = E1088.gauss2 S := by
    by_cases hlt : a ^ 2 < 1
    · have hcpos : 0 < c := Real.sqrt_pos.2 (by linarith)
      set w := c⁻¹ • (v - a • u) with hw
      have hvau : ‖v - a • u‖ = c := by
        rw [hc, ← hnorm, Real.sqrt_sq (norm_nonneg _)]
      have hw1 : ‖w‖ = 1 := by
        rw [hw, norm_smul, hvau, norm_inv, Real.norm_eq_abs, abs_of_pos hcpos,
          inv_mul_cancel₀ hcpos.ne']
      have huw : Inner.inner ℝ u w = 0 := by
        rw [hw, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu, ← ha]; ring
      have hv' : v = a • u + c • w := by
        rw [hw, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]; abel
      have hset : {g : E | 0 ≤ Inner.inner ℝ g u ∧ 0 ≤ Inner.inner ℝ g v} =
          (fun g => (Inner.inner ℝ g u, Inner.inner ℝ g w)) ⁻¹' S := by
        ext g
        simp only [Set.mem_setOf_eq, Set.mem_preimage, hS]
        rw [hv', inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [hset, ← MeasureTheory.Measure.map_apply (by fun_prop) hSm, E1088.stdGaussian_map_pair u w hu hw1 huw]
    · have ha2' : a ^ 2 = 1 := by nlinarith [sq_abs a, abs_nonneg a]
      have hc0 : c = 0 := by rw [hc, ha2']; simp
      have hvau : v = a • u := by
        have : ‖v - a • u‖ ^ 2 = 0 := by rw [hnorm, ha2']; ring
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
        exact sub_eq_zero.1 (norm_eq_zero.1 this)
      set S1 := {x : ℝ | 0 ≤ x ∧ 0 ≤ a * x} with hS1
      have hS1m : MeasurableSet S1 :=
        (measurableSet_le (f := fun _ : ℝ => (0 : ℝ)) measurable_const measurable_id).inter
          (measurableSet_le (f := fun _ : ℝ => (0 : ℝ)) (g := fun x : ℝ => a * x)
            measurable_const (by fun_prop))
      have hSS : S = S1 ×ˢ Set.univ := by
        ext p; simp [hS, hS1, hc0]
      have hset : {g : E | 0 ≤ Inner.inner ℝ g u ∧ 0 ≤ Inner.inner ℝ g v} = (fun g => Inner.inner ℝ g u) ⁻¹' S1 := by
        ext g; simp only [Set.mem_setOf_eq, Set.mem_preimage, hS1]; rw [hvau, real_inner_smul_right]
      rw [hset, ← MeasureTheory.Measure.map_apply (by fun_prop) hS1m, E1088.stdGaussian_map_one u hu, hSS,
        MeasureTheory.Measure.prod_prod, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
  rw [MeasureTheory.measureReal_def, key, hS, hc, E1088.gauss2_sector a ha1 ha2, ENNReal.toReal_ofReal]
  have := Real.arccos_le_pi a
  rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith

private theorem E1088.kw_scalar (r : ℕ) (hr : 1 ≤ r) (q : ℝ) (hq0 : 0 ≤ q)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → (1 - t) ^ r + t * (1 - t) ^ (r - 1) * q ≤ 1) :
    q ≤ r := by
  by_contra hcon
  push Not at hcon
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hqpos : 0 < q := lt_of_lt_of_le (by linarith) hcon.le
  set t : ℝ := (q - r) / (2 * r * q) with ht
  have htpos : 0 < t := div_pos (by linarith) (by positivity)
  have ht2 : t ≤ 1 / 2 := by
    rw [ht, div_le_iff₀ (by positivity)]
    nlinarith
  have hrt : (r : ℝ) * t ≤ 1 / 2 := by
    rw [ht, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hb1 : 1 + (r : ℝ) * (-t) ≤ (1 + -t) ^ r := one_add_mul_le_pow (by linarith) r
  have hb2 : 1 + ((r - 1 : ℕ) : ℝ) * (-t) ≤ (1 + -t) ^ (r - 1) := one_add_mul_le_pow (by linarith) _
  have hcast : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  rw [hcast] at hb2
  have hpos2 : 0 ≤ 1 + ((r : ℝ) - 1) * (-t) := by nlinarith
  have key := h t htpos ht2
  have e1 : (1 - t) ^ r ≥ 1 - r * t := by
    have : (1 + -t) = 1 - t := by ring
    rw [this] at hb1; linarith
  have e2 : (1 - t) ^ (r - 1) ≥ 1 - (r - 1) * t := by
    have : (1 + -t) = 1 - t := by ring
    rw [this] at hb2; linarith
  have e3 : t * (1 - t) ^ (r - 1) * q ≥ t * (1 - (r - 1) * t) * q := by
    have : 0 ≤ t * q := by positivity
    have := mul_le_mul_of_nonneg_left e2 this
    linarith [show t * (1 - t) ^ (r - 1) * q = t * q * (1 - t) ^ (r - 1) by ring,
      show t * (1 - (r - 1) * t) * q = t * q * (1 - (r - 1) * t) by ring]
  have e4 : t * (q - r) - (r - 1) * q * t ^ 2 > 0 := by
    have h1 : (r - 1) * q * t ≤ (q - r) / 2 := by
      have : (r : ℝ) * q * t = (q - r) / 2 := by
        rw [ht]; field_simp
      nlinarith
    have : t * (q - r) - (r - 1) * q * t ^ 2 = t * ((q - r) - (r - 1) * q * t) := by ring
    rw [this]
    apply mul_pos htpos
    linarith
  nlinarith

private noncomputable def E1088.designMat {ι : Type*} [Fintype ι] {r : ℕ} (a : ι → Fin r → ℝ) (lam : ι → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ i, lam i • Matrix.vecMulVec (a i) (a i)

private theorem E1088.designMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (a : ι → Fin r → ℝ) (lam : ι → ℝ) (x : Fin r → ℝ) :
    Matrix.mulVec (E1088.designMat a lam) (x) = ∑ i, (lam i * (a i ⬝ᵥ x)) • a i := by
  unfold E1088.designMat
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext k
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

private theorem E1088.designMat_quad {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (a : ι → Fin r → ℝ) (lam : ι → ℝ) (x y : Fin r → ℝ) :
    y ⬝ᵥ (Matrix.mulVec (E1088.designMat a lam) (x)) = ∑ i, lam i * (a i ⬝ᵥ x) * (a i ⬝ᵥ y) := by
  rw [E1088.designMat_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm y (a i)]

private theorem E1088.designMat_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (a : ι → Fin r → ℝ) (lam : ι → ℝ) :
    (E1088.designMat a lam).IsHermitian := by
  unfold E1088.designMat Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  ext k l
  simp [Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

private theorem E1088.designMat_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (a : ι → Fin r → ℝ) (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    (E1088.designMat a lam).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (E1088.designMat_isHermitian a lam) fun x => ?_
  rw [TrivialStar.star_trivial, E1088.designMat_quad]
  exact Finset.sum_nonneg fun i _ => by
    have := hlam i
    have : 0 ≤ (a i ⬝ᵥ x) * (a i ⬝ᵥ x) := mul_self_nonneg _
    nlinarith

private theorem E1088.designMat_comb {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (a : ι → Fin r → ℝ) (lam : ι → ℝ) (t : ℝ) (i0 : ι) :
    E1088.designMat a ((1 - t) • lam + t • Pi.single i0 1) =
      (1 - t) • E1088.designMat a lam + t • Matrix.vecMulVec (a i0) (a i0) := by
  unfold E1088.designMat
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, SemigroupAction.mul_smul,
    ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_eq_single i0]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem E1088.kw_design {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [Nonempty ι] (a : ι → Fin r → ℝ) (hr : 1 ≤ r)
    (hspan : ∀ x : Fin r → ℝ, (∀ i, a i ⬝ᵥ x = 0) → x = 0) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ (E1088.designMat a lam).PosDef ∧
      ∀ i, a i ⬝ᵥ (Matrix.mulVec ((E1088.designMat a lam)⁻¹) (a i)) ≤ r := by
  classical
  set f : (ι → ℝ) → ℝ := fun lam => (E1088.designMat a lam).det with hf
  have hfc : Continuous f := by
    refine Continuous.matrix_det ?_
    unfold E1088.designMat
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set u : ι → ℝ := fun _ => 1 / n with hu
  have hu_mem : u ∈ stdSimplex ℝ ι := by
    refine ⟨fun i => by positivity, ?_⟩
    simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn]; field_simp
  obtain ⟨lam, hlam, hmax⟩ := (isCompact_stdSimplex ℝ ι).exists_isMaxOn ⟨u, hu_mem⟩ hfc.continuousOn
  have hlam0 : ∀ i, 0 ≤ lam i := hlam.1
  have hlam1 : ∑ i, lam i = 1 := hlam.2
  have hupd : (E1088.designMat a u).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (E1088.designMat_isHermitian a u) fun x hx => ?_
    rw [TrivialStar.star_trivial, E1088.designMat_quad]
    have hex : ∃ i, a i ⬝ᵥ x ≠ 0 := by
      by_contra hno; push Not at hno; exact hx (hspan x hno)
    obtain ⟨i0, hi0⟩ := hex
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ u i * (a i ⬝ᵥ x) * (a i ⬝ᵥ x) := fun i _ => by
      have h1 : 0 ≤ u i := by simp only [hu]; exact div_nonneg zero_le_one hnpos.le
      rw [mul_assoc]; exact mul_nonneg h1 (mul_self_nonneg _)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm (Finset.mem_univ i0))
    have : 0 < (a i0 ⬝ᵥ x) * (a i0 ⬝ᵥ x) := mul_self_pos.2 hi0
    rw [mul_assoc]; exact mul_pos (by simp only [hu]; exact div_pos one_pos hnpos) this
  have hdetu : 0 < f u := hupd.det_pos
  have hdet : 0 < f lam := lt_of_lt_of_le hdetu (hmax hu_mem)
  set M := E1088.designMat a lam with hM
  have hMpd : M.PosDef := (E1088.designMat_posSemidef a lam hlam0).posDef_iff_det_ne_zero.2 hdet.ne'
  refine ⟨lam, hlam0, hlam1, hMpd, fun i0 => ?_⟩
  set q := a i0 ⬝ᵥ (Matrix.mulVec (M⁻¹) (a i0)) with hq
  have hq0 : 0 ≤ q := by
    have := hMpd.inv.posSemidef
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 this).2 (a i0)
    rwa [TrivialStar.star_trivial] at h2
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.2 hdet.ne'
  refine E1088.kw_scalar r hr q hq0 fun t ht0 ht2 => ?_
  have ht1 : t < 1 := by linarith
  have hmem : (1 - t) • lam + t • Pi.single i0 1 ∈ stdSimplex ℝ ι := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hlam0 i
      have : 0 ≤ (Pi.single i0 (1 : ℝ) : ι → ℝ) i := by
        by_cases h : i = i0 <;> simp [Pi.single_apply, h]
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hlam1]
      simp
  have hle : f ((1 - t) • lam + t • Pi.single i0 1) ≤ f lam := hmax hmem
  simp only [hf] at hle
  rw [E1088.designMat_comb] at hle
  set c : ℝ := t / (1 - t) with hc
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have hsplit : (1 - t) • M + t • Matrix.vecMulVec (a i0) (a i0) =
      (1 - t) • (M + Matrix.replicateCol Unit (c • a i0) * Matrix.replicateRow Unit (a i0)) := by
    rw [← Matrix.vecMulVec_eq, smul_add]
    congr 1
    ext k l
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, hc]
    field_simp
  have hlemma := Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hMunit (c • a i0) (a i0)
  have hentry : (1 + Matrix.replicateRow Unit (a i0) * M⁻¹ * Matrix.replicateCol Unit (c • a i0)).det =
      1 + c * q := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, hq, dotProduct, Matrix.mulVec, Finset.univ_unique,
      Finset.sum_singleton]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hsplit, Matrix.det_smul, hlemma, hentry, Fintype.card_fin] at hle
  have hdetM : 0 < M.det := hdet
  have h3 : (1 - t) ^ r * (1 + c * q) ≤ 1 := by
    have : (1 - t) ^ r * (M.det * (1 + c * q)) ≤ 1 * M.det := by linarith
    nlinarith
  have hr1 : (1 - t) ^ r = (1 - t) * (1 - t) ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : (1 - t) ^ r * (1 + c * q) = (1 - t) ^ r + t * (1 - t) ^ (r - 1) * q := by
    rw [hr1, hc]; field_simp
  linarith

private theorem E1088.dot_mulVec_mulVec {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) (y z : Fin r → ℝ) :
    (Matrix.mulVec (A) (y)) ⬝ᵥ (Matrix.mulVec (B) (z)) = y ⬝ᵥ (Matrix.mulVec (((Matrix.transpose A) * B)) (z)) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private theorem E1088.pd_factor {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.PosDef) :
    ∃ L R : Matrix (Fin r) (Fin r) ℝ, (Matrix.transpose L) * R = 1 ∧ (Matrix.transpose R) * R = M ∧ (Matrix.transpose L) * L = M⁻¹ := by
  classical
  have hH := hM.1
  set U : Matrix (Fin r) (Fin r) ℝ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) with hU
  set e := hH.eigenvalues with he
  have hspec : M = U * Matrix.diagonal e * (Matrix.transpose U) := by
    have h := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] at h
    exact h
  have hUU : U * (Matrix.transpose U) = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using this
  have hUtU : (Matrix.transpose U) * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using this
  have hepos : ∀ i, 0 < e i := hM.eigenvalues_pos
  set sq : Fin r → ℝ := fun i => Real.sqrt (e i) with hsq
  have hsqpos : ∀ i, 0 < sq i := fun i => Real.sqrt_pos.2 (hepos i)
  refine ⟨Matrix.diagonal (fun i => (sq i)⁻¹) * (Matrix.transpose U), Matrix.diagonal sq * (Matrix.transpose U), ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have : (fun i => (sq i)⁻¹ * sq i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hsqpos i).ne'
    rw [this, Matrix.diagonal_one, Matrix.one_mul, hUU]
  · have hss : (fun i => sq i * sq i) = e := funext fun i => Real.mul_self_sqrt (hepos i).le
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal, hss, hspec, Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    symm
    apply Matrix.inv_eq_right_inv
    rw [hspec]
    calc U * Matrix.diagonal e * (Matrix.transpose U) * (U * (Matrix.diagonal (fun i => (sq i)⁻¹ * (sq i)⁻¹) * (Matrix.transpose U)))
        = U * (Matrix.diagonal e * ((Matrix.transpose U) * U) * Matrix.diagonal (fun i => (sq i)⁻¹ * (sq i)⁻¹)) * (Matrix.transpose U) := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.transpose U) := by
          rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have : (fun i => e i * ((sq i)⁻¹ * (sq i)⁻¹)) = fun _ => (1 : ℝ) := by
            funext i
            have h1 : sq i * sq i = e i := Real.mul_self_sqrt (hepos i).le
            rw [← h1]; field_simp [(hsqpos i).ne']
          rw [this, Matrix.diagonal_one, Matrix.mul_one]
      _ = 1 := hUU

private theorem E1088.rank_factor {α β : Type*} [DecidableEq α] [DecidableEq β] (N : α → β → ℝ)
    (X : Finset α) (Y : Finset β) :
    ∃ (r : ℕ) (a : X → Fin r → ℝ) (b : Y → Fin r → ℝ), r = E1088.rankOn N X Y ∧
      (∀ (i : X) (j : Y), N i j = a i ⬝ᵥ b j) ∧
        (∀ x : Fin r → ℝ, (∀ i, a i ⬝ᵥ x = 0) → x = 0) := by
  classical
  set A : Matrix X Y ℝ := Matrix.of fun (i : X) (j : Y) => N i j with hA
  set V := LinearMap.range A.mulVecLin with hV
  set bV := Module.finBasis ℝ V with hbV
  let col : Y → V := fun j => ⟨A.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  refine ⟨Module.finrank ℝ V, fun i k => (bV k : X → ℝ) i, fun j k => bV.repr (col j) k, rfl,
    ?_, ?_⟩
  · intro i j
    have h := bV.sum_repr (col j)
    have h2 := congrArg (fun v : V => (v : X → ℝ) i) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    have hcol : ((col j : V) : X → ℝ) i = N i j := by
      simp [col, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, hA]
    rw [← hcol, ← h2, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro x hx
    have hsum : ∑ k, x k • bV k = 0 := by
      apply Subtype.ext
      funext i
      have := hx i
      simp only [dotProduct] at this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    funext k
    exact Fintype.linearIndependent_iff.1 bV.linearIndependent x hsum k

private noncomputable def E1088.embR {r : ℕ} (s : ℕ) (v : Fin r → ℝ) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (fun k : Fin s => if hk : (k : ℕ) < r then v ⟨k, hk⟩ else 0)

private theorem E1088.embR_inner {r s : ℕ} (hrs : r ≤ s) (v w : Fin r → ℝ) :
    Inner.inner ℝ (E1088.embR s v) (E1088.embR s w) = v ⬝ᵥ w := by
  let f : ℕ → ℝ := fun n => if h : n < r then v ⟨n, h⟩ * w ⟨n, h⟩ else 0
  have h1 : Inner.inner ℝ (E1088.embR s v) (E1088.embR s w) = ∑ k : Fin s, f k := by
    simp only [E1088.embR, PiLp.inner_apply, f]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) < r <;> simp [hk, mul_comm]
  have h2 : v ⬝ᵥ w = ∑ k : Fin r, f k := by
    simp only [dotProduct, f]
    exact Finset.sum_congr rfl fun k _ => by simp [k.2]
  rw [h1, h2, Fin.sum_univ_eq_sum_range f s, Fin.sum_univ_eq_sum_range f r]
  symm
  refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) fun n _ hn => ?_
  simp only [Finset.mem_range] at hn
  simp [f, hn]

private theorem E1088.embR_norm_sq {r s : ℕ} (hrs : r ≤ s) (v : Fin r → ℝ) : ‖E1088.embR s v‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, E1088.embR_inner hrs]

private theorem E1088.norm_le_of_sq_le {E : Type*} [NormedAddCommGroup E] {e : E} {B : ℝ} (hB : 0 ≤ B)
    (h : ‖e‖ ^ 2 ≤ B ^ 2) : ‖e‖ ≤ B := by
  nlinarith [norm_nonneg e]

private theorem E1088.john_factor_proved {α β : Type*} [DecidableEq α] [DecidableEq β] (N : α → β → ℝ)
    (X : Finset α) (Y : Finset β) (s : ℕ) (hs1 : 1 ≤ s) (K : ℝ) (hK0 : 0 ≤ K)
    (hrank : E1088.rankOn N X Y ≤ s) (hK : ∀ x ∈ X, ∀ w ∈ Y, |N x w| ≤ K) :
    ∃ (u : α → EuclideanSpace ℝ (Fin s)) (v : β → EuclideanSpace ℝ (Fin s)),
      (∀ x ∈ X, ∀ w ∈ Y, N x w = Inner.inner ℝ (u x) (v w)) ∧
      (∀ x ∈ X, ‖u x‖ ≤ (s : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ w ∈ Y, ‖v w‖ ≤ K * (s : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨r, a, b, hr, hab, hspan⟩ := E1088.rank_factor N X Y
  have hrs : r ≤ s := hr ▸ hrank
  have hs4 : (0 : ℝ) ≤ (s : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · refine ⟨0, 0, fun x hx w hw => ?_, fun x _ => by simpa using hs4,
      fun w _ => by simpa using mul_nonneg hK0 hs4⟩
    have h := hab ⟨x, hx⟩ ⟨w, hw⟩
    subst hr0
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty] at h
    simp [h]
  have : Nonempty X := by
    rcases isEmpty_or_nonempty X with h | h
    · exfalso
      have := hspan (fun _ => 1) (fun i => isEmptyElim i)
      have h1 := congrFun this ⟨0, hr1⟩
      simp at h1
    · exact h
  obtain ⟨lam, hlam0, hlam1, hMpd, hopt⟩ := E1088.kw_design a hr1 hspan
  obtain ⟨L, R, hLR, hRR, hLL⟩ := E1088.pd_factor _ hMpd
  set c : ℝ := (r : ℝ) ^ (1 / 4 : ℝ) with hc
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hcpos : 0 < c := Real.rpow_pos_of_pos hrpos _
  have hc2 : c ^ 2 = Real.sqrt r := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hrpos.le, Real.sqrt_eq_rpow]; norm_num
  have hcs : c ≤ (s : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hrpos.le (by exact_mod_cast hrs) (by norm_num)
  refine ⟨fun x => if hx : x ∈ X then c⁻¹ • E1088.embR s (Matrix.mulVec (L) (a ⟨x, hx⟩)) else 0,
    fun w => if hw : w ∈ Y then c • E1088.embR s (Matrix.mulVec (R) (b ⟨w, hw⟩)) else 0, ?_, ?_, ?_⟩
  · intro x hx w hw
    simp only [dif_pos hx, dif_pos hw, inner_smul_left, inner_smul_right, E1088.embR_inner hrs,
      E1088.dot_mulVec_mulVec, hLR, Matrix.one_mulVec, RCLike.conj_to_real]
    rw [hab ⟨x, hx⟩ ⟨w, hw⟩]
    field_simp
  · intro x hx
    simp only [dif_pos hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hcpos]
    have hq : ‖E1088.embR s (Matrix.mulVec (L) (a ⟨x, hx⟩))‖ ≤ Real.sqrt r := by
      refine E1088.norm_le_of_sq_le (Real.sqrt_nonneg _) ?_
      rw [E1088.embR_norm_sq hrs, E1088.dot_mulVec_mulVec, hLL, Real.sq_sqrt hrpos.le]
      exact hopt _
    calc c⁻¹ * ‖E1088.embR s (Matrix.mulVec (L) (a ⟨x, hx⟩))‖ ≤ c⁻¹ * Real.sqrt r :=
          mul_le_mul_of_nonneg_left hq (inv_nonneg.2 hcpos.le)
      _ = c := by rw [← hc2]; field_simp
      _ ≤ _ := hcs
  · intro w hw
    simp only [dif_pos hw, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    have hq : ‖E1088.embR s (Matrix.mulVec (R) (b ⟨w, hw⟩))‖ ≤ K := by
      refine E1088.norm_le_of_sq_le hK0 ?_
      rw [E1088.embR_norm_sq hrs, E1088.dot_mulVec_mulVec, hRR, E1088.designMat_quad]
      calc ∑ i, lam i * (a i ⬝ᵥ b ⟨w, hw⟩) * (a i ⬝ᵥ b ⟨w, hw⟩)
          ≤ ∑ i, lam i * K ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hN := hK i.1 i.2 w hw
            rw [show N i w = a i ⬝ᵥ b ⟨w, hw⟩ from hab i ⟨w, hw⟩] at hN
            have : (a i ⬝ᵥ b ⟨w, hw⟩) * (a i ⬝ᵥ b ⟨w, hw⟩) ≤ K ^ 2 := by
              rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hN 2
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (hlam0 i)
        _ = K ^ 2 := by rw [← Finset.sum_mul, hlam1, one_mul]
    calc c * ‖E1088.embR s (Matrix.mulVec (R) (b ⟨w, hw⟩))‖ ≤ c * K := mul_le_mul_of_nonneg_left hq hcpos.le
      _ = K * c := mul_comm _ _
      _ ≤ K * (s : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hcs hK0

private noncomputable def E1088.roundsT (K δ : ℝ) (s : ℕ) : ℕ :=
  ⌈Real.pi * K * Real.sqrt s * Real.log (2 / δ ^ 2)⌉₊

private theorem E1088.john_factor {α β : Type*} [DecidableEq α] [DecidableEq β] (N : α → β → ℝ)
    (X : Finset α) (Y : Finset β) (s : ℕ) (hs1 : 1 ≤ s) (K : ℝ) (hK0 : 0 ≤ K)
    (hrank : E1088.rankOn N X Y ≤ s) (hK : ∀ x ∈ X, ∀ w ∈ Y, |N x w| ≤ K) :
    ∃ (u : α → EuclideanSpace ℝ (Fin s)) (v : β → EuclideanSpace ℝ (Fin s)),
      (∀ x ∈ X, ∀ w ∈ Y, N x w = Inner.inner ℝ (u x) (v w)) ∧
      (∀ x ∈ X, ‖u x‖ ≤ (s : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ w ∈ Y, ‖v w‖ ≤ K * (s : ℝ) ^ (1 / 4 : ℝ)) :=
  E1088.john_factor_proved N X Y s hs1 K hK0 hrank hK

private noncomputable def E1088.quadrant {s : ℕ} (u v : EuclideanSpace ℝ (Fin s)) : Set (EuclideanSpace ℝ (Fin s)) :=
  {g | 0 ≤ Inner.inner ℝ g u ∧ 0 ≤ Inner.inner ℝ g v}

private theorem E1088.sheppard {s : ℕ} (u v : EuclideanSpace ℝ (Fin s)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin s))).real (E1088.quadrant u v) =
      1 / 2 - Real.arccos (Inner.inner ℝ u v) / (2 * Real.pi) :=
  E1088.sheppard_general u v hu hv

private theorem E1088.measurableSet_quadrant {s : ℕ} (u v : EuclideanSpace ℝ (Fin s)) :
    MeasurableSet (E1088.quadrant u v) := by
  have h1 : IsClosed {g : EuclideanSpace ℝ (Fin s) | 0 ≤ Inner.inner ℝ g u} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  have h2 : IsClosed {g : EuclideanSpace ℝ (Fin s) | 0 ≤ Inner.inner ℝ g v} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  exact (h1.inter h2).measurableSet

private theorem E1088.sheppard_pos {s : ℕ} (u v : EuclideanSpace ℝ (Fin s)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : 0 ≤ Inner.inner ℝ u v) :
    1 / 4 ≤ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin s))).real (E1088.quadrant u v) := by
  rw [E1088.sheppard u v hu hv]
  have h1 := Real.arccos_le_pi_div_two.2 ha
  have hπ := Real.pi_pos
  have : Real.arccos (Inner.inner ℝ u v) / (2 * Real.pi) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

private theorem E1088.sheppard_neg {s : ℕ} (u v : EuclideanSpace ℝ (Fin s)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ha : Inner.inner ℝ u v ≤ -b) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin s))).real (E1088.quadrant u v) ≤
      1 / 4 - b / (2 * Real.pi) := by
  rw [E1088.sheppard u v hu hv]
  have hπ := Real.pi_pos
  have h1 : Real.arccos (-b) ≤ Real.arccos (Inner.inner ℝ u v) := Real.arccos_le_arccos ha
  rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin] at h1
  have h2 : b ≤ Real.arcsin b := by
    have := Real.sin_le (Real.arcsin_nonneg.2 hb0)
    rwa [Real.sin_arcsin (by linarith) hb1] at this
  have h3 : (Real.pi / 2 + b) / (2 * Real.pi) ≤ Real.arccos (Inner.inner ℝ u v) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h4 : (Real.pi / 2 + b) / (2 * Real.pi) = 1 / 4 + b / (2 * Real.pi) := by
    field_simp; ring
  linarith

private theorem E1088.one_sub_pow_le_exp (y L : ℝ) (T : ℕ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hT : L ≤ y * T) :
    (1 - y) ^ T ≤ Real.exp (-L) := by
  calc (1 - y) ^ T ≤ (Real.exp (-y)) ^ T := by
        apply pow_le_pow_left₀ (by linarith)
        have := Real.add_one_le_exp (-y); linarith
    _ = Real.exp (-(y * T)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)

private theorem E1088.rankOn_eq_zero_imp {α β : Type*} [DecidableEq α] [DecidableEq β] (N : α → β → ℝ)
    (X : Finset α) (Y : Finset β) (h : E1088.rankOn N X Y = 0) : ∀ x ∈ X, ∀ w ∈ Y, N x w = 0 := by
  intro x hx w hw
  obtain ⟨r, U, V, hr, hUV⟩ := E1088.exists_factor (Matrix.of fun (i : X) (j : Y) => N i j)
  have hr0 : r = 0 := by rw [hr]; exact h
  subst hr0
  have := congrFun (congrFun hUV ⟨x, hx⟩) ⟨w, hw⟩
  simpa [Matrix.mul_apply] using this

private theorem E1088.lemmaR {α β : Type*} [DecidableEq α] [DecidableEq β] (N : α → β → ℝ)
    (X : Finset α) (Y : Finset β) (s : ℕ) (K δ : ℝ) (hs : E1088.rankOn N X Y ≤ s)
    (hN : ∀ x ∈ X, ∀ w ∈ Y, 1 / 2 ≤ |N x w| ∧ |N x w| ≤ K) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hpos : δ * ((Finset.card X) * (Finset.card Y)) ≤ (Finset.card ((X ×ˢ Y).filter fun p => 0 < N p.1 p.2))) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y,
      δ / 2 * (Finset.card X) ≤ 4 ^ E1088.roundsT K δ s * (Finset.card X') ∧ δ / 2 * (Finset.card Y) ≤ 4 ^ E1088.roundsT K δ s * (Finset.card Y') ∧
      ((Finset.card ((X' ×ˢ Y').filter fun p => N p.1 p.2 < 0)) : ℝ) ≤ δ * ((Finset.card X') * (Finset.card Y')) := by
  classical
  set T := E1088.roundsT K δ s with hT
  have h4T : (1 : ℝ) ≤ 4 ^ T := one_le_pow₀ (by norm_num)
  by_cases hne : X.Nonempty ∧ Y.Nonempty
  swap
  · refine ⟨X, subset_refl _, Y, subset_refl _, ?_, ?_, ?_⟩
    · have : (0 : ℝ) ≤ (Finset.card X) := Nat.cast_nonneg _
      nlinarith
    · have : (0 : ℝ) ≤ (Finset.card Y) := Nat.cast_nonneg _
      nlinarith
    · have : X ×ˢ Y = ∅ := by
        rcases not_and_or.1 hne with h | h
        · rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h]
        · rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h]
      simp only [this, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      positivity
  obtain ⟨⟨x0, hx0⟩, ⟨w0, hw0⟩⟩ := hne
  have hK : 1 / 2 ≤ K := (hN x0 hx0 w0 hw0).1.trans (hN x0 hx0 w0 hw0).2
  have hs1 : 1 ≤ s := by
    by_contra h
    have h0 : E1088.rankOn N X Y = 0 := by omega
    have h1 := E1088.rankOn_eq_zero_imp N X Y h0 x0 hx0 w0 hw0
    have h2 := (hN x0 hx0 w0 hw0).1
    rw [h1, abs_zero] at h2; norm_num at h2
  obtain ⟨u, v, hNuv, hu, hv⟩ := E1088.john_factor N X Y s hs1 K (by linarith) hs (fun x hx w hw => (hN x hx w hw).2)
  set c4 : ℝ := (s : ℝ) ^ (1 / 4 : ℝ) with hc4
  have hs1r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hc4pos : 0 < c4 := Real.rpow_pos_of_pos (by linarith) _
  have hc4sq : c4 * c4 = Real.sqrt s := by
    rw [hc4, ← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]; norm_num
  have hsqrt1 : 1 ≤ Real.sqrt s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hs1r
  have hun : ∀ x ∈ X, 0 < ‖u x‖ := by
    intro x hx
    rw [norm_pos_iff]; intro h0
    have := (hN x hx w0 hw0).1
    rw [hNuv x hx w0 hw0, h0, inner_zero_left, abs_zero] at this; norm_num at this
  have hvn : ∀ w ∈ Y, 0 < ‖v w‖ := by
    intro w hw
    rw [norm_pos_iff]; intro h0
    have := (hN x0 hx0 w hw).1
    rw [hNuv x0 hx0 w hw, h0, inner_zero_right, abs_zero] at this; norm_num at this
  set uh : α → EuclideanSpace ℝ (Fin s) := fun x => ‖u x‖⁻¹ • u x with huh
  set vh : β → EuclideanSpace ℝ (Fin s) := fun w => ‖v w‖⁻¹ • v w with hvh
  have huh1 : ∀ x ∈ X, ‖uh x‖ = 1 := fun x hx => by
    simp only [huh]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hun x hx).ne']
  have hvh1 : ∀ w ∈ Y, ‖vh w‖ = 1 := fun w hw => by
    simp only [hvh]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hvn w hw).ne']
  have hinner : ∀ x ∈ X, ∀ w ∈ Y, Inner.inner ℝ (uh x) (vh w) = N x w / (‖u x‖ * ‖v w‖) := by
    intro x hx w hw
    simp only [huh, hvh]
    rw [real_inner_smul_left, real_inner_smul_right, ← hNuv x hx w hw]
    field_simp
  set b : ℝ := 1 / (2 * K * Real.sqrt s) with hb
  have hKs : 1 ≤ 2 * K * Real.sqrt s := by nlinarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one (by linarith)]; exact hKs
  have hbK : b * (K * Real.sqrt s) = 1 / 2 := by
    rw [hb]; field_simp
  have hmarg_pos : ∀ x ∈ X, ∀ w ∈ Y, 0 < N x w → 0 ≤ Inner.inner ℝ (uh x) (vh w) := by
    intro x hx w hw h
    rw [hinner x hx w hw]
    exact div_nonneg h.le (mul_pos (hun x hx) (hvn w hw)).le
  have hmarg_neg : ∀ x ∈ X, ∀ w ∈ Y, N x w < 0 → Inner.inner ℝ (uh x) (vh w) ≤ -b := by
    intro x hx w hw h
    rw [hinner x hx w hw]
    have hP := mul_pos (hun x hx) (hvn w hw)
    have hPle : ‖u x‖ * ‖v w‖ ≤ K * Real.sqrt s := by
      have := mul_le_mul (hu x hx) (hv w hw) (norm_nonneg _) hc4pos.le
      rw [← hc4sq]; nlinarith
    have hNle : N x w ≤ -(1 / 2) := by
      have := (hN x hx w hw).1
      rw [abs_of_neg h] at this; linarith
    rw [div_le_iff₀ hP]
    nlinarith
  set γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin s)) with hγ
  set p : α → β → ℝ := fun x w => γ.real (E1088.quadrant (uh x) (vh w)) with hp
  have hp_pos : ∀ x ∈ X, ∀ w ∈ Y, 0 < N x w → 1 / 4 ≤ p x w := fun x hx w hw h =>
    E1088.sheppard_pos _ _ (huh1 x hx) (hvh1 w hw) (hmarg_pos x hx w hw h)
  have hp_neg : ∀ x ∈ X, ∀ w ∈ Y, N x w < 0 → p x w ≤ 1 / 4 * (1 - 2 * b / Real.pi) := by
    intro x hx w hw h
    have := E1088.sheppard_neg _ _ (huh1 x hx) (hvh1 w hw) b hb0.le hb1 (hmarg_neg x hx w hw h)
    have hπ := Real.pi_pos
    have e : 1 / 4 - b / (2 * Real.pi) = 1 / 4 * (1 - 2 * b / Real.pi) := by field_simp; ring
    linarith
  have hp_nn : ∀ x w, 0 ≤ p x w := fun x w => MeasureTheory.measureReal_nonneg
  set μ : MeasureTheory.Measure (Fin T → EuclideanSpace ℝ (Fin s)) := MeasureTheory.Measure.pi fun _ => γ with hμ
  set B : α → β → Set (Fin T → EuclideanSpace ℝ (Fin s)) :=
    fun x w => Set.pi Set.univ fun _ => E1088.quadrant (uh x) (vh w) with hB
  have hBmeas : ∀ x w, MeasurableSet (B x w) := fun x w =>
    MeasurableSet.univ_pi fun _ => E1088.measurableSet_quadrant _ _
  have hμB : ∀ x w, μ.real (B x w) = p x w ^ T := by
    intro x w
    simp only [hμ, hB, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, hp]
  set Qp := (X ×ˢ Y).filter fun q => 0 < N q.1 q.2 with hQp
  set Qn := (X ×ˢ Y).filter fun q => N q.1 q.2 < 0 with hQn
  set F : (Fin T → EuclideanSpace ℝ (Fin s)) → ℝ := fun ω =>
    (∑ q ∈ Qp, (B q.1 q.2).indicator 1 ω) - (1 / δ) * ∑ q ∈ Qn, (B q.1 q.2).indicator 1 ω
    with hF
  have hint : ∀ q : α × β, MeasureTheory.Integrable ((B q.1 q.2).indicator (1 : (Fin T → EuclideanSpace ℝ (Fin s)) → ℝ)) μ := fun q =>
    (MeasureTheory.integrable_const (1 : ℝ)).indicator (hBmeas q.1 q.2)
  have hFint : MeasureTheory.Integrable F μ :=
    (MeasureTheory.integrable_finsetSum _ fun q _ => hint q).sub
      ((MeasureTheory.integrable_finsetSum _ fun q _ => hint q).const_mul _)
  have hIF : ∫ ω, F ω ∂μ = (∑ q ∈ Qp, p q.1 q.2 ^ T) - (1 / δ) * ∑ q ∈ Qn, p q.1 q.2 ^ T := by
    simp only [hF]
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_finsetSum _ fun q _ => hint q)
      ((MeasureTheory.integrable_finsetSum _ fun q _ => hint q).const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun q _ => hint q, MeasureTheory.integral_finsetSum _ fun q _ => hint q]
    simp only [MeasureTheory.integral_indicator_one (hBmeas _ _), hμB]
  set y : ℝ := 2 * b / Real.pi with hy
  have hπ := Real.pi_pos
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hπ]; have := Real.pi_gt_three; linarith
  have hL : Real.log (2 / δ ^ 2) ≤ y * T := by
    have hlog : 0 ≤ Real.log (2 / δ ^ 2) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hTge : Real.pi * K * Real.sqrt s * Real.log (2 / δ ^ 2) ≤ T := Nat.le_ceil _
    have : y * (Real.pi * K * Real.sqrt s * Real.log (2 / δ ^ 2)) = Real.log (2 / δ ^ 2) := by
      rw [hy]
      have : 2 * b * (K * Real.sqrt s) = 1 := by linarith
      field_simp
      linear_combination Real.log (2 / δ ^ 2) * this
    nlinarith
  have hexp : (1 - y) ^ T ≤ δ ^ 2 / 2 := by
    have := E1088.one_sub_pow_le_exp y _ T hy0 hy1 hL
    rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at this
  have hq : (0 : ℝ) < (1 / 4) ^ T := by positivity
  have hsumP : (Finset.card Qp) * (1 / 4 : ℝ) ^ T ≤ ∑ q ∈ Qp, p q.1 q.2 ^ T := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq' => ?_
    obtain ⟨hqXY, hq0⟩ := Finset.mem_filter.1 hq'
    obtain ⟨hqx, hqw⟩ := Finset.mem_product.1 hqXY
    exact pow_le_pow_left₀ (by norm_num) (hp_pos q.1 hqx q.2 hqw hq0) T
  have hsumN : ∑ q ∈ Qn, p q.1 q.2 ^ T ≤ ((Finset.card X) * (Finset.card Y) : ℝ) * ((1 / 4) ^ T * (δ ^ 2 / 2)) := by
    calc ∑ q ∈ Qn, p q.1 q.2 ^ T ≤ ∑ _q ∈ Qn, (1 / 4 : ℝ) ^ T * (δ ^ 2 / 2) := by
          refine Finset.sum_le_sum fun q hq' => ?_
          obtain ⟨hqXY, hq0⟩ := Finset.mem_filter.1 hq'
          obtain ⟨hqx, hqw⟩ := Finset.mem_product.1 hqXY
          calc p q.1 q.2 ^ T ≤ (1 / 4 * (1 - 2 * b / Real.pi)) ^ T :=
                pow_le_pow_left₀ (hp_nn _ _) (hp_neg q.1 hqx q.2 hqw hq0) T
            _ = (1 / 4) ^ T * (1 - y) ^ T := by rw [mul_pow]
            _ ≤ (1 / 4) ^ T * (δ ^ 2 / 2) := mul_le_mul_of_nonneg_left hexp hq.le
      _ = (Finset.card Qn) * ((1 / 4 : ℝ) ^ T * (δ ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.card X) * (Finset.card Y) : ℝ) * ((1 / 4) ^ T * (δ ^ 2 / 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.card Qn) ≤ (Finset.card X) * (Finset.card Y) := (Finset.card_filter_le _ _).trans (Finset.card_product X Y).le
          exact_mod_cast this
  have hEF : (1 / 4 : ℝ) ^ T * (δ / 2) * ((Finset.card X) * (Finset.card Y)) ≤ ∫ ω, F ω ∂μ := by
    rw [hIF]
    have h1 : δ * ((Finset.card X) * (Finset.card Y)) * (1 / 4 : ℝ) ^ T ≤ ∑ q ∈ Qp, p q.1 q.2 ^ T :=
      (mul_le_mul_of_nonneg_right hpos hq.le).trans hsumP
    have h2 : (1 / δ) * ∑ q ∈ Qn, p q.1 q.2 ^ T ≤
        (1 / δ) * (((Finset.card X) * (Finset.card Y) : ℝ) * ((1 / 4) ^ T * (δ ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left hsumN (by positivity)
    have h3 : (1 / δ) * (((Finset.card X) * (Finset.card Y) : ℝ) * ((1 / 4) ^ T * (δ ^ 2 / 2))) =
        (1 / 4 : ℝ) ^ T * (δ / 2) * ((Finset.card X) * (Finset.card Y)) := by field_simp
    nlinarith
  obtain ⟨ω, hω⟩ := MeasureTheory.exists_integral_le hFint
  set X' := X.filter fun x => ∀ t, 0 ≤ Inner.inner ℝ (ω t) (uh x) with hX'
  set Y' := Y.filter fun w => ∀ t, 0 ≤ Inner.inner ℝ (ω t) (vh w) with hY'
  have hmemB : ∀ q ∈ X ×ˢ Y, ω ∈ B q.1 q.2 ↔ q ∈ X' ×ˢ Y' := by
    intro q hq'
    obtain ⟨hqx, hqw⟩ := Finset.mem_product.1 hq'
    simp only [hB, Set.mem_pi, Set.mem_univ, true_implies, E1088.quadrant, Set.mem_ofPred_eq, hX', hY',
      Finset.mem_product, Finset.mem_filter]
    constructor
    · intro h; exact ⟨⟨hqx, fun t => (h t).1⟩, ⟨hqw, fun t => (h t).2⟩⟩
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ t; exact ⟨h1 t, h2 t⟩
  have hcount : ∀ (Q : Finset (α × β)) (P : α × β → Prop) [DecidablePred P],
      Q = (X ×ˢ Y).filter P →
      ∑ q ∈ Q, (B q.1 q.2).indicator (1 : (Fin T → EuclideanSpace ℝ (Fin s)) → ℝ) ω = (Finset.card ((X' ×ˢ Y').filter P)) := by
    intro Q P _ hQ
    rw [hQ]
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
    norm_cast
    congr 1
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq', hP⟩, hB'⟩
      exact ⟨(hmemB q hq').1 hB', hP⟩
    · rintro ⟨hq', hP⟩
      have hq'' : q ∈ X ×ˢ Y := by
        obtain ⟨a, b'⟩ := Finset.mem_product.1 hq'
        exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 a).1, (Finset.mem_filter.1 b').1⟩
      exact ⟨⟨hq'', hP⟩, (hmemB q hq'').2 hq'⟩
  have hFω : F ω = ((Finset.card ((X' ×ˢ Y').filter fun q => 0 < N q.1 q.2)) : ℝ) -
      (1 / δ) * ((Finset.card ((X' ×ˢ Y').filter fun q => N q.1 q.2 < 0)) : ℝ) := by
    simp only [hF]
    rw [hcount Qp (fun q => 0 < N q.1 q.2) hQp, hcount Qn (fun q => N q.1 q.2 < 0) hQn]
  set Pc : ℝ := (((Finset.card ((X' ×ˢ Y').filter fun q => 0 < N q.1 q.2)) : ℕ) : ℝ) with hPc
  set Nc : ℝ := (((Finset.card ((X' ×ˢ Y').filter fun q => N q.1 q.2 < 0)) : ℕ) : ℝ) with hNc
  have hmain : (1 / 4 : ℝ) ^ T * (δ / 2) * ((Finset.card X) * (Finset.card Y)) ≤ Pc - (1 / δ) * Nc := by
    rw [← hFω]; linarith
  have hPle : Pc ≤ (Finset.card X') * (Finset.card Y') := by
    have : (Finset.card ((X' ×ˢ Y').filter fun q => 0 < N q.1 q.2)) ≤ (Finset.card X') * (Finset.card Y') :=
      (Finset.card_filter_le _ _).trans (Finset.card_product X' Y').le
    rw [hPc]; exact_mod_cast this
  have hXpos : (0 : ℝ) < (Finset.card X) := by exact_mod_cast Finset.card_pos.2 ⟨x0, hx0⟩
  have hYpos : (0 : ℝ) < (Finset.card Y) := by exact_mod_cast Finset.card_pos.2 ⟨w0, hw0⟩
  have hNc0 : 0 ≤ Nc := Nat.cast_nonneg _
  have hpos' : 0 < (1 / 4 : ℝ) ^ T * (δ / 2) * ((Finset.card X) * (Finset.card Y)) := by positivity
  have hX'le : ((Finset.card X') : ℝ) ≤ (Finset.card X) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hY'le : ((Finset.card Y') : ℝ) ≤ (Finset.card Y) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have h4q : (4 : ℝ) ^ T * (1 / 4) ^ T = 1 := by rw [← mul_pow]; norm_num
  have hXY' : (1 / 4 : ℝ) ^ T * (δ / 2) * ((Finset.card X) * (Finset.card Y)) ≤ (Finset.card X') * (Finset.card Y') := by
    have : 0 ≤ (1 / δ) * Nc := by positivity
    linarith
  refine ⟨X', Finset.filter_subset _ _, Y', Finset.filter_subset _ _, ?_, ?_, ?_⟩
  ·
    have h1 : (1 / 4 : ℝ) ^ T * (δ / 2) * ((Finset.card X) * (Finset.card Y)) ≤ (Finset.card X') * (Finset.card Y) := by
      have : ((Finset.card X') : ℝ) * (Finset.card Y') ≤ (Finset.card X') * (Finset.card Y) := mul_le_mul_of_nonneg_left hY'le (Nat.cast_nonneg _)
      linarith
    have h2 : (1 / 4 : ℝ) ^ T * (δ / 2) * (Finset.card X) ≤ (Finset.card X') := by
      have := h1
      rw [show (1 / 4 : ℝ) ^ T * (δ / 2) * ((Finset.card X) * (Finset.card Y)) = ((1 / 4 : ℝ) ^ T * (δ / 2) * (Finset.card X)) * (Finset.card Y)
        by ring] at this
      exact le_of_mul_le_mul_right this hYpos
    calc δ / 2 * (Finset.card X) = 4 ^ T * ((1 / 4 : ℝ) ^ T * (δ / 2) * (Finset.card X)) := by
          rw [show (4 : ℝ) ^ T * ((1 / 4 : ℝ) ^ T * (δ / 2) * (Finset.card X)) =
            ((4 : ℝ) ^ T * (1 / 4) ^ T) * (δ / 2 * (Finset.card X)) by ring, h4q, one_mul]
      _ ≤ 4 ^ T * (Finset.card X') := mul_le_mul_of_nonneg_left h2 (by positivity)
  · have h1 : (1 / 4 : ℝ) ^ T * (δ / 2) * ((Finset.card X) * (Finset.card Y)) ≤ (Finset.card X) * (Finset.card Y') := by
      have : ((Finset.card X') : ℝ) * (Finset.card Y') ≤ (Finset.card X) * (Finset.card Y') := mul_le_mul_of_nonneg_right hX'le (Nat.cast_nonneg _)
      linarith
    have h2 : (1 / 4 : ℝ) ^ T * (δ / 2) * (Finset.card Y) ≤ (Finset.card Y') := by
      have := h1
      rw [show (1 / 4 : ℝ) ^ T * (δ / 2) * ((Finset.card X) * (Finset.card Y)) = ((1 / 4 : ℝ) ^ T * (δ / 2) * (Finset.card Y)) * (Finset.card X)
        by ring, mul_comm ((Finset.card X) : ℝ) ((Finset.card Y') : ℝ)] at this
      exact le_of_mul_le_mul_right this hXpos
    calc δ / 2 * (Finset.card Y) = 4 ^ T * ((1 / 4 : ℝ) ^ T * (δ / 2) * (Finset.card Y)) := by
          rw [show (4 : ℝ) ^ T * ((1 / 4 : ℝ) ^ T * (δ / 2) * (Finset.card Y)) =
            ((4 : ℝ) ^ T * (1 / 4) ^ T) * (δ / 2 * (Finset.card Y)) by ring, h4q, one_mul]
      _ ≤ 4 ^ T * (Finset.card Y') := mul_le_mul_of_nonneg_left h2 (by positivity)
  ·
    have h1 : (1 / δ) * Nc ≤ Pc := by linarith
    have h2 : Nc ≤ δ * Pc := by
      have := mul_le_mul_of_nonneg_left h1 hδ0.le
      rwa [← mul_assoc, mul_one_div_cancel hδ0.ne', one_mul] at this
    calc Nc ≤ δ * Pc := h2
      _ ≤ δ * ((Finset.card X') * (Finset.card Y')) := mul_le_mul_of_nonneg_left hPle hδ0.le

private theorem E1088.rank_finset_prod_le {ι : Type*} [DecidableEq ι] {m n : Type*} [Fintype m] [Fintype n] (A : Finset ι)
    (F : ι → Matrix m n ℝ) :
    (Matrix.of fun i j => ∏ t ∈ A, F t i j).rank ≤ ∏ t ∈ A, (F t).rank := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have : (Matrix.of fun (_ : m) (_ : n) => (1 : ℝ)) = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
      ext; simp [Matrix.vecMulVec]
    rw [this]; exact Matrix.rank_vecMulVec_le _ _
  | insert a A haA ih =>
    have : (Matrix.of fun i j => ∏ t ∈ Insert.insert a A, F t i j) =
        Matrix.hadamard (F a) (Matrix.of fun i j => ∏ t ∈ A, F t i j) := by
      ext i j; simp [Finset.prod_insert haA]
    rw [this, Finset.prod_insert haA]
    exact (E1088.rank_hadamard_le _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem E1088.rank_tf_le {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] {m n : Type*} [Fintype m] [Fintype n] (t : E1088.TF α β) (fx : m → α)
    (fw : n → β) : (Matrix.of fun i j => t.eval (fx i) (fw j)).rank ≤ 1 := by
  cases t with
  | inl a =>
    have : (Matrix.of fun i j => (E1088.TF.row a : E1088.TF α β).eval (fx i) (fw j)) =
        Matrix.vecMulVec (fun i => a (fx i)) (fun _ => 1) := by ext; simp [Matrix.vecMulVec, E1088.TF.eval]
    rw [this]; exact Matrix.rank_vecMulVec_le _ _
  | inr b =>
    have : (Matrix.of fun i j => (E1088.TF.col b : E1088.TF α β).eval (fx i) (fw j)) =
        Matrix.vecMulVec (fun _ => 1) (fun j => b (fw j)) := by ext; simp [Matrix.vecMulVec, E1088.TF.eval]
    rw [this]; exact Matrix.rank_vecMulVec_le _ _

private theorem E1088.rank_neg_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (-A).rank ≤ A.rank := by
  rw [show -A = (-1 : ℝ) • A by simp,
    Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero (by norm_num))]

private theorem E1088.rankOn_sub_tf {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (M : α → β → ℝ) (t : E1088.TF α β) (X : Finset α) (Y : Finset β) :
    E1088.rankOn (fun x w => M x w - t.eval x w) X Y ≤ E1088.rankOn M X Y + 1 := by
  unfold E1088.rankOn
  have : (Matrix.of fun (i : X) (j : Y) => M i j - t.eval i j) =
      (Matrix.of fun (i : X) (j : Y) => M i j) +
        -(Matrix.of fun (i : X) (j : Y) => t.eval i j) := by
    ext; simp [sub_eq_add_neg]
  rw [this]
  refine (E1088.rank_add_le' _ _).trans (Nat.add_le_add_left ?_ _)
  exact (E1088.rank_neg_le _).trans (E1088.rank_tf_le t (fun i : X => (i : α)) (fun j : Y => (j : β)))

private theorem E1088.rankOn_prod_sub {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] (M : α → β → ℝ) (τ : ι → E1088.TF α β) (A : Finset ι) (X : Finset α)
    (Y : Finset β) (r : ℕ) (hr : E1088.rankOn M X Y ≤ r) :
    E1088.rankOn (fun x w => ∏ t ∈ A, (M x w - (τ t).eval x w)) X Y ≤ (r + 1) ^ (Finset.card A) := by
  unfold E1088.rankOn
  have := E1088.rank_finset_prod_le A
    (fun t => Matrix.of fun (i : X) (j : Y) => M i j - (τ t).eval i j)
  refine this.trans ?_
  calc ∏ t ∈ A, (Matrix.of fun (i : X) (j : Y) => M i j - (τ t).eval i j).rank
      ≤ ∏ _t ∈ A, (r + 1) := Finset.prod_le_prod' fun t _ =>
        (E1088.rankOn_sub_tf M (τ t) X Y).trans (by unfold E1088.rankOn at hr ⊢; omega)
    _ = (r + 1) ^ (Finset.card A) := by simp

private theorem E1088.rankOn_rescale {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] (M : α → β → ℝ) (φ : α → ℝ) (θ : β → ℝ) (qr : α → ℝ) (qc : β → ℝ)
    (X : Finset α) (Y : Finset β) :
    E1088.rankOn (fun x w => (M x w - (φ x + θ w)) / (qr x * qc w)) X Y ≤ E1088.rankOn M X Y + 2 := by
  unfold E1088.rankOn
  have h1 : (Matrix.of fun (i : X) (j : Y) => (M i j - (φ i + θ j)) / (qr i * qc j)) =
      Matrix.hadamard ((Matrix.of fun (i : X) (j : Y) => M i j) + Matrix.vecMulVec (fun i : X => -φ i) (fun _ => 1) +
        Matrix.vecMulVec (fun _ => 1) (fun j : Y => -θ j))
        (Matrix.vecMulVec (fun i : X => 1 / qr i) (fun j : Y => 1 / qc j)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.hadamard_apply, Matrix.add_apply, Matrix.vecMulVec_apply, one_div,
      div_eq_mul_inv, mul_inv]
    ring
  rw [h1]
  refine (E1088.rank_hadamard_le _ _).trans ?_
  have h2 := Matrix.rank_vecMulVec_le (fun i : X => 1 / qr i) (fun j : Y => 1 / qc j)
  have h3 := E1088.rank_add_le' ((Matrix.of fun (i : X) (j : Y) => M i j) +
    Matrix.vecMulVec (fun i : X => -φ i) (fun _ => 1)) (Matrix.vecMulVec (fun _ => 1) (fun j : Y => -θ j))
  have h4 := E1088.rank_add_le' (Matrix.of fun (i : X) (j : Y) => M i j)
    (Matrix.vecMulVec (fun i : X => -φ i) (fun _ => 1))
  have h5 := Matrix.rank_vecMulVec_le (fun i : X => -φ i) (fun _ : Y => (1 : ℝ))
  have h6 := Matrix.rank_vecMulVec_le (fun _ : X => (1 : ℝ)) (fun j : Y => -θ j)
  calc _ ≤ (Matrix.rank (Matrix.of fun (i : X) (j : Y) => M i j) + 2) * 1 :=
        Nat.mul_le_mul (by omega) h2
    _ = _ := by ring

private noncomputable def E1088.RainbowF {P : Type*} (δ : P → P → ℝ) (A : Finset P) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, ∀ c ∈ A, ∀ c' ∈ A, a ≠ a' → c ≠ c' → δ a a' = δ c c' →
    (a = c ∧ a' = c') ∨ (a = c' ∧ a' = c)

private noncomputable abbrev E1088.Rainbow {d : ℕ} (A : Finset (ℝ^d)) : Prop := E1088.RainbowF Dist.dist A

private noncomputable def E1088.dists {d : ℕ} (A : Finset (ℝ^d)) : Finset ℝ := A.offDiag.image fun p => Dist.dist p.1 p.2

private theorem E1088.rainbowF_insert_insert {P : Type*} [DecidableEq P] (δ : P → P → ℝ)
    (hcomm : ∀ u v, δ u v = δ v u) (S : Finset P) (b x : P)
    (hbS : E1088.RainbowF δ (Insert.insert b S)) (hxS : E1088.RainbowF δ (Insert.insert x S))
    (hcross : ∀ s ∈ S, ∀ s' ∈ S, δ x s ≠ δ b s')
    (h1 : ∀ s ∈ S, δ x b ≠ δ b s) (h2 : ∀ s ∈ S, δ x b ≠ δ x s)
    (h3 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ x b ≠ δ s s') :
    E1088.RainbowF δ (Insert.insert x (Insert.insert b S)) := by
  have C : ∀ s s', δ x s = δ b s' → s ∈ S → s' ∈ S → False :=
    fun s s' h hs hs' => hcross s hs s' hs' h
  have E1 : ∀ s, δ x b = δ b s → s ∈ S → False := fun s h hs => h1 s hs h
  have E2 : ∀ s, δ x b = δ x s → s ∈ S → False := fun s h hs => h2 s hs h
  have E3 : ∀ s s', δ x b = δ s s' → s ∈ S → s' ∈ S → s ≠ s' → False :=
    fun s s' h hs hs' hne => h3 s hs s' hs' hne h
  intro a ha a' ha' c hc c' hc' hne hne' hd
  have hd1 : δ a a' = δ c c' := hd
  have hd2 : δ c c' = δ a a' := hd.symm
  have hd3 : δ a' a = δ c c' := by rw [hcomm]; exact hd
  have hd4 : δ a a' = δ c' c := by rw [hcomm c']; exact hd
  have hd5 : δ a' a = δ c' c := by rw [hcomm a', hcomm c']; exact hd
  have hd6 : δ c c' = δ a' a := by rw [hcomm a']; exact hd.symm
  have hd7 : δ c' c = δ a a' := by rw [hcomm]; exact hd.symm
  have hd8 : δ c' c = δ a' a := by rw [hcomm c', hcomm a']; exact hd.symm
  simp only [Finset.mem_insert] at ha ha' hc hc'
  rcases ha with rfl | rfl | ha <;> rcases ha' with rfl | rfl | ha' <;>
    rcases hc with rfl | rfl | hc <;> rcases hc' with rfl | rfl | hc' <;>
  first
    | exact absurd rfl hne
    | exact absurd rfl hne'
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | exact hxS _ (by (first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (by assumption) | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by assumption)))) _ (by (first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (by assumption) | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by assumption)))) _ (by (first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (by assumption) | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by assumption)))) _ (by (first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (by assumption) | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by assumption)))) hne hne' hd
    | exact hbS _ (by (first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (by assumption) | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by assumption)))) _ (by (first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (by assumption) | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by assumption)))) _ (by (first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (by assumption) | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by assumption)))) _ (by (first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (by assumption) | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by assumption)))) hne hne' hd
    | exact (C _ _ hd1 (by assumption) (by assumption)).elim
    | exact (E1 _ hd1 (by assumption)).elim
    | exact (E2 _ hd1 (by assumption)).elim
    | exact (E3 _ _ hd1 (by assumption) (by assumption) (by assumption)).elim
    | exact (E3 _ _ hd1 (by assumption) (by assumption) (Ne.symm (by assumption))).elim
    | exact (C _ _ hd2 (by assumption) (by assumption)).elim
    | exact (E1 _ hd2 (by assumption)).elim
    | exact (E2 _ hd2 (by assumption)).elim
    | exact (E3 _ _ hd2 (by assumption) (by assumption) (by assumption)).elim
    | exact (E3 _ _ hd2 (by assumption) (by assumption) (Ne.symm (by assumption))).elim
    | exact (C _ _ hd3 (by assumption) (by assumption)).elim
    | exact (E1 _ hd3 (by assumption)).elim
    | exact (E2 _ hd3 (by assumption)).elim
    | exact (E3 _ _ hd3 (by assumption) (by assumption) (by assumption)).elim
    | exact (E3 _ _ hd3 (by assumption) (by assumption) (Ne.symm (by assumption))).elim
    | exact (C _ _ hd4 (by assumption) (by assumption)).elim
    | exact (E1 _ hd4 (by assumption)).elim
    | exact (E2 _ hd4 (by assumption)).elim
    | exact (E3 _ _ hd4 (by assumption) (by assumption) (by assumption)).elim
    | exact (E3 _ _ hd4 (by assumption) (by assumption) (Ne.symm (by assumption))).elim
    | exact (C _ _ hd5 (by assumption) (by assumption)).elim
    | exact (E1 _ hd5 (by assumption)).elim
    | exact (E2 _ hd5 (by assumption)).elim
    | exact (E3 _ _ hd5 (by assumption) (by assumption) (by assumption)).elim
    | exact (E3 _ _ hd5 (by assumption) (by assumption) (Ne.symm (by assumption))).elim
    | exact (C _ _ hd6 (by assumption) (by assumption)).elim
    | exact (E1 _ hd6 (by assumption)).elim
    | exact (E2 _ hd6 (by assumption)).elim
    | exact (E3 _ _ hd6 (by assumption) (by assumption) (by assumption)).elim
    | exact (E3 _ _ hd6 (by assumption) (by assumption) (Ne.symm (by assumption))).elim
    | exact (C _ _ hd7 (by assumption) (by assumption)).elim
    | exact (E1 _ hd7 (by assumption)).elim
    | exact (E2 _ hd7 (by assumption)).elim
    | exact (E3 _ _ hd7 (by assumption) (by assumption) (by assumption)).elim
    | exact (E3 _ _ hd7 (by assumption) (by assumption) (Ne.symm (by assumption))).elim
    | exact (C _ _ hd8 (by assumption) (by assumption)).elim
    | exact (E1 _ hd8 (by assumption)).elim
    | exact (E2 _ hd8 (by assumption)).elim
    | exact (E3 _ _ hd8 (by assumption) (by assumption) (by assumption)).elim
    | exact (E3 _ _ hd8 (by assumption) (by assumption) (Ne.symm (by assumption))).elim

private theorem E1088.rainbow_insert_insert {d : ℕ} (S : Finset (ℝ^d)) (b x : ℝ^d)
    (hbS : E1088.Rainbow (Insert.insert b S)) (hxS : E1088.Rainbow (Insert.insert x S))
    (hcross : ∀ s ∈ S, ∀ s' ∈ S, Dist.dist x s ≠ Dist.dist b s')
    (h1 : ∀ s ∈ S, Dist.dist x b ≠ Dist.dist b s) (h2 : ∀ s ∈ S, Dist.dist x b ≠ Dist.dist x s)
    (h3 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → Dist.dist x b ≠ Dist.dist s s') :
    E1088.Rainbow (Insert.insert x (Insert.insert b S)) :=
  E1088.rainbowF_insert_insert Dist.dist dist_comm S b x hbS hxS hcross h1 h2 h3

private def E1088.Config {d : ℕ} (X S W : Finset (ℝ^d)) (j : ℕ) (σ : ℝ) : Prop :=
  (S ⊆ X) ∧
  (E1088.Rainbow S) ∧
  (S.card = j) ∧
  (W ⊆ X) ∧
  (Disjoint W S) ∧
  (∀ x ∈ W, E1088.Rainbow (Insert.insert x S)) ∧
  (∀ s ∈ S, ∀ t : ℝ, 0 < t → ((W.filter fun x => Dist.dist x s = t).card : ℝ) < σ)

private theorem E1088.Config.subX {d : ℕ} {X S W : Finset (ℝ^d)} {j : ℕ} {σ : ℝ} (self : E1088.Config X S W j σ) :
    S ⊆ X := self.1

private theorem E1088.Config.rainbow {d : ℕ} {X S W : Finset (ℝ^d)} {j : ℕ} {σ : ℝ} (self : E1088.Config X S W j σ) :
    E1088.Rainbow S := self.2.1

private theorem E1088.Config.card {d : ℕ} {X S W : Finset (ℝ^d)} {j : ℕ} {σ : ℝ} (self : E1088.Config X S W j σ) :
    S.card = j := self.2.2.1

private theorem E1088.Config.subW {d : ℕ} {X S W : Finset (ℝ^d)} {j : ℕ} {σ : ℝ} (self : E1088.Config X S W j σ) :
    W ⊆ X := self.2.2.2.1

private theorem E1088.Config.disj {d : ℕ} {X S W : Finset (ℝ^d)} {j : ℕ} {σ : ℝ} (self : E1088.Config X S W j σ) :
    Disjoint W S := self.2.2.2.2.1

private theorem E1088.Config.ext {d : ℕ} {X S W : Finset (ℝ^d)} {j : ℕ} {σ : ℝ} (self : E1088.Config X S W j σ) :
    ∀ x ∈ W, E1088.Rainbow (Insert.insert x S) := self.2.2.2.2.2.1

private theorem E1088.Config.cap {d : ℕ} {X S W : Finset (ℝ^d)} {j : ℕ} {σ : ℝ} (self : E1088.Config X S W j σ) :
    ∀ s ∈ S, ∀ t : ℝ, 0 < t → ((W.filter fun x => Dist.dist x s = t).card : ℝ) < σ := self.2.2.2.2.2.2

private noncomputable def E1088.Rb {d : ℕ} (S : Finset (ℝ^d)) (b : ℝ^d) : Finset ℝ := E1088.dists S ∪ S.image (Dist.dist b)

private noncomputable def E1088.Big {d : ℕ} (S W : Finset (ℝ^d)) (b : ℝ^d) (τ : ℝ) : Finset ℝ :=
  ((W.erase b).image fun x => Dist.dist x b).filter fun l =>
    l ∉ E1088.Rb S b ∧ τ ≤ ((W.filter fun x => Dist.dist x b = l).card : ℝ)

private noncomputable def E1088.ClaimAt {d : ℕ} (X : Finset (ℝ^d)) (j : ℕ) (Γ σmin : ℝ) : Prop :=
  ∀ S W : Finset (ℝ^d), ∀ σ : ℝ, E1088.Config X S W j σ → σmin ≤ σ → (W.card : ℝ) ≤ Γ * σ

private theorem E1088.mem_dists {d : ℕ} {A : Finset (ℝ^d)} {a a' : ℝ^d} (ha : a ∈ A) (ha' : a' ∈ A) (h : a ≠ a') :
    Dist.dist a a' ∈ E1088.dists A :=
  Finset.mem_image.2 ⟨(a, a'), Finset.mem_offDiag.2 ⟨ha, ha', h⟩, rfl⟩

private theorem E1088.pos_of_mem_dists {d : ℕ} {A : Finset (ℝ^d)} {t : ℝ} (h : t ∈ E1088.dists A) : 0 < t := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
  exact dist_pos.2 (Finset.mem_offDiag.1 hp).2.2

private theorem E1088.sq_ne_of_ne {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≠ b ^ 2) : a ≠ b := by
  rintro rfl; exact h rfl

private theorem E1088.ne_of_sq_sub_ne {a b : ℝ} (h : a ^ 2 - b ^ 2 ≠ 0) : a ≠ b := by
  rintro rfl; simp at h

private theorem E1088.lemma_1_2 {d : ℕ} (X : Finset (ℝ^d)) (D : ℕ) (hD : E1088.affDim X ≤ D) (r K : ℕ) (Γ σmin σ τ : ℝ)
    (hclaim : E1088.ClaimAt X (r + 1) Γ σmin) (S W : Finset (ℝ^d)) (hc : E1088.Config X S W r σ)
    (hΓ : 0 ≤ Γ) (hσpos : 0 < σ) (hσ : σmin ≤ σ) (hτ : σ ≤ τ) (hbig : ∀ b ∈ W, (E1088.Big S W b τ).card ≤ K) :
    (W.card : ℝ) ≤ (((D + 2) ^ (K + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) *
      (Γ * τ + r ^ 2 * σ + 1) := by
  classical
  let J := Fin K ⊕ (S ⊕ (S ⊕ E1088.dists S))
  have hJ : Fintype.card J = K + 2 * r + (E1088.dists S).card := by
    simp only [J, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hc.card]; ring
  let lam : ℝ^d → Fin K → ℝ := fun b i =>
    if h : (i : ℕ) < (E1088.Big S W b τ).card then ((E1088.Big S W b τ).equivFin.symm ⟨i, h⟩ : ℝ) else 0
  let f : J → ℝ^d → ℝ := fun k b => match k with
    | Sum.inl i => if (i : ℕ) < (E1088.Big S W b τ).card then lam b i ^ 2 else -1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl s)) => Dist.dist b s ^ 2
    | Sum.inr (Sum.inr (Sum.inr δ)) => (δ : ℝ) ^ 2
  let g : J → ℝ^d → ℝ := fun k y => match k with
    | Sum.inr (Sum.inl s) => ‖y - s‖ ^ 2
    | _ => 0
  let F : ℝ^d → ℝ^d → ℝ := fun b y => ∏ k : J, (‖b - y‖ ^ 2 - f k b - g k y)
  have hlam_mem : ∀ b (i : Fin K) (h : (i : ℕ) < (E1088.Big S W b τ).card), lam b i ∈ E1088.Big S W b τ := by
    intro b i h; simp only [lam, dif_pos h]; exact Finset.coe_mem _
  have hlam_surj : ∀ b ∈ W, ∀ l ∈ E1088.Big S W b τ, ∃ i : Fin K, (i : ℕ) < (E1088.Big S W b τ).card ∧
      lam b i = l := by
    intro b hb l hl
    set j := (E1088.Big S W b τ).equivFin ⟨l, hl⟩
    refine ⟨⟨j, lt_of_lt_of_le j.2 (hbig b hb)⟩, j.2, ?_⟩
    simp only [lam, dif_pos j.2]
    simp [j]
  have hBig_pos : ∀ b l, l ∈ E1088.Big S W b τ → 0 < l := by
    intro b l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
    exact dist_pos.2 (Finset.ne_of_mem_erase hx)
  have hWS : ∀ x ∈ W, x ∉ S := fun x hx hxS => Finset.disjoint_left.1 hc.disj hx hxS
  have hWX : ∀ x ∈ W, x ∈ X := fun x hx => hc.subW hx
  set Δ := ⌊Γ * τ + r ^ 2 * σ⌋₊ with hΔ
  have hrank : E1088.rankOn F W W ≤ (D + 2) ^ (K + 2 * r + (E1088.dists S).card) := by
    unfold E1088.rankOn
    have h1 := E1088.rank_finset_prod_le (Finset.univ : Finset J) (fun k => Matrix.of fun (i : W) (j : W) =>
      ‖(i : ℝ^d) - j‖ ^ 2 - f k i - g k j)
    refine h1.trans ?_
    calc ∏ k ∈ (Finset.univ : Finset J), (Matrix.of fun (i : W) (j : W) =>
          ‖(i : ℝ^d) - j‖ ^ 2 - f k i - g k j).rank
        ≤ ∏ _k ∈ (Finset.univ : Finset J), (D + 2) := Finset.prod_le_prod' fun k _ =>
          E1088.rank_sqdist_le_affine X D hD (fun i : W => (i : ℝ^d)) (fun j : W => (j : ℝ^d))
            (fun i => hWX _ i.2) (fun j => hWX _ j.2) _ _
      _ = (D + 2) ^ (K + 2 * r + (E1088.dists S).card) := by
          rw [Finset.prod_const, Finset.card_univ, hJ]
  have hdiag : ∀ b ∈ W, F b b ≠ 0 := by
    intro b hb
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub]
    rcases k with i | s | s | δ
    · simp only [f, g]
      split_ifs with h
      · have := hBig_pos b _ (hlam_mem b i h)
        intro h0; nlinarith
      · norm_num
    · simp only [f, g, neg_zero, zero_sub, neg_ne_zero]
      have : b ≠ (s : ℝ^d) := fun e => hWS b hb (e ▸ s.2)
      have := norm_pos_iff.2 (sub_ne_zero.2 this)
      positivity
    · simp only [f, g, sub_zero, neg_ne_zero]
      have : b ≠ (s : ℝ^d) := fun e => hWS b hb (e ▸ s.2)
      have := dist_pos.2 this; positivity
    · simp only [f, g, sub_zero, neg_ne_zero]
      have := E1088.pos_of_mem_dists δ.2; positivity
  have hsurv : ∀ b ∈ W, (Finset.card (W.filter fun x => x ≠ b ∧ F b x ≠ 0)) ≤ Δ := by
    intro b hb
    set Sv := W.filter fun x => x ≠ b ∧ F b x ≠ 0
    set Cls := (S ×ˢ S).biUnion fun q => W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2
    set W' := (W.erase b).filter fun x =>
      E1088.Rainbow (Insert.insert x (Insert.insert b S)) ∧ Dist.dist x b ∉ E1088.Big S W b τ
    have hsub : Sv ⊆ Cls ∪ W' := by
      intro x hx
      obtain ⟨hxW, hxb, hF⟩ := Finset.mem_filter.1 hx
      have hfac : ∀ k : J, ‖b - x‖ ^ 2 - f k b - g k x ≠ 0 := fun k =>
        Finset.prod_ne_zero_iff.1 hF k (Finset.mem_univ _)
      have hbx : ‖b - x‖ = Dist.dist x b := by rw [← dist_eq_norm, dist_comm]
      by_cases hcl : x ∈ Cls
      · exact Finset.mem_union_left _ hcl
      refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hxb, hxW⟩, ?_, ?_⟩)
      · refine E1088.rainbow_insert_insert S b x (hc.ext b hb) (hc.ext x hxW) ?_ ?_ ?_ ?_
        · intro s hs s' hs' h
          exact hcl (Finset.mem_biUnion.2 ⟨(s, s'), Finset.mem_product.2 ⟨hs, hs'⟩, Finset.mem_filter.2 ⟨hxW, h⟩⟩)
        · intro s hs h
          have := hfac (Sum.inr (Sum.inr (Sum.inl ⟨s, hs⟩)))
          simp only [f, g, sub_zero] at this
          rw [hbx] at this
          exact E1088.ne_of_sq_sub_ne this h
        · intro s hs h
          have := hfac (Sum.inr (Sum.inl ⟨s, hs⟩))
          simp only [f, g, sub_zero] at this
          rw [hbx, ← dist_eq_norm] at this
          exact E1088.ne_of_sq_sub_ne this h
        · intro s hs s' hs' hne h
          have := hfac (Sum.inr (Sum.inr (Sum.inr ⟨Dist.dist s s', E1088.mem_dists hs hs' hne⟩)))
          simp only [f, g, sub_zero] at this
          rw [hbx] at this
          exact E1088.ne_of_sq_sub_ne this h
      · intro hl
        obtain ⟨i, hi, hli⟩ := hlam_surj b hb _ hl
        have := hfac (Sum.inl i)
        simp only [f, g, sub_zero, if_pos hi] at this
        rw [hbx, hli] at this
        exact this (by ring)
    have hCls : ((Finset.card Cls) : ℝ) ≤ r ^ 2 * σ := by
      have h1 : (Finset.card Cls) ≤ ∑ q ∈ S ×ˢ S, (Finset.card (W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2)) :=
        Finset.card_biUnion_le
      have h2 : ∀ q ∈ S ×ˢ S, ((W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2).card : ℝ) ≤ σ := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
        have hpos : 0 < Dist.dist b q.2 := dist_pos.2 fun e => hWS b hb (e ▸ hq2)
        exact (hc.cap q.1 hq1 _ hpos).le
      calc ((Finset.card Cls) : ℝ) ≤ ∑ q ∈ S ×ˢ S, ((W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ _q ∈ S ×ˢ S, σ := Finset.sum_le_sum h2
        _ = r ^ 2 * σ := by rw [Finset.sum_const, Finset.card_product, hc.card, nsmul_eq_mul]; push_cast; ring
    have hconf' : E1088.Config X (Insert.insert b S) W' (r + 1) τ := by
      refine ⟨Finset.insert_subset (hWX b hb) hc.subX, hc.ext b hb, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (hWS b hb), hc.card]
      · exact (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans hc.subW)
      · rw [Finset.disjoint_left]
        intro x hx hxi
        obtain ⟨hxe, -⟩ := Finset.mem_filter.1 hx
        rcases Finset.mem_insert.1 hxi with rfl | hxS
        · exact (Finset.mem_erase.1 hxe).1 rfl
        · exact hWS x (Finset.mem_erase.1 hxe).2 hxS
      · intro x hx; exact (Finset.mem_filter.1 hx).2.1
      · intro s hs t ht
        have hsubW : W' ⊆ W := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        rcases Finset.mem_insert.1 hs with rfl | hsS
        ·
          by_cases hne : (W'.filter fun x => Dist.dist x s = t).Nonempty
          · obtain ⟨x0, hx0⟩ := hne
            obtain ⟨hx0W', hx0t⟩ := Finset.mem_filter.1 hx0
            obtain ⟨hx0e, hrb, hnb⟩ := Finset.mem_filter.1 hx0W'
            have hx0W := (Finset.mem_erase.1 hx0e).2
            have hx0b := (Finset.mem_erase.1 hx0e).1
            have himg : t ∈ (W.erase s).image fun x => Dist.dist x s :=
              Finset.mem_image.2 ⟨x0, hx0e, hx0t⟩
            have hnotR : t ∉ E1088.Rb S s := by
              intro hR
              rcases Finset.mem_union.1 hR with hR | hR
              · obtain ⟨q, hq, hqt⟩ := Finset.mem_image.1 hR
                obtain ⟨hq1, hq2, hq12⟩ := Finset.mem_offDiag.1 hq
                have := hrb x0 (Finset.mem_insert_self _ _) s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  q.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq1)) q.2
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq2)) hx0b hq12 (by rw [hx0t, hqt])
                rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
                · exact hWS x0 hx0W (h1 ▸ hq1)
                · exact hWS x0 hx0W (h1 ▸ hq2)
              · obtain ⟨q, hq, hqt⟩ := Finset.mem_image.1 hR
                have hsq : s ≠ q := fun e => hWS s hb (e ▸ hq)
                have := hrb x0 (Finset.mem_insert_self _ _) s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) q
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)) hx0b hsq (by rw [hx0t, hqt])
                rcases this with ⟨h1, -⟩ | ⟨h1, h2⟩
                · exact hx0b h1
                · exact hWS x0 hx0W (h1 ▸ hq)
            have hlt : ((W.filter fun x => Dist.dist x s = t).card : ℝ) < τ := by
              by_contra hge
              push Not at hge
              exact hnb (by rw [hx0t]; exact Finset.mem_filter.2 ⟨himg, hnotR, hge⟩)
            calc ((W'.filter fun x => Dist.dist x s = t).card : ℝ)
                ≤ ((W.filter fun x => Dist.dist x s = t).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubW)
              _ < τ := hlt
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne, Finset.card_empty, Nat.cast_zero]; linarith
        · calc ((W'.filter fun x => Dist.dist x s = t).card : ℝ)
              ≤ ((W.filter fun x => Dist.dist x s = t).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubW)
            _ < σ := hc.cap s hsS t ht
            _ ≤ τ := hτ
    have hW' : ((Finset.card W') : ℝ) ≤ Γ * τ := hclaim _ _ τ hconf' (hσ.trans hτ)
    have : ((Finset.card Sv) : ℝ) ≤ Γ * τ + r ^ 2 * σ := by
      have h1 : (Finset.card Sv) ≤ (Finset.card Cls) + (Finset.card W') := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have : ((Finset.card Sv) : ℝ) ≤ (Finset.card Cls) + (Finset.card W') := by exact_mod_cast h1
      linarith
    exact Nat.le_floor this
  have hkill := E1088.kill_bound W F _ Δ hrank hdiag hsurv
  have hτpos : 0 < τ := lt_of_lt_of_le hσpos hτ
  have hΔle : (Δ : ℝ) ≤ Γ * τ + r ^ 2 * σ := Nat.floor_le (by positivity)
  have : (W.card : ℝ) ≤ (((D + 2) ^ (K + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) * ((Δ : ℝ) + 1) := by
    exact_mod_cast hkill
  calc (W.card : ℝ) ≤ (((D + 2) ^ (K + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) * ((Δ : ℝ) + 1) := this
    _ ≤ _ := by gcongr

private theorem E1088.affDim_add_le_of_ortho {d : ℕ} [DecidableEq (ℝ^d)] (R C : Finset (ℝ^d))
    (h : ∀ x ∈ R, ∀ x' ∈ R, ∀ w ∈ C, ∀ w' ∈ C, Inner.inner ℝ (x - x') (w - w') = 0) :
    E1088.affDim R + E1088.affDim C ≤ E1088.affDim (R ∪ C) := by
  unfold E1088.affDim
  set U := vectorSpan ℝ (R : Set (ℝ^d))
  set W := vectorSpan ℝ (C : Set (ℝ^d))
  have hUW : U ⟂ W := by
    simp only [U, W, vectorSpan_def]
    rw [Submodule.isOrtho_span]
    rintro u ⟨x, hx, x', hx', rfl⟩ v ⟨w, hw, w', hw', rfl⟩
    exact h x hx x' hx' w hw w' hw'
  have hdisj : U ⊓ W = ⊥ := hUW.disjoint.eq_bot
  have hsup : U ⊔ W ≤ vectorSpan ℝ ((R ∪ C : Finset (ℝ^d)) : Set (ℝ^d)) := by
    apply sup_le
    · exact vectorSpan_mono ℝ (by simp)
    · exact vectorSpan_mono ℝ (by simp)
  have := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hdisj, finrank_bot, add_zero] at this
  rw [← this]
  exact Submodule.finrank_mono hsup

private theorem E1088.min_affDim_le_of_ortho {d : ℕ} [DecidableEq (ℝ^d)] (R C : Finset (ℝ^d)) (D : ℕ)
    (hD : E1088.affDim (R ∪ C) ≤ D)
    (h : ∀ x ∈ R, ∀ x' ∈ R, ∀ w ∈ C, ∀ w' ∈ C, Inner.inner ℝ (x - x') (w - w') = 0) :
    Min.min (E1088.affDim R) (E1088.affDim C) ≤ D / 2 := by
  have := E1088.affDim_add_le_of_ortho R C h
  omega

private theorem E1088.ortho_of_equidistant {d : ℕ} (R C : Finset (ℝ^d)) (ρ : ℝ^d → ℝ)
    (h : ∀ x ∈ R, ∀ w ∈ C, ‖x - w‖ = ρ w) :
    ∀ x ∈ R, ∀ x' ∈ R, ∀ w ∈ C, ∀ w' ∈ C, Inner.inner ℝ (x - x') (w - w') = 0 := by
  intro x hx x' hx' w hw w' hw'
  have e1 : ‖x - w‖ ^ 2 = ‖x' - w‖ ^ 2 := by rw [h x hx w hw, h x' hx' w hw]
  have e2 : ‖x - w'‖ ^ 2 = ‖x' - w'‖ ^ 2 := by rw [h x hx w' hw', h x' hx' w' hw']
  rw [norm_sub_sq_real, norm_sub_sq_real] at e1 e2
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

private theorem E1088.ortho_of_bisector {d : ℕ} (R C : Finset (ℝ^d)) (p : ℝ^d)
    (h : ∀ x ∈ R, ∀ w ∈ C, ‖x - p‖ = ‖x - w‖) :
    ∀ x ∈ R, ∀ x' ∈ R, ∀ w ∈ C, ∀ w' ∈ C, Inner.inner ℝ (x - x') (w - w') = 0 := by
  intro x hx x' hx' w hw w' hw'
  have e : ∀ z ∈ R, ∀ v ∈ C, 2 * Inner.inner ℝ z (v - p) = ‖v‖ ^ 2 - ‖p‖ ^ 2 := by
    intro z hz v hv
    have := congrArg (· ^ 2) (h z hz v hv)
    rw [norm_sub_sq_real, norm_sub_sq_real] at this
    rw [inner_sub_right]; linarith
  have a1 := e x hx w hw
  have a2 := e x' hx' w hw
  have a3 := e x hx w' hw'
  have a4 := e x' hx' w' hw'
  rw [inner_sub_right] at a1 a2 a3 a4
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

private theorem E1088.round_core {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] (M N : α → β → ℝ) (τ : ι → E1088.TF α β) (A : Finset ι) (X : Finset α)
    (Y : Finset β) (r R' : ℕ) (K : ℝ) (hr : E1088.rankOn M X Y ≤ r) (hN : E1088.rankOn N X Y ≤ r + 2)
    (hR' : (r + 1) ^ (Finset.card A) ≤ R') (hR1 : 1 ≤ R')
    (hbd : ∀ x ∈ X, ∀ w ∈ Y, 1 / 2 ≤ |N x w| ∧ |N x w| ≤ K)
    (hposA : ∀ x ∈ X, ∀ w ∈ Y, 0 < N x w → ∃ t ∈ A, M x w = (τ t).eval x w)
    (hnegA : ∀ x ∈ X, ∀ w ∈ Y, N x w < 0 → ∀ t ∈ A, M x w ≠ (τ t).eval x w)
    (hmaj : (Finset.card X) * (Finset.card Y) ≤ 2 * (Finset.card ((X ×ˢ Y).filter fun p => 0 < N p.1 p.2))) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y,
      ((Finset.card X) : ℝ) ≤ 64 * R' * 4 ^ E1088.roundsT K (1 / (16 * R')) (r + 2) * (Finset.card X') ∧
      ((Finset.card Y) : ℝ) ≤ 64 * R' * 4 ^ E1088.roundsT K (1 / (16 * R')) (r + 2) * (Finset.card Y') ∧
      E1088.Covers M τ A X' Y' := by
  classical
  set δ : ℝ := 1 / (16 * R') with hδ
  have hR'pos : (0 : ℝ) < R' := by exact_mod_cast hR1
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ R' := by exact_mod_cast hR1
    linarith
  have hpos : δ * ((Finset.card X) * (Finset.card Y)) ≤ (Finset.card ((X ×ˢ Y).filter fun p => 0 < N p.1 p.2)) := by
    have h1 : (((Finset.card X) * (Finset.card Y) : ℕ) : ℝ) ≤ 2 * (Finset.card ((X ×ˢ Y).filter fun p => 0 < N p.1 p.2)) := by
      exact_mod_cast hmaj
    have h2 : (0 : ℝ) ≤ (Finset.card X) * (Finset.card Y) := by positivity
    push_cast at h1
    nlinarith
  obtain ⟨X1, hX1, Y1, hY1, c1, c2, hneg⟩ := E1088.lemmaR N X Y (r + 2) K δ hN hbd hδ0 hδ1 hpos
  set T := E1088.roundsT K δ (r + 2)
  set H : α → β → ℝ := fun x w => ∏ t ∈ A, (M x w - (τ t).eval x w) with hH
  have hHrank : E1088.rankOn H X1 Y1 ≤ R' :=
    (E1088.rankOn_prod_sub M τ A X1 Y1 r ((E1088.rankOn_mono M hX1 hY1).trans hr)).trans hR'
  have hsupp : E1088.supp H X1 Y1 ⊆ (X1 ×ˢ Y1).filter fun p => N p.1 p.2 < 0 := by
    intro p hp
    obtain ⟨hpXY, hHp⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpx, hpy⟩ := Finset.mem_product.1 hpXY
    refine Finset.mem_filter.2 ⟨hpXY, ?_⟩
    have hb := hbd p.1 (hX1 hpx) p.2 (hY1 hpy)
    rcases lt_trichotomy (N p.1 p.2) 0 with h | h | h
    · exact h
    · rw [h] at hb; norm_num at hb
    · obtain ⟨t, ht, hM⟩ := hposA p.1 (hX1 hpx) p.2 (hY1 hpy) h
      exact absurd (Finset.prod_eq_zero ht (by rw [hM]; ring)) hHp
  have hsuppc : 16 * R' * (Finset.card (E1088.supp H X1 Y1)) ≤ (Finset.card X1) * (Finset.card Y1) := by
    have h1 : ((Finset.card (E1088.supp H X1 Y1)) : ℝ) ≤ δ * ((Finset.card X1) * (Finset.card Y1)) :=
      (by exact_mod_cast Finset.card_le_card hsupp : ((Finset.card (supp H X1 Y1)) : ℝ) ≤ _).trans hneg
    have h2 : ((16 * R' * (Finset.card (E1088.supp H X1 Y1)) : ℕ) : ℝ) ≤ (((Finset.card X1) * (Finset.card Y1) : ℕ) : ℝ) := by
      push_cast
      rw [hδ] at h1
      have : (16 * R' : ℝ) * (1 / (16 * R') * ((Finset.card X1) * (Finset.card Y1))) = (Finset.card X1) * (Finset.card Y1) := by
        field_simp
      nlinarith
    exact_mod_cast h2
  obtain ⟨X2, hX2, Y2, hY2, d1, d2, hzero⟩ := E1088.cleaning H X1 Y1 R' hR1 hHrank hsuppc
  refine ⟨X2, hX2.trans hX1, Y2, hY2.trans hY1, ?_, ?_, ?_⟩
  · have e1 : ((Finset.card X1) : ℝ) ≤ 2 * (Finset.card X2) := by exact_mod_cast d1
    have e2 : (16 * R' : ℝ) * δ = 1 := by rw [hδ]; field_simp
    have h4 : (0 : ℝ) ≤ 4 ^ T := by positivity
    calc ((Finset.card X) : ℝ) = 16 * R' * 2 * (δ / 2 * (Finset.card X)) := by
          rw [show (16 * R' * 2 : ℝ) * (δ / 2 * (Finset.card X)) = (16 * R' * δ) * (Finset.card X) by ring, e2, one_mul]
      _ ≤ 16 * R' * 2 * (4 ^ T * (Finset.card X1)) := by gcongr
      _ ≤ 16 * R' * 2 * (4 ^ T * (2 * (Finset.card X2))) := by gcongr
      _ ≤ 64 * R' * 4 ^ T * (Finset.card X2) := by nlinarith
  · have e1 : ((Finset.card Y1) : ℝ) ≤ 2 * (Finset.card Y2) := by exact_mod_cast d2
    have e2 : (16 * R' : ℝ) * δ = 1 := by rw [hδ]; field_simp
    have h4 : (0 : ℝ) ≤ 4 ^ T := by positivity
    calc ((Finset.card Y) : ℝ) = 16 * R' * 2 * (δ / 2 * (Finset.card Y)) := by
          rw [show (16 * R' * 2 : ℝ) * (δ / 2 * (Finset.card Y)) = (16 * R' * δ) * (Finset.card Y) by ring, e2, one_mul]
      _ ≤ 16 * R' * 2 * (4 ^ T * (Finset.card Y1)) := by gcongr
      _ ≤ 16 * R' * 2 * (4 ^ T * (2 * (Finset.card Y2))) := by gcongr
      _ ≤ 64 * R' * 4 ^ T * (Finset.card Y2) := by nlinarith
  · intro x hx w hw
    have := hzero x hx w hw
    obtain ⟨t, ht, h0⟩ := Finset.prod_eq_zero_iff.1 this
    exact ⟨t, ht, by linarith⟩

private theorem E1088.CutData.mono_K {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] {τ : ι → E1088.TF α β} {S : Finset ι} {K K' : ℝ} {X : Finset α}
    {Y : Finset β} (hK : K ≤ K') (h : E1088.CutData τ S K X Y) : E1088.CutData τ S K' X Y := by
  obtain ⟨Lo, Hi, h1, h2, h3, h4, φ, θ, qr, qc, hqr, hqc, hb⟩ := h
  refine ⟨Lo, Hi, h1, h2, h3, h4, φ, θ, qr, qc, hqr, hqc, fun x hx w hw => ?_⟩
  have hσ := mul_pos (hqr x hx) (hqc w hw)
  obtain ⟨hL, hH⟩ := hb x hx w hw
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨a, b⟩ := hL t ht; exact ⟨by nlinarith, b⟩
  · obtain ⟨a, b⟩ := hH t ht; exact ⟨a, by nlinarith⟩

private noncomputable def E1088.margK (k : ℕ) : ℝ := 32 * k * 16 ^ k

private noncomputable def E1088.roundCost (k r : ℕ) : ℝ :=
  16 ^ (k * k) * 4 ^ k *
    (64 * ((r + 1) ^ k : ℕ) * 4 ^ E1088.roundsT (E1088.margK k) (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2))

private theorem E1088.one_le_roundCost (k r : ℕ) : 1 ≤ E1088.roundCost k r := by
  unfold E1088.roundCost
  have h1 : (1 : ℝ) ≤ 16 ^ (k * k) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ ((r + 1) ^ k : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have h4 : (1 : ℝ) ≤ 4 ^ E1088.roundsT (E1088.margK k) (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) :=
    one_le_pow₀ (by norm_num)
  have h5 : (1 : ℝ) ≤ 64 * ((r + 1) ^ k : ℕ) * 4 ^ E1088.roundsT (E1088.margK k)
      (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) := by nlinarith
  nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]

private theorem E1088.lr_round {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] (M : α → β → ℝ) (τ : ι → E1088.TF α β) (S : Finset ι) (X : Finset α) (Y : Finset β)
    (k r : ℕ) (hX : X.Nonempty) (hY : Y.Nonempty) (hr : E1088.rankOn M X Y ≤ r)
    (hcov : E1088.Covers M τ S X Y) (hS : 2 ≤ (Finset.card S)) (hSk : (Finset.card S) ≤ k) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, ((Finset.card X) : ℝ) ≤ E1088.roundCost k r * (Finset.card X') ∧ ((Finset.card Y) : ℝ) ≤ E1088.roundCost k r * (Finset.card Y') ∧
      ∃ S' ⊆ S, (Finset.card S') < (Finset.card S) ∧ E1088.Covers M τ S' X' Y' := by
  classical
  obtain ⟨X1, hX1, Y1, hY1, c1, c2, S1, hS1, hcov1, hgood⟩ :=
    E1088.process_pairs M τ (S ×ˢ S) S X Y hX hY hcov
  rw [Finset.card_product] at c1 c2
  have hX1ne := E1088.nonempty_of_card_le hX c1
  have hY1ne := E1088.nonempty_of_card_le hY c2
  have hkk : (16 : ℝ) ^ ((Finset.card S) * (Finset.card S)) ≤ 16 ^ (k * k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hSk hSk)
  have c1r : ((Finset.card X) : ℝ) ≤ 16 ^ (k * k) * (Finset.card X1) := by
    have : ((Finset.card X) : ℝ) ≤ 16 ^ ((Finset.card S) * (Finset.card S)) * (Finset.card X1) := by exact_mod_cast c1
    nlinarith [(Nat.cast_nonneg (Finset.card X1) : (0 : ℝ) ≤ (Finset.card X1))]
  have c2r : ((Finset.card Y) : ℝ) ≤ 16 ^ (k * k) * (Finset.card Y1) := by
    have : ((Finset.card Y) : ℝ) ≤ 16 ^ ((Finset.card S) * (Finset.card S)) * (Finset.card Y1) := by exact_mod_cast c2
    nlinarith [(Nat.cast_nonneg (Finset.card Y1) : (0 : ℝ) ≤ (Finset.card Y1))]
  have hRC := E1088.one_le_roundCost k r
  by_cases hS1c : (Finset.card S1) ≤ 1
  · refine ⟨X1, hX1, Y1, hY1, ?_, ?_, S1, hS1, by omega, hcov1⟩
    · have : (16 : ℝ) ^ (k * k) ≤ E1088.roundCost k r := by
        unfold E1088.roundCost
        have h2 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
        have h3 : (1 : ℝ) ≤ ((r + 1) ^ k : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
        have h4 : (1 : ℝ) ≤ 4 ^ E1088.roundsT (E1088.margK k) (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) :=
          one_le_pow₀ (by norm_num)
        have h0 : (0 : ℝ) ≤ 16 ^ (k * k) := by positivity
        have h5 : (1 : ℝ) ≤ 64 * ((r + 1) ^ k : ℕ) * 4 ^ E1088.roundsT (E1088.margK k)
          (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 h0]
      nlinarith [(Nat.cast_nonneg (Finset.card X1) : (0 : ℝ) ≤ (Finset.card X1))]
    · have : (16 : ℝ) ^ (k * k) ≤ E1088.roundCost k r := by
        unfold E1088.roundCost
        have h2 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
        have h3 : (1 : ℝ) ≤ ((r + 1) ^ k : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
        have h4 : (1 : ℝ) ≤ 4 ^ E1088.roundsT (E1088.margK k) (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) :=
          one_le_pow₀ (by norm_num)
        have h0 : (0 : ℝ) ≤ 16 ^ (k * k) := by positivity
        have h5 : (1 : ℝ) ≤ 64 * ((r + 1) ^ k : ℕ) * 4 ^ E1088.roundsT (E1088.margK k)
          (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 h0]
      nlinarith [(Nat.cast_nonneg (Finset.card Y1) : (0 : ℝ) ≤ (Finset.card Y1))]
  push Not at hS1c
  have hS1k : (Finset.card S1) ≤ k := (Finset.card_le_card hS1).trans hSk
  obtain ⟨X2, hX2, Y2, hY2, d1, d2, hcut⟩ := E1088.cut_of_good τ S1 X1 Y1 hX1ne hY1ne hS1c
    (fun t ht t' ht' hne => hgood (t, t') (Finset.mem_product.2 ⟨hS1 ht, hS1 ht'⟩) ht ht' hne)
  have hKle : (32 * (Finset.card S1) * 16 ^ (Finset.card S1) : ℝ) ≤ E1088.margK k := by
    unfold E1088.margK
    have a1 : ((Finset.card S1) : ℝ) ≤ k := by exact_mod_cast hS1k
    have a2 : (16 : ℝ) ^ (Finset.card S1) ≤ 16 ^ k := pow_le_pow_right₀ (by norm_num) hS1k
    have := mul_le_mul a1 a2 (by positivity) (by positivity)
    nlinarith
  obtain ⟨Lo, Hi, hLH, hdisj, hLo, hHi, φ, θ, qr, qc, hqr, hqc, hb⟩ := hcut.mono_K hKle
  have hX2ne := E1088.nonempty_of_card_le hX1ne d1
  have hY2ne := E1088.nonempty_of_card_le hY1ne d2
  set N : α → β → ℝ := fun x w => (M x w - (φ x + θ w)) / (qr x * qc w) with hNdef
  have hNrank : E1088.rankOn N X2 Y2 ≤ r + 2 :=
    (E1088.rankOn_rescale M φ θ qr qc X2 Y2).trans
      (by have := (E1088.rankOn_mono M (hX2.trans hX1) (hY2.trans hY1)).trans hr; omega)
  have hcov2 := hcov1.mono hX2 hY2
  have hentry : ∀ x ∈ X2, ∀ w ∈ Y2, ∀ t ∈ S1, M x w = (τ t).eval x w →
      (t ∈ Lo → -E1088.margK k ≤ N x w ∧ N x w ≤ -1 / 2) ∧
      (t ∈ Hi → 1 / 2 ≤ N x w ∧ N x w ≤ E1088.margK k) := by
    intro x hx w hw t ht hM
    have hσ := mul_pos (hqr x hx) (hqc w hw)
    obtain ⟨hL, hH⟩ := hb x hx w hw
    constructor
    · intro htL
      obtain ⟨a, b⟩ := hL t htL
      rw [← hM] at a b
      simp only [hNdef]
      constructor
      · rw [le_div_iff₀ hσ]; linarith
      · rw [div_le_iff₀ hσ]; linarith
    · intro htH
      obtain ⟨a, b⟩ := hH t htH
      rw [← hM] at a b
      simp only [hNdef]
      constructor
      · rw [le_div_iff₀ hσ]; linarith
      · rw [div_le_iff₀ hσ]; linarith
  have hmem : ∀ t ∈ S1, t ∈ Lo ∨ t ∈ Hi := fun t ht => by
    rw [← hLH] at ht; exact Finset.mem_union.1 ht
  have hbd : ∀ x ∈ X2, ∀ w ∈ Y2, 1 / 2 ≤ |N x w| ∧ |N x w| ≤ E1088.margK k := by
    intro x hx w hw
    obtain ⟨t, ht, hM⟩ := hcov2 x hx w hw
    have he := hentry x hx w hw t ht hM
    rcases hmem t ht with h | h
    · obtain ⟨a, b⟩ := he.1 h
      rw [abs_of_neg (by linarith)]; constructor <;> linarith
    · obtain ⟨a, b⟩ := he.2 h
      rw [abs_of_pos (by linarith)]; constructor <;> linarith
  have hcardLH : (Finset.card Lo) + (Finset.card Hi) = (Finset.card S1) := by rw [← Finset.card_union_of_disjoint hdisj, hLH]
  have hLoc := Finset.card_pos.2 hLo
  have hHic := Finset.card_pos.2 hHi
  have hR1 : 1 ≤ (r + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have hsplit : (Finset.card ((X2 ×ˢ Y2).filter fun p => 0 < N p.1 p.2)) +
      (Finset.card ((X2 ×ˢ Y2).filter fun p => 0 < (-N p.1 p.2))) = (Finset.card X2) * (Finset.card Y2) := by
    rw [← Finset.card_product]
    have : (X2 ×ˢ Y2).filter (fun p => 0 < (-N p.1 p.2)) =
        (X2 ×ˢ Y2).filter (fun p => ¬ 0 < N p.1 p.2) := by
      refine Finset.filter_congr fun p hp => ?_
      obtain ⟨hx, hw⟩ := Finset.mem_product.1 hp
      have := hbd p.1 hx p.2 hw
      constructor
      · intro h; linarith
      · intro h
        rcases lt_or_eq_of_le (not_lt.1 h) with h' | h'
        · linarith
        · rw [h'] at this; norm_num at this
    rw [this]; exact Finset.card_filter_add_card_filter_not _
  have finish : ∀ X3 ⊆ X2, ∀ Y3 ⊆ Y2,
      ((Finset.card X2) : ℝ) ≤ 64 * ((r + 1) ^ k : ℕ) *
        4 ^ E1088.roundsT (E1088.margK k) (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) * (Finset.card X3) →
      ((Finset.card Y2) : ℝ) ≤ 64 * ((r + 1) ^ k : ℕ) *
        4 ^ E1088.roundsT (E1088.margK k) (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) * (Finset.card Y3) →
      ((Finset.card X) : ℝ) ≤ E1088.roundCost k r * (Finset.card X3) ∧ ((Finset.card Y) : ℝ) ≤ E1088.roundCost k r * (Finset.card Y3) := by
    intro X3 _ Y3 _ e1 e2
    have f1 : ((Finset.card X1) : ℝ) ≤ 4 ^ k * (Finset.card X2) := by
      have : ((Finset.card X1) : ℝ) ≤ 4 ^ (Finset.card S1) * (Finset.card X2) := by exact_mod_cast d1
      have a : (4 : ℝ) ^ (Finset.card S1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hS1k
      nlinarith [(Nat.cast_nonneg (Finset.card X2) : (0 : ℝ) ≤ (Finset.card X2))]
    have f2 : ((Finset.card Y1) : ℝ) ≤ 4 ^ k * (Finset.card Y2) := by
      have : ((Finset.card Y1) : ℝ) ≤ 4 ^ (Finset.card S1) * (Finset.card Y2) := by exact_mod_cast d2
      have a : (4 : ℝ) ^ (Finset.card S1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hS1k
      nlinarith [(Nat.cast_nonneg (Finset.card Y2) : (0 : ℝ) ≤ (Finset.card Y2))]
    have p1 : (0 : ℝ) ≤ 16 ^ (k * k) := by positivity
    have p2 : (0 : ℝ) ≤ 4 ^ k := by positivity
    constructor
    · calc ((Finset.card X) : ℝ) ≤ 16 ^ (k * k) * (Finset.card X1) := c1r
        _ ≤ 16 ^ (k * k) * (4 ^ k * (Finset.card X2)) := mul_le_mul_of_nonneg_left f1 p1
        _ ≤ 16 ^ (k * k) * (4 ^ k * (64 * ((r + 1) ^ k : ℕ) *
              4 ^ E1088.roundsT (E1088.margK k) (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) * (Finset.card X3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 p2) p1
        _ = E1088.roundCost k r * (Finset.card X3) := by unfold E1088.roundCost; ring
    · calc ((Finset.card Y) : ℝ) ≤ 16 ^ (k * k) * (Finset.card Y1) := c2r
        _ ≤ 16 ^ (k * k) * (4 ^ k * (Finset.card Y2)) := mul_le_mul_of_nonneg_left f2 p1
        _ ≤ 16 ^ (k * k) * (4 ^ k * (64 * ((r + 1) ^ k : ℕ) *
              4 ^ E1088.roundsT (E1088.margK k) (1 / (16 * ((r + 1) ^ k : ℕ))) (r + 2) * (Finset.card Y3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 p2) p1
        _ = E1088.roundCost k r * (Finset.card Y3) := by unfold E1088.roundCost; ring
  by_cases hmaj : (Finset.card X2) * (Finset.card Y2) ≤ 2 * (Finset.card ((X2 ×ˢ Y2).filter fun p => 0 < N p.1 p.2))
  ·
    have hHk : (r + 1) ^ (Finset.card Hi) ≤ (r + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨X3, hX3, Y3, hY3, e1, e2, hcov3⟩ := E1088.round_core M N τ Hi X2 Y2 r ((r + 1) ^ k)
      (E1088.margK k) ((E1088.rankOn_mono M (hX2.trans hX1) (hY2.trans hY1)).trans hr) hNrank hHk hR1 hbd
      (fun x hx w hw hN => by
        obtain ⟨t, ht, hM⟩ := hcov2 x hx w hw
        refine ⟨t, ?_, hM⟩
        rcases hmem t ht with h | h
        · have := ((hentry x hx w hw t ht hM).1 h).2; linarith
        · exact h)
      (fun x hx w hw hN t ht hM => by
        have := ((hentry x hx w hw t (hLH ▸ Finset.mem_union_right _ ht) hM).2 ht).1; linarith)
      hmaj
    obtain ⟨f1, f2⟩ := finish X3 hX3 Y3 hY3 e1 e2
    refine ⟨X3, hX3.trans (hX2.trans hX1), Y3, hY3.trans (hY2.trans hY1), f1, f2, Hi,
      (hLH ▸ Finset.subset_union_right).trans hS1, by have := Finset.card_le_card hS1; omega, hcov3⟩
  ·
    have hLk : (r + 1) ^ (Finset.card Lo) ≤ (r + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hNrank' : E1088.rankOn (fun x w => -N x w) X2 Y2 ≤ r + 2 := by
      have : (fun x w => -N x w) = fun x w =>
          (M x w - (φ x + θ w)) / ((-qr x) * qc w) := by
        funext x w; simp only [hNdef]; rw [neg_mul, div_neg]
      rw [this]
      exact (E1088.rankOn_rescale M φ θ (fun x => -qr x) qc X2 Y2).trans
        (by have := (E1088.rankOn_mono M (hX2.trans hX1) (hY2.trans hY1)).trans hr; omega)
    obtain ⟨X3, hX3, Y3, hY3, e1, e2, hcov3⟩ := E1088.round_core M (fun x w => -N x w) τ Lo X2 Y2 r
      ((r + 1) ^ k) (E1088.margK k) ((E1088.rankOn_mono M (hX2.trans hX1) (hY2.trans hY1)).trans hr)
      hNrank' hLk hR1 (fun x hx w hw => by rw [abs_neg]; exact hbd x hx w hw)
      (fun x hx w hw hN => by
        obtain ⟨t, ht, hM⟩ := hcov2 x hx w hw
        refine ⟨t, ?_, hM⟩
        rcases hmem t ht with h | h
        · exact h
        · have := ((hentry x hx w hw t ht hM).2 h).1; linarith)
      (fun x hx w hw hN t ht hM => by
        have := ((hentry x hx w hw t (hLH ▸ Finset.mem_union_left _ ht) hM).1 ht).2
        linarith)
      (by have h' := hsplit; push Not at hmaj; linarith)
    obtain ⟨f1, f2⟩ := finish X3 hX3 Y3 hY3 e1 e2
    refine ⟨X3, hX3.trans (hX2.trans hX1), Y3, hY3.trans (hY2.trans hY1), f1, f2, Lo,
      (hLH ▸ Finset.subset_union_left).trans hS1, by have := Finset.card_le_card hS1; omega, hcov3⟩

private noncomputable def E1088.LRcost : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, r => E1088.roundCost (k + 1) r * E1088.LRcost k r

private theorem E1088.one_le_LRcost (k r : ℕ) : 1 ≤ E1088.LRcost k r := by
  induction k with
  | zero => simp [E1088.LRcost]
  | succ k ih =>
    simp only [E1088.LRcost]
    have := E1088.one_le_roundCost (k + 1) r
    nlinarith

private theorem E1088.theoremLR {α : Type*} {β : Type*} {ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] (M : α → β → ℝ) (τ : ι → E1088.TF α β) (r : ℕ) :
    ∀ (k : ℕ) (S : Finset ι) (X : Finset α) (Y : Finset β), (Finset.card S) ≤ k → X.Nonempty →
      Y.Nonempty → E1088.rankOn M X Y ≤ r → E1088.Covers M τ S X Y →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ t ∈ S, ((Finset.card X) : ℝ) ≤ E1088.LRcost k r * (Finset.card X') ∧
        ((Finset.card Y) : ℝ) ≤ E1088.LRcost k r * (Finset.card Y') ∧ ∀ x ∈ X', ∀ w ∈ Y', M x w = (τ t).eval x w := by
  intro k
  induction k with
  | zero =>
    intro S X Y hS hX hY _ hcov
    obtain ⟨x, hx⟩ := hX; obtain ⟨w, hw⟩ := hY
    obtain ⟨t, ht, _⟩ := hcov x hx w hw
    have := Finset.card_pos.2 ⟨t, ht⟩; omega
  | succ k ih =>
    intro S X Y hS hX hY hr hcov
    by_cases h1 : (Finset.card S) ≤ 1
    · obtain ⟨x, hx⟩ := hX; obtain ⟨w, hw⟩ := hY
      obtain ⟨t, ht, _⟩ := hcov x hx w hw
      have hst : S = {t} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨ht, fun u hu => Finset.card_le_one.1 h1 u hu t ht⟩
      have hL := E1088.one_le_LRcost (k + 1) r
      refine ⟨X, subset_refl _, Y, subset_refl _, t, ht, ?_, ?_, fun x' hx' w' hw' => ?_⟩
      · nlinarith [(Nat.cast_nonneg (Finset.card X) : (0 : ℝ) ≤ (Finset.card X))]
      · nlinarith [(Nat.cast_nonneg (Finset.card Y) : (0 : ℝ) ≤ (Finset.card Y))]
      · obtain ⟨u, hu, hM⟩ := hcov x' hx' w' hw'
        rw [hst, Finset.mem_singleton] at hu; rw [hM, hu]
    · push Not at h1
      obtain ⟨X1, hX1, Y1, hY1, c1, c2, S1, hS1, hlt, hcov1⟩ :=
        E1088.lr_round M τ S X Y (k + 1) r hX hY hr hcov h1 hS
      have hX1ne : X1.Nonempty := by
        rw [← Finset.card_pos]; by_contra h
        have h0 : (Finset.card X1) = 0 := by omega
        have e : ((Finset.card X) : ℝ) ≤ 0 := by simpa [h0] using c1
        have e' : (0 : ℝ) < (Finset.card X) := by exact_mod_cast Finset.card_pos.2 hX
        linarith
      have hY1ne : Y1.Nonempty := by
        rw [← Finset.card_pos]; by_contra h
        have h0 : (Finset.card Y1) = 0 := by omega
        have e : ((Finset.card Y) : ℝ) ≤ 0 := by simpa [h0] using c2
        have e' : (0 : ℝ) < (Finset.card Y) := by exact_mod_cast Finset.card_pos.2 hY
        linarith
      obtain ⟨X2, hX2, Y2, hY2, t, ht, d1, d2, hM⟩ := ih S1 X1 Y1 (by omega) hX1ne hY1ne
        ((E1088.rankOn_mono M hX1 hY1).trans hr) hcov1
      have hRC := E1088.one_le_roundCost (k + 1) r
      refine ⟨X2, hX2.trans hX1, Y2, hY2.trans hY1, t, hS1 ht, ?_, ?_, hM⟩
      · simp only [E1088.LRcost]
        calc ((Finset.card X) : ℝ) ≤ E1088.roundCost (k + 1) r * (Finset.card X1) := c1
          _ ≤ E1088.roundCost (k + 1) r * (E1088.LRcost k r * (Finset.card X2)) := by gcongr
          _ = _ := by ring
      · simp only [E1088.LRcost]
        calc ((Finset.card Y) : ℝ) ≤ E1088.roundCost (k + 1) r * (Finset.card Y1) := c2
          _ ≤ E1088.roundCost (k + 1) r * (E1088.LRcost k r * (Finset.card Y2)) := by gcongr
          _ = _ := by ring

private noncomputable def E1088.Lr (r : ℕ) : ℝ := Real.sqrt (r + 2) * Real.logb 2 (r + 2)

private theorem E1088.one_le_logb (r : ℕ) : 1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have := Nat.cast_nonneg (α := ℝ) r; linarith

private theorem E1088.one_le_sqrt (r : ℕ) : 1 ≤ Real.sqrt ((r : ℝ) + 2) := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  apply Real.sqrt_le_sqrt; have := Nat.cast_nonneg (α := ℝ) r; linarith

private theorem E1088.one_le_Lr (r : ℕ) : 1 ≤ E1088.Lr r := by
  unfold E1088.Lr; have := E1088.one_le_logb r; have := E1088.one_le_sqrt r; nlinarith

private theorem E1088.logb_le_Lr (r : ℕ) : Real.logb 2 ((r : ℝ) + 2) ≤ E1088.Lr r := by
  unfold E1088.Lr; have := E1088.one_le_logb r; have := E1088.one_le_sqrt r; nlinarith

private theorem E1088.two_rpow_le {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem E1088.roundCost_le (k r : ℕ) :
    E1088.roundCost k r ≤ (2 : ℝ) ^ ((4 * k * k + 3 * k + 8 + 2 * Real.pi * E1088.margK k * (9 + 2 * k)) *
      E1088.Lr r) := by
  have hL := E1088.one_le_Lr r
  have hlog := E1088.one_le_logb r
  have hsq := E1088.one_le_sqrt r
  set R' : ℕ := (r + 1) ^ k with hR'
  set δ : ℝ := 1 / (16 * (R' : ℝ)) with hδ
  set T := E1088.roundsT (E1088.margK k) δ (r + 2) with hT
  have hR'pos : (0 : ℝ) < R' := by exact_mod_cast pow_pos (Nat.succ_pos r) k
  have hmK : 0 ≤ E1088.margK k := by unfold E1088.margK; positivity
  have hA : (16 : ℝ) ^ (k * k) * 4 ^ k * 64 = 2 ^ ((4 * k * k + 2 * k + 6 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  have hB : (R' : ℝ) ≤ 2 ^ (k * Real.logb 2 ((r : ℝ) + 2)) := by
    rw [hR']; push_cast
    rw [mul_comm (k : ℝ), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (by positivity), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hlogδ : Real.log (2 / δ ^ 2) ≤ (9 + 2 * k) * Real.logb 2 ((r : ℝ) + 2) := by
    have e : 2 / δ ^ 2 = 512 * (R' : ℝ) ^ 2 := by rw [hδ]; field_simp; ring
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h512 : Real.log 512 ≤ 9 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 512 by norm_num)
      have h2 : Real.log 512 = 9 * Real.log 2 := by
        rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; norm_num
      have h3 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    have hR'log : Real.log R' ≤ k * Real.logb 2 ((r : ℝ) + 2) := by
      have := Real.log_le_log hR'pos hB
      rw [Real.log_rpow (by norm_num)] at this
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h0 : 0 ≤ (k : ℝ) * Real.logb 2 ((r : ℝ) + 2) := by positivity
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    push_cast
    nlinarith
  have hTle : (T : ℝ) ≤ Real.pi * E1088.margK k * (9 + 2 * k) * E1088.Lr r + 1 := by
    have h1 : (T : ℝ) < Real.pi * E1088.margK k * Real.sqrt ((r + 2 : ℕ) : ℝ) *
        Real.log (2 / δ ^ 2) + 1 := Nat.ceil_lt_add_one (by
          apply mul_nonneg (by positivity)
          apply Real.log_nonneg
          rw [hδ]; rw [show 2 / (1 / (16 * (R' : ℝ))) ^ 2 = 512 * (R' : ℝ) ^ 2 by field_simp; ring]
          have : (1 : ℝ) ≤ R' := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos r)
          nlinarith)
    have h2 : Real.sqrt ((r + 2 : ℕ) : ℝ) = Real.sqrt ((r : ℝ) + 2) := by push_cast; rfl
    rw [h2] at h1
    have h3 : Real.pi * E1088.margK k * Real.sqrt ((r : ℝ) + 2) * Real.log (2 / δ ^ 2) ≤
        Real.pi * E1088.margK k * (9 + 2 * k) * E1088.Lr r := by
      unfold E1088.Lr
      have := mul_le_mul_of_nonneg_left hlogδ
        (show 0 ≤ Real.pi * E1088.margK k * Real.sqrt ((r : ℝ) + 2) by positivity)
      nlinarith
    linarith
  have hC : (4 : ℝ) ^ T ≤ 2 ^ ((2 * Real.pi * E1088.margK k * (9 + 2 * k) + 2) * E1088.Lr r) := by
    rw [show (4 : ℝ) ^ T = 2 ^ ((2 * T : ℕ) : ℝ) by
      rw [Real.rpow_natCast, pow_mul]; norm_num]
    apply E1088.two_rpow_le
    push_cast
    nlinarith
  unfold E1088.roundCost
  rw [← hR', ← hδ, ← hT]
  have e1 : (16 : ℝ) ^ (k * k) * 4 ^ k * (64 * (R' : ℝ) * 4 ^ T) =
      ((16 : ℝ) ^ (k * k) * 4 ^ k * 64) * (R' : ℝ) * 4 ^ T := by ring
  rw [e1, hA]
  have hA' : (2 : ℝ) ^ ((4 * k * k + 2 * k + 6 : ℕ) : ℝ) ≤
      2 ^ ((4 * k * k + 2 * k + 6 : ℝ) * E1088.Lr r) := by
    apply E1088.two_rpow_le; push_cast
    have : (0 : ℝ) ≤ 4 * k * k + 2 * k + 6 := by positivity
    nlinarith
  have hB' : (R' : ℝ) ≤ 2 ^ (k * E1088.Lr r) :=
    hB.trans (E1088.two_rpow_le (mul_le_mul_of_nonneg_left (E1088.logb_le_Lr r) (by positivity)))
  calc 2 ^ ((4 * k * k + 2 * k + 6 : ℕ) : ℝ) * (R' : ℝ) * 4 ^ T
      ≤ 2 ^ ((4 * k * k + 2 * k + 6 : ℝ) * E1088.Lr r) * 2 ^ (k * E1088.Lr r) *
          2 ^ ((2 * Real.pi * E1088.margK k * (9 + 2 * k) + 2) * E1088.Lr r) := by
        gcongr
    _ = 2 ^ ((4 * k * k + 2 * k + 6 : ℝ) * E1088.Lr r + k * E1088.Lr r +
          (2 * Real.pi * E1088.margK k * (9 + 2 * k) + 2) * E1088.Lr r) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    _ = _ := by congr 1; ring

private theorem E1088.LRcost_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, E1088.LRcost k r ≤ (2 : ℝ) ^ (C * E1088.Lr r) := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun r => by simp [E1088.LRcost]⟩
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    set c := (4 * (k + 1 : ℕ) * (k + 1 : ℕ) + 3 * (k + 1 : ℕ) + 8 +
      2 * Real.pi * E1088.margK (k + 1) * (9 + 2 * (k + 1 : ℕ)) : ℝ) with hc
    have hc0 : 0 ≤ c := by
      have : 0 ≤ E1088.margK (k + 1) := by unfold E1088.margK; positivity
      rw [hc]; positivity
    refine ⟨c + C, by linarith, fun r => ?_⟩
    simp only [E1088.LRcost]
    have h1 := E1088.roundCost_le (k + 1) r
    have h2 := h r
    have h0 : 0 ≤ E1088.LRcost k r := le_trans zero_le_one (E1088.one_le_LRcost k r)
    calc E1088.roundCost (k + 1) r * E1088.LRcost k r ≤ 2 ^ (c * E1088.Lr r) * 2 ^ (C * E1088.Lr r) :=
          mul_le_mul h1 h2 h0 (by positivity)
      _ = 2 ^ ((c + C) * E1088.Lr r) := by rw [← Real.rpow_add (by norm_num)]; ring_nf

private noncomputable def E1088.symDist {d : ℕ} : Sym2 (ℝ^d) → ℝ := Sym2.lift ⟨Dist.dist, dist_comm⟩

private theorem E1088.dists_eq_image {d : ℕ} (A : Finset (ℝ^d)) :
    E1088.dists A = (A.offDiag.image Sym2.mk.uncurry).image E1088.symDist := by
  rw [Finset.image_image]; rfl

private theorem E1088.card_dists_le {d : ℕ} (A : Finset (ℝ^d)) : (E1088.dists A).card ≤ (A.card).choose 2 := by
  rw [E1088.dists_eq_image, ← Sym2.card_image_offDiag]; exact Finset.card_image_le

private theorem E1088.pdd_iff_rainbow {d : ℕ} (A : Finset (ℝ^d)) :
    Erdos1088.PairwiseDistancesDistinct A ↔ E1088.Rainbow A := by
  unfold Erdos1088.PairwiseDistancesDistinct distinctDistances
  have hds : distanceSet A = E1088.dists A := rfl
  rw [hds, E1088.dists_eq_image, ← Sym2.card_image_offDiag, Finset.card_image_iff]
  constructor
  · intro hinj a ha a' ha' c hc c' hc' hne hne' hd
    have h1 : s(a, a') ∈ A.offDiag.image Sym2.mk.uncurry :=
      Finset.mem_image.2 ⟨(a, a'), Finset.mem_offDiag.2 ⟨ha, ha', hne⟩, rfl⟩
    have h2 : s(c, c') ∈ A.offDiag.image Sym2.mk.uncurry :=
      Finset.mem_image.2 ⟨(c, c'), Finset.mem_offDiag.2 ⟨hc, hc', hne'⟩, rfl⟩
    exact Sym2.eq_iff.1 (hinj h1 h2 hd)
  · intro hr z1 hz1 z2 hz2 heq
    obtain ⟨⟨a, a'⟩, hp, rfl⟩ := Finset.mem_image.1 hz1
    obtain ⟨⟨c, c'⟩, hq, rfl⟩ := Finset.mem_image.1 hz2
    obtain ⟨ha, ha', hne⟩ := Finset.mem_offDiag.1 hp
    obtain ⟨hc, hc', hne'⟩ := Finset.mem_offDiag.1 hq
    exact Sym2.eq_iff.2 (hr a ha a' ha' c hc c' hc' hne hne' heq)

private theorem E1088.rainbowFree_iff {d : ℕ} (n : ℕ) (X : Finset (ℝ^d)) :
    E1088.RainbowFree n X ↔ ∀ A ⊆ X, A.card = n → ¬ E1088.Rainbow A := by
  unfold E1088.RainbowFree Erdos1088.HasSubsetWithDistinctDistances
  constructor
  · intro h A hA hAn hr; exact h ⟨A, hA, hAn, (E1088.pdd_iff_rainbow A).2 hr⟩
  · rintro h ⟨A, hA, hAn, hp⟩; exact h A hA hAn ((E1088.pdd_iff_rainbow A).1 hp)

private theorem E1088.label_lemma {d : ℕ} (n : ℕ) (X T : Finset (ℝ^d)) (x w : ℝ^d) (hfree : E1088.RainbowFree n X)
    (hTX : T ⊆ X) (hTn : T.card + 2 = n) (hT1 : T.Nonempty) (hx : x ∈ X) (hw : w ∈ X)
    (hxT : x ∉ T) (hwT : w ∉ T) (hxr : E1088.Rainbow (Insert.insert x T)) (hwr : E1088.Rainbow (Insert.insert w T))
    (hdisj : ∀ t ∈ T, ∀ t' ∈ T, Dist.dist x t ≠ Dist.dist w t') :
    x ≠ w ∧ (Dist.dist x w ∈ E1088.dists T ∨ (∃ t ∈ T, Dist.dist x w = Dist.dist x t) ∨
      ∃ t ∈ T, Dist.dist x w = Dist.dist w t) := by
  have hxw : x ≠ w := by
    rintro rfl; obtain ⟨t, ht⟩ := hT1; exact hdisj t ht t ht rfl
  refine ⟨hxw, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h3, h2, h1⟩ := hcon
  have hR : E1088.Rainbow (Insert.insert x (Insert.insert w T)) :=
    E1088.rainbow_insert_insert T w x hwr hxr (fun s hs s' hs' => hdisj s hs s' hs')
      (fun s hs => h1 s hs) (fun s hs => h2 s hs)
      (fun s hs s' hs' hne h => h3 (h ▸ E1088.mem_dists hs hs' hne))
  have hcard : (Insert.insert x (Insert.insert w T)).card = n := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hwT]
    · omega
    · simp [hxw, hxT]
  exact (E1088.rainbowFree_iff n X).1 hfree _ (Finset.insert_subset hx (Finset.insert_subset hw hTX)) hcard hR

private theorem E1088.affDim_mono {d : ℕ} {A B : Finset (ℝ^d)} (h : A ⊆ B) : E1088.affDim A ≤ E1088.affDim B := by
  unfold E1088.affDim
  exact Submodule.finrank_mono (vectorSpan_mono ℝ (by exact_mod_cast h))

private noncomputable def E1088.kG (n : ℕ) : ℕ := (n - 2).choose 2 + 2 * (n - 2)

private theorem E1088.one_le_LRcost' (k r : ℕ) : (0 : ℝ) ≤ E1088.LRcost k r := le_trans zero_le_one (E1088.one_le_LRcost k r)

private theorem E1088.G1_bip {d : ℕ} (n D h : ℕ) (X T P Q : Finset (ℝ^d)) (hfree : E1088.RainbowFree n X)
    (hD : E1088.affDim X ≤ D) (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h)
    (hTX : T ⊆ X) (hTn : T.card + 2 = n) (hT1 : T.Nonempty)
    (hP : P ⊆ X) (hQ : Q ⊆ X) (hPg : ∀ x ∈ P, x ∉ T ∧ E1088.Rainbow (Insert.insert x T))
    (hQg : ∀ w ∈ Q, w ∉ T ∧ E1088.Rainbow (Insert.insert w T))
    (hdisj : ∀ x ∈ P, ∀ w ∈ Q, ∀ t ∈ T, ∀ t' ∈ T, Dist.dist x t ≠ Dist.dist w t') :
    (Min.min P.card Q.card : ℝ) ≤ E1088.LRcost (E1088.kG n) (D + 2) * h := by
  classical
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · simp only [hPe, Finset.card_empty, CharP.cast_eq_zero]
    exact (min_le_left _ _).trans (mul_nonneg (E1088.one_le_LRcost' _ _) (Nat.cast_nonneg _))
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · simp only [hQe, Finset.card_empty, CharP.cast_eq_zero]
    exact (min_le_right _ _).trans (mul_nonneg (E1088.one_le_LRcost' _ _) (Nat.cast_nonneg _))
  let ι := ↥(E1088.dists T) ⊕ (↥T ⊕ ↥T)
  let τ : ι → E1088.TF (ℝ^d) (ℝ^d) := fun k => match k with
    | Sum.inl δ => E1088.TF.col fun _ => (δ : ℝ) ^ 2
    | Sum.inr (Sum.inl t) => E1088.TF.col fun w => Dist.dist w t ^ 2
    | Sum.inr (Sum.inr t) => E1088.TF.row fun x => Dist.dist x t ^ 2
  let M : ℝ^d → ℝ^d → ℝ := fun x w => Dist.dist x w ^ 2
  have hcardS : (Finset.univ : Finset ι).card ≤ E1088.kG n := by
    rw [Finset.card_univ]
    simp only [ι, Fintype.card_sum, Fintype.card_coe, E1088.kG]
    have hT' : T.card = n - 2 := by omega
    have := E1088.card_dists_le T
    rw [hT'] at this
    omega
  have hrank : E1088.rankOn M P Q ≤ D + 2 := by
    unfold E1088.rankOn
    have := E1088.rank_sqdist_le_affine X D hD (fun i : P => (i : ℝ^d)) (fun j : Q => (j : ℝ^d))
      (fun i => hP i.2) (fun j => hQ j.2) (fun _ => 0) (fun _ => 0)
    have e : (Matrix.of fun (i : P) (j : Q) => M i j) =
        Matrix.of fun (i : P) (j : Q) => ‖(i : ℝ^d) - j‖ ^ 2 - 0 - 0 := by
      ext i j; simp [M, dist_eq_norm]
    rw [e]; exact this
  have hcov : E1088.Covers M τ Finset.univ P Q := by
    intro x hx w hw
    obtain ⟨hxT, hxr⟩ := hPg x hx
    obtain ⟨hwT, hwr⟩ := hQg w hw
    obtain ⟨-, hcase⟩ := E1088.label_lemma n X T x w hfree hTX hTn hT1 (hP hx) (hQ hw) hxT hwT hxr hwr
      (hdisj x hx w hw)
    rcases hcase with h | ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · exact ⟨Sum.inl ⟨_, h⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨t, ht⟩), Finset.mem_univ _, by simp [M, τ, E1088.TF.eval, h]⟩
    · exact ⟨Sum.inr (Sum.inl ⟨t, ht⟩), Finset.mem_univ _, by simp [M, τ, E1088.TF.eval, h]⟩
  obtain ⟨R, hRP, C, hCQ, t₀, -, c1, c2, hM⟩ :=
    E1088.theoremLR M τ (D + 2) (E1088.kG n) Finset.univ P Q hcardS hPne hQne hrank hcov
  have hortho : ∀ x ∈ R, ∀ x' ∈ R, ∀ w ∈ C, ∀ w' ∈ C, Inner.inner ℝ (x - x') (w - w') = 0 := by
    rcases t₀ with δ | t | t
    · refine E1088.ortho_of_equidistant R C (fun _ => (δ : ℝ)) fun x hx w hw => ?_
      have := hM x hx w hw
      simp only [M, τ, E1088.TF.eval] at this
      rw [← dist_eq_norm]
      have hδ : 0 ≤ (δ : ℝ) := (E1088.pos_of_mem_dists δ.2).le
      exact (pow_left_inj₀ dist_nonneg hδ two_ne_zero).1 this
    · refine E1088.ortho_of_equidistant R C (fun w => Dist.dist w t) fun x hx w hw => ?_
      have := hM x hx w hw
      simp only [M, τ, E1088.TF.eval] at this
      rw [← dist_eq_norm]
      exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
    · refine E1088.ortho_of_bisector R C t fun x hx w hw => ?_
      have := hM x hx w hw
      simp only [M, τ, E1088.TF.eval] at this
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this).symm
  have hRC : E1088.affDim (R ∪ C) ≤ D :=
    (E1088.affDim_mono (Finset.union_subset (hRP.trans hP) (hCQ.trans hQ))).trans hD
  have hmin := E1088.min_affDim_le_of_ortho R C D hRC hortho
  have hL := E1088.one_le_LRcost (E1088.kG n) (D + 2)
  rcases le_total (E1088.affDim R) (E1088.affDim C) with hle | hle
  · rw [min_eq_left hle] at hmin
    have hR := hh R (hRP.trans hP) hmin
    have : (R.card : ℝ) ≤ h := by exact_mod_cast hR
    calc (Min.min P.card Q.card : ℝ) ≤ P.card := by exact_mod_cast min_le_left _ _
      _ ≤ E1088.LRcost (E1088.kG n) (D + 2) * R.card := c1
      _ ≤ E1088.LRcost (E1088.kG n) (D + 2) * h := mul_le_mul_of_nonneg_left this (by linarith)
  · rw [min_eq_right hle] at hmin
    have hC := hh C (hCQ.trans hQ) hmin
    have : (C.card : ℝ) ≤ h := by exact_mod_cast hC
    calc (Min.min P.card Q.card : ℝ) ≤ Q.card := by exact_mod_cast min_le_right _ _
      _ ≤ E1088.LRcost (E1088.kG n) (D + 2) * C.card := c2
      _ ≤ E1088.LRcost (E1088.kG n) (D + 2) * h := mul_le_mul_of_nonneg_left this (by linarith)

private noncomputable def E1088.labels {d : ℕ} (T : Finset (ℝ^d)) (x : ℝ^d) : Finset ℝ := T.image (Dist.dist x)

private theorem E1088.card_colourings {α : Type*} [DecidableEq α] (V A B : Finset α) (hA : A ⊆ V)
    (hB : B ⊆ V) (hAB : Disjoint A B) :
    (V.powerset.filter fun R => A ⊆ R ∧ Disjoint B R).card = 2 ^ (V.card - A.card - B.card) := by
  have hc : (V \ (A ∪ B)).card = V.card - A.card - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hA hB), Finset.card_union_of_disjoint hAB]; omega
  rw [← hc, ← Finset.card_powerset]
  refine Finset.card_nbij' (fun R => R \ A) (fun S => S ∪ A) ?_ ?_ ?_ ?_
  · intro R hR
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset] at hR
    obtain ⟨hRV, hAR, hBR⟩ := hR
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_sdiff, Finset.coe_union]
    intro x hx
    obtain ⟨hxR, hxA⟩ := hx
    refine ⟨hRV hxR, fun h => ?_⟩
    rcases h with h | h
    · exact hxA h
    · exact Finset.disjoint_left.1 hBR h hxR
  · intro S hS
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_sdiff, Finset.coe_union] at hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset]
    refine ⟨Finset.union_subset (fun x hx => (hS (Finset.mem_coe.2 hx)).1) hA, Finset.subset_union_right, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxB hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (hS (Finset.mem_coe.2 h)).2 (Or.inr hxB)
    · exact Finset.disjoint_left.1 hAB h hxB
  · intro R hR
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset] at hR
    exact Finset.sdiff_union_of_subset hR.2.1
  · intro S hS
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_sdiff, Finset.coe_union] at hS
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hxA⟩
      · exact h
      · exact absurd h hxA
    · intro hx
      exact ⟨Or.inl hx, fun hxA => (hS (Finset.mem_coe.2 hx)).2 (Or.inl hxA)⟩

private theorem E1088.card_labels {d : ℕ} (T : Finset (ℝ^d)) (x : ℝ^d) (hxT : x ∉ T) (hr : E1088.Rainbow (Insert.insert x T)) :
    (E1088.labels T x).card = T.card := by
  unfold E1088.labels
  refine Finset.card_image_of_injOn fun t ht t' ht' h => ?_
  by_contra hne
  have hxt : x ≠ t := fun e => hxT (e ▸ ht)
  have hxt' : x ≠ t' := fun e => hxT (e ▸ ht')
  rcases hr x (Finset.mem_insert_self _ _) t (Finset.mem_insert_of_mem ht) x (Finset.mem_insert_self _ _) t'
      (Finset.mem_insert_of_mem ht') hxt hxt' h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact hne h2
  · exact hxt' h1

private theorem E1088.G1_count {d : ℕ} (n D h : ℕ) (X T Y : Finset (ℝ^d)) (hfree : E1088.RainbowFree n X)
    (hD : E1088.affDim X ≤ D) (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h)
    (hTX : T ⊆ X) (hTn : T.card + 2 = n) (hT1 : T.Nonempty) (hYX : Y ⊆ X)
    (hYg : ∀ x ∈ Y, x ∉ T ∧ E1088.Rainbow (Insert.insert x T)) :
    (((Y ×ˢ Y).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2)).card : ℝ) ≤
      4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) * Y.card := by
  classical
  set μ0 := E1088.LRcost (E1088.kG n) (D + 2) * h with hμ0
  have hμ0 : 0 ≤ μ0 := mul_nonneg (E1088.one_le_LRcost' _ _) (Nat.cast_nonneg _)
  set V := Y.biUnion (E1088.labels T) with hV
  set LD := (Y ×ˢ Y).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2) with hLD
  have hlab : ∀ x ∈ Y, (E1088.labels T x).card = n - 2 := fun x hx => by
    rw [E1088.card_labels T x (hYg x hx).1 (hYg x hx).2]; omega
  have hlabV : ∀ x ∈ Y, E1088.labels T x ⊆ V := fun x hx => Finset.subset_biUnion_of_mem _ hx
  rcases LD.eq_empty_or_nonempty with hLDe | ⟨q0, hq0⟩
  · rw [hLDe, Finset.card_empty, Nat.cast_zero]; positivity
  have hV2 : 2 * (n - 2) ≤ V.card := by
    obtain ⟨hq0Y, hq0d⟩ := Finset.mem_filter.1 hq0
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq0Y
    have := Finset.card_le_card (Finset.union_subset (hlabV _ h1) (hlabV _ h2))
    rw [Finset.card_union_of_disjoint hq0d, hlab _ h1, hlab _ h2] at this
    omega
  have hprod : ∀ R ∈ V.powerset, (((Y.filter fun x => E1088.labels T x ⊆ R).card *
      (Y.filter fun w => Disjoint (E1088.labels T w) R).card : ℕ) : ℝ) ≤ μ0 * Y.card := by
    intro R _
    set P := Y.filter fun x => E1088.labels T x ⊆ R
    set Q := Y.filter fun w => Disjoint (E1088.labels T w) R
    have hmin := E1088.G1_bip n D h X T P Q hfree hD hh hTX hTn hT1
      ((Finset.filter_subset _ _).trans hYX) ((Finset.filter_subset _ _).trans hYX)
      (fun x hx => hYg x (Finset.mem_filter.1 hx).1) (fun w hw => hYg w (Finset.mem_filter.1 hw).1)
      (fun x hx w hw t ht t' ht' heq => by
        have hxR := (Finset.mem_filter.1 hx).2
        have hwR := (Finset.mem_filter.1 hw).2
        have h1 : Dist.dist x t ∈ R := hxR (Finset.mem_image_of_mem _ ht)
        have h2 : Dist.dist w t' ∈ E1088.labels T w := Finset.mem_image_of_mem _ ht'
        exact Finset.disjoint_left.1 hwR h2 (heq ▸ h1))
    have hP : (P.card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ : (Q.card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    push_cast
    rcases le_total P.card Q.card with hle | hle
    · rw [min_eq_left (by exact_mod_cast hle)] at hmin
      calc (P.card : ℝ) * Q.card ≤ μ0 * Q.card :=
            mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg _)
        _ ≤ μ0 * Y.card := mul_le_mul_of_nonneg_left hQ hμ0
    · rw [min_eq_right (by exact_mod_cast hle)] at hmin
      calc (P.card : ℝ) * Q.card ≤ P.card * μ0 :=
            mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg _)
        _ ≤ Y.card * μ0 := mul_le_mul_of_nonneg_right hP hμ0
        _ = μ0 * Y.card := mul_comm _ _
  have hdc : ∑ R ∈ V.powerset, ((Y.filter fun x => E1088.labels T x ⊆ R).card *
      (Y.filter fun w => Disjoint (E1088.labels T w) R).card) =
      ∑ q ∈ Y ×ˢ Y, (V.powerset.filter fun R => E1088.labels T q.1 ⊆ R ∧
        Disjoint (E1088.labels T q.2) R).card := by
    have hR : ∀ R, (Y.filter fun x => E1088.labels T x ⊆ R).card *
        (Y.filter fun w => Disjoint (E1088.labels T w) R).card =
        ((Y ×ˢ Y).filter fun q => E1088.labels T q.1 ⊆ R ∧ Disjoint (E1088.labels T q.2) R).card := by
      intro R
      rw [← Finset.card_product]
      congr 1
      ext q
      simp only [Finset.mem_product, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl (fun R _ => hR R)]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : LD.card * 2 ^ (V.card - 2 * (n - 2)) ≤
      ∑ q ∈ Y ×ˢ Y, (V.powerset.filter fun R => E1088.labels T q.1 ⊆ R ∧
        Disjoint (E1088.labels T q.2) R).card := by
    calc LD.card * 2 ^ (V.card - 2 * (n - 2))
        = ∑ q ∈ LD, (V.powerset.filter fun R => E1088.labels T q.1 ⊆ R ∧
            Disjoint (E1088.labels T q.2) R).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          obtain ⟨hqY, hqd⟩ := Finset.mem_filter.1 hq
          obtain ⟨h1, h2⟩ := Finset.mem_product.1 hqY
          rw [E1088.card_colourings V _ _ (hlabV _ h1) (hlabV _ h2) hqd, hlab _ h1, hlab _ h2]
          rw [one_mul]; congr 1; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hup : (∑ R ∈ V.powerset, ((Y.filter fun x => E1088.labels T x ⊆ R).card *
      (Y.filter fun w => Disjoint (E1088.labels T w) R).card : ℕ) : ℝ) ≤
      2 ^ V.card * (μ0 * Y.card) := by
    push_cast
    calc ∑ R ∈ V.powerset, ((Y.filter fun x => E1088.labels T x ⊆ R).card *
          ((Y.filter fun w => Disjoint (E1088.labels T w) R).card : ℝ))
        ≤ ∑ _R ∈ V.powerset, μ0 * Y.card := by
          refine Finset.sum_le_sum fun R hR => ?_
          have := hprod R hR; push_cast at this; exact this
      _ = 2 ^ V.card * (μ0 * Y.card) := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  have hkey : (LD.card : ℝ) * 2 ^ (V.card - 2 * (n - 2)) ≤ 2 ^ V.card * (μ0 * Y.card) := by
    have : ((LD.card * 2 ^ (V.card - 2 * (n - 2)) : ℕ) : ℝ) ≤
        ((∑ R ∈ V.powerset, ((Y.filter fun x => E1088.labels T x ⊆ R).card *
          (Y.filter fun w => Disjoint (E1088.labels T w) R).card) : ℕ) : ℝ) := by
      exact_mod_cast (hlow.trans hdc.symm.le)
    push_cast at this
    exact this.trans (by exact_mod_cast hup)
  have hsplit : (2 : ℝ) ^ V.card = 2 ^ (V.card - 2 * (n - 2)) * 4 ^ (n - 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  rw [hsplit] at hkey
  have hpos : (0 : ℝ) < 2 ^ (V.card - 2 * (n - 2)) := by positivity
  have : (LD.card : ℝ) * 2 ^ (V.card - 2 * (n - 2)) ≤
      (4 ^ (n - 2) * μ0 * Y.card) * 2 ^ (V.card - 2 * (n - 2)) := by nlinarith
  exact le_of_mul_le_mul_right this hpos

private theorem E1088.G1_degree {d : ℕ} (n D h : ℕ) (X T Y : Finset (ℝ^d)) (hfree : E1088.RainbowFree n X)
    (hD : E1088.affDim X ≤ D) (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h)
    (hTX : T ⊆ X) (hTn : T.card + 2 = n) (hT1 : T.Nonempty) (hYX : Y ⊆ X)
    (hYg : ∀ x ∈ Y, x ∉ T ∧ E1088.Rainbow (Insert.insert x T))
    (hdeg : ∀ v : ℝ, 4 * (n - 2) * (Y.filter fun x => v ∈ E1088.labels T x).card ≤ Y.card) :
    3 * (Y.card : ℝ) ≤ 4 * (4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h)) := by
  classical
  set μ0 := E1088.LRcost (E1088.kG n) (D + 2) * h with hμ0
  set V := Y.biUnion (E1088.labels T) with hV
  set LD := (Y ×ˢ Y).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2) with hLD
  set Yv : ℝ → Finset (ℝ^d) := fun v => Y.filter fun x => v ∈ E1088.labels T x with hYv
  set Sh := V.biUnion fun v => Yv v ×ˢ Yv v with hSh
  have hn2 : 1 ≤ n - 2 := by have := Finset.card_pos.2 hT1; omega
  have hlab : ∀ x ∈ Y, (E1088.labels T x).card = n - 2 := fun x hx => by
    rw [E1088.card_labels T x (hYg x hx).1 (hYg x hx).2]; omega
  have hcover : Y ×ˢ Y ⊆ LD ∪ Sh := by
    intro q hq
    by_cases hd : Disjoint (E1088.labels T q.1) (E1088.labels T q.2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, hd⟩)
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
      rw [Finset.not_disjoint_iff] at hd
      obtain ⟨v, hv1, hv2⟩ := hd
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_biUnion.2 ⟨q.1, h1, hv1⟩,
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨h1, hv1⟩, Finset.mem_filter.2 ⟨h2, hv2⟩⟩⟩)
  have hsumdeg : ∑ v ∈ V, (Yv v).card = (n - 2) * Y.card := by
    have : ∑ v ∈ V, (Yv v).card = ∑ x ∈ Y, (V.filter fun v => v ∈ E1088.labels T x).card := by
      simp only [hYv, Finset.card_filter]
      exact Finset.sum_comm
    rw [this]
    have h2 : ∀ x ∈ Y, (V.filter fun v => v ∈ E1088.labels T x).card = n - 2 := by
      intro x hx
      rw [← hlab x hx]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.subset_biUnion_of_mem _ hx h, h⟩⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hSh : 4 * (n - 2) * Sh.card ≤ (n - 2) * Y.card * Y.card := by
    have h1 : Sh.card ≤ ∑ v ∈ V, (Yv v).card * (Yv v).card := by
      refine Finset.card_biUnion_le.trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun v _ => Finset.card_product _ _
    calc 4 * (n - 2) * Sh.card ≤ ∑ v ∈ V, (4 * (n - 2) * (Yv v).card) * (Yv v).card := by
          calc 4 * (n - 2) * Sh.card ≤ 4 * (n - 2) * ∑ v ∈ V, (Yv v).card * (Yv v).card :=
                Nat.mul_le_mul_left _ h1
            _ = ∑ v ∈ V, (4 * (n - 2) * (Yv v).card) * (Yv v).card := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ V, Y.card * (Yv v).card := Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hdeg v)
      _ = Y.card * ((n - 2) * Y.card) := by rw [← Finset.mul_sum, hsumdeg]
      _ = (n - 2) * Y.card * Y.card := by ring
  have hLDc := E1088.G1_count n D h X T Y hfree hD hh hTX hTn hT1 hYX hYg
  have h1 : Y.card * Y.card ≤ LD.card + Sh.card := by
    rw [← Finset.card_product]; exact (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have h1r : (Y.card : ℝ) * Y.card ≤ LD.card + Sh.card := by exact_mod_cast h1
  have h2r : 4 * ((n - 2 : ℕ) : ℝ) * Sh.card ≤ ((n - 2 : ℕ) : ℝ) * Y.card * Y.card := by
    exact_mod_cast hSh
  have hn2r : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hn2
  have h3 : 4 * (Sh.card : ℝ) ≤ Y.card * Y.card := by
    have : ((n - 2 : ℕ) : ℝ) * (4 * Sh.card) ≤ ((n - 2 : ℕ) : ℝ) * (Y.card * Y.card) := by
      nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  rcases Nat.eq_zero_or_pos Y.card with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have hμ : 0 ≤ μ0 := mul_nonneg (E1088.one_le_LRcost' _ _) (Nat.cast_nonneg _)
    have := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (n - 2)) hμ
    linarith
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hpos
  have : 3 * (Y.card : ℝ) * Y.card ≤ 4 * (4 ^ (n - 2) * μ0) * Y.card := by nlinarith
  exact le_of_mul_le_mul_right this hYpos

private noncomputable def E1088.hrSet {d : ℕ} (S V : Finset (ℝ^d)) (c : ℝ^d) (θ : ℝ) : Finset (ℝ^d) :=
  V.filter fun x => Dist.dist x c ∉ E1088.Rb S c ∧ (∀ s ∈ S, Dist.dist x c ≠ Dist.dist x s) ∧
    ((V.filter fun y => Dist.dist y c = Dist.dist x c).card : ℝ) < θ

private noncomputable def E1088.HRholds {d : ℕ} (S W : Finset (ℝ^d)) (σ Γ' : ℝ) : Prop :=
  ∀ c ∈ W, ∀ V ⊆ W.erase c, ∀ θ : ℝ, σ ≤ θ → ((E1088.hrSet S V c θ).card : ℝ) ≤ Γ' * θ

private theorem E1088.lemma_HR {d : ℕ} (X : Finset (ℝ^d)) (r : ℕ) (Γ σmin σ : ℝ)
    (hclaim : E1088.ClaimAt X (r + 1) Γ σmin) (S W : Finset (ℝ^d)) (hc : E1088.Config X S W r σ)
    (hσpos : 0 < σ) (hσ : σmin ≤ σ) : E1088.HRholds S W σ (Γ + r ^ 2) := by
  classical
  intro c hcW V hV θ hθ
  have hWS : ∀ x ∈ W, x ∉ S := fun x hx hxS => Finset.disjoint_left.1 hc.disj hx hxS
  have hVW : V ⊆ W := hV.trans (Finset.erase_subset _ _)
  set V0 := E1088.hrSet S V c θ
  set Cls := (S ×ˢ S).biUnion fun q => W.filter fun x => Dist.dist x q.1 = Dist.dist c q.2
  set V1 := V0.filter fun x => x ∉ Cls
  have hV0 : V0 ⊆ Cls ∪ V1 := by
    intro x hx
    by_cases h : x ∈ Cls
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
  have hCls : (Cls.card : ℝ) ≤ r ^ 2 * θ := by
    have h1 : Cls.card ≤ ∑ q ∈ S ×ˢ S, (W.filter fun x => Dist.dist x q.1 = Dist.dist c q.2).card :=
      Finset.card_biUnion_le
    have h2 : ∀ q ∈ S ×ˢ S, ((W.filter fun x => Dist.dist x q.1 = Dist.dist c q.2).card : ℝ) ≤ θ := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
      have hpos : 0 < Dist.dist c q.2 := dist_pos.2 fun e => hWS c hcW (e ▸ hq2)
      exact (hc.cap q.1 hq1 _ hpos).le.trans hθ
    calc (Cls.card : ℝ) ≤ ∑ q ∈ S ×ˢ S, ((W.filter fun x => Dist.dist x q.1 = Dist.dist c q.2).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ _q ∈ S ×ˢ S, θ := Finset.sum_le_sum h2
      _ = r ^ 2 * θ := by rw [Finset.sum_const, Finset.card_product, hc.card, nsmul_eq_mul]; push_cast; ring
  have hconf : E1088.Config X (Insert.insert c S) V1 (r + 1) θ := by
    refine ⟨Finset.insert_subset (hc.subW hcW) hc.subX, hc.ext c hcW, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (hWS c hcW), hc.card]
    · intro x hx
      exact hc.subW (hVW (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1)
    · rw [Finset.disjoint_left]
      intro x hx hxi
      have hxV : x ∈ V := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
      have hxc : x ≠ c := (Finset.mem_erase.1 (hV hxV)).1
      rcases Finset.mem_insert.1 hxi with h | h
      · exact hxc h
      · exact hWS x (hVW hxV) h
    · intro x hx
      obtain ⟨hx0, hxC⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxV, hR, hbis, -⟩ := Finset.mem_filter.1 hx0
      have hxW := hVW hxV
      have hxc : x ≠ c := (Finset.mem_erase.1 (hV hxV)).1
      refine E1088.rainbow_insert_insert S c x (hc.ext c hcW) (hc.ext x hxW) ?_ ?_ ?_ ?_
      · intro s hs s' hs' h
        exact hxC (Finset.mem_biUnion.2 ⟨(s, s'), Finset.mem_product.2 ⟨hs, hs'⟩, Finset.mem_filter.2 ⟨hxW, h⟩⟩)
      · intro s hs h
        exact hR (Finset.mem_union_right _ (Finset.mem_image.2 ⟨s, hs, h.symm⟩))
      · intro s hs h; exact hbis s hs h
      · intro s hs s' hs' hne h
        exact hR (Finset.mem_union_left _ (h ▸ E1088.mem_dists hs hs' hne))
    · intro s hs t ht
      have hsub : V1 ⊆ V := fun x hx => (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
      rcases Finset.mem_insert.1 hs with rfl | hsS
      · by_cases hne : (V1.filter fun x => Dist.dist x s = t).Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          obtain ⟨hx0V1, hx0t⟩ := Finset.mem_filter.1 hx0
          have hlt := (Finset.mem_filter.1 (Finset.mem_filter.1 hx0V1).1).2.2.2
          rw [hx0t] at hlt
          calc ((V1.filter fun x => Dist.dist x s = t).card : ℝ)
              ≤ ((V.filter fun x => Dist.dist x s = t).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
            _ < θ := hlt
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero]; linarith
      · calc ((V1.filter fun x => Dist.dist x s = t).card : ℝ)
            ≤ ((W.filter fun x => Dist.dist x s = t).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hsub.trans hVW))
          _ < σ := hc.cap s hsS t ht
          _ ≤ θ := hθ
  have hV1 : (V1.card : ℝ) ≤ Γ * θ := hclaim _ _ θ hconf (hσ.trans hθ)
  have h1 : V0.card ≤ Cls.card + V1.card := (Finset.card_le_card hV0).trans (Finset.card_union_le _ _)
  have : (V0.card : ℝ) ≤ Cls.card + V1.card := by exact_mod_cast h1
  linarith

private theorem E1088.konig_cover {α β : Type*} [DecidableEq α] [DecidableEq β] (L : Finset α)
    (N : α → Finset β) (m : ℕ)
    (hno : ∀ M : Finset (α × β), (∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ N p.1) →
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ∨ p.2 = q.2 → p = q) → M.card < m) :
    ∃ A ⊆ L, ∃ B : Finset β, (∀ a ∈ L, a ∉ A → N a ⊆ B) ∧ A.card + B.card < m := by
  classical
  have hm : 0 < m := hno ∅ (by simp) (by simp)
  by_cases hβ : Nonempty β
  swap
  · exact ⟨∅, Finset.empty_subset _, ∅, fun a _ _ b _ => (hβ ⟨b⟩).elim, by simpa using hm⟩
  obtain ⟨b0⟩ := hβ
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image L.powerset
    (fun S => (S.card : ℤ) - (S.biUnion N).card) ⟨∅, Finset.empty_mem_powerset _⟩
  rw [Finset.mem_powerset] at hS
  set d : ℤ := (S.card : ℤ) - (S.biUnion N).card with hd
  have hd0 : 0 ≤ d := by
    have := hmax ∅ (Finset.empty_mem_powerset _); simpa using this
  set d' := d.toNat with hd'
  have hdd : (d' : ℤ) = d := Int.toNat_of_nonneg hd0
  let t : {a // a ∈ L} → Finset (β ⊕ Fin d') := fun a => (N a.1).disjSum Finset.univ
  have hHall : ∀ s : Finset {a // a ∈ L}, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
    · simp
    set s' := s.map (Function.Embedding.subtype _) with hs'
    have hs'L : s' ⊆ L := by
      intro a ha; obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 ha; exact x.2
    have hsub : (s'.biUnion N).disjSum (Finset.univ : Finset (Fin d')) ⊆ s.biUnion t := by
      intro z hz
      rcases z with b | i
      · rw [Finset.inl_mem_disjSum, Finset.mem_biUnion] at hz
        obtain ⟨a, ha, hb⟩ := hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
        exact Finset.mem_biUnion.2 ⟨x, hx, Finset.inl_mem_disjSum.2 hb⟩
      · exact Finset.mem_biUnion.2 ⟨a0, ha0, Finset.inr_mem_disjSum.2 (Finset.mem_univ _)⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := hmax s' (Finset.mem_powerset.2 hs'L)
    have h3 : s'.card = s.card := Finset.card_map _
    have : (s.card : ℤ) ≤ (s'.biUnion N).card + d' := by rw [hdd]; omega
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hHall
  set Ll := (Finset.univ : Finset {a // a ∈ L}).filter fun a => (f a).isLeft with hLl
  set Lr := (Finset.univ : Finset {a // a ∈ L}).filter fun a => ¬ (f a).isLeft with hLr
  let g : {a // a ∈ L} → β := fun a => Sum.elim id (fun _ => b0) (f a)
  have hgL : ∀ a ∈ Ll, f a = Sum.inl (g a) := by
    intro a ha
    have := (Finset.mem_filter.1 ha).2
    simp only [g]
    rcases h : f a with b | i
    · rfl
    · rw [h] at this; simp at this
  set M := Ll.image fun a => (a.1, g a) with hM
  have hMprop : ∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ N p.1 := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨a.2, ?_⟩
    have := hft a
    rw [hgL a ha] at this
    exact Finset.inl_mem_disjSum.1 this
  have hMinj : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ∨ p.2 = q.2 → p = q := by
    intro p hp q hq h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hq
    rcases h with h | h
    · have : a = a' := Subtype.ext h
      rw [this]
    · have : f a = f a' := by rw [hgL a ha, hgL a' ha']; simp only at h; rw [h]
      rw [hfinj this]
  have hMcard : M.card = Ll.card :=
    Finset.card_image_of_injective _ (fun a a' h => Subtype.ext (Prod.ext_iff.1 h).1)
  have hLrcard : Lr.card ≤ d' := by
    have hmaps : ∀ a ∈ Lr, f a ∈ (Finset.univ : Finset (Fin d')).map Function.Embedding.inr := by
      intro a ha
      have := (Finset.mem_filter.1 ha).2
      rcases h : f a with b | i
      · rw [h] at this; simp at this
      · exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
    have := Finset.card_le_card_of_injOn f hmaps (fun x _ y _ h => hfinj h)
    simpa using this
  have hsplit : Ll.card + Lr.card = L.card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
  have hMlt := hno M hMprop hMinj
  refine ⟨L \ S, Finset.sdiff_subset, S.biUnion N, ?_, ?_⟩
  · intro a ha haA
    have haS : a ∈ S := by
      by_contra h; exact haA (Finset.mem_sdiff.2 ⟨ha, h⟩)
    exact Finset.subset_biUnion_of_mem N haS
  · rw [Finset.card_sdiff_of_subset hS]
    have hSL := Finset.card_le_card hS
    have : ((L.card - S.card + (S.biUnion N).card : ℕ) : ℤ) = L.card - d := by
      push_cast [Nat.cast_sub hSL]; rw [hd]; ring
    have h4 : (L.card : ℤ) - d < m := by rw [← hdd]; omega
    omega

private def E1088.Ambient {d : ℕ} (n D h : ℕ) (X : Finset (ℝ^d)) : Prop :=
  (E1088.RainbowFree n X) ∧
  (E1088.affDim X ≤ D) ∧
  (∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h)

private theorem E1088.Ambient.free {d : ℕ} {n D h : ℕ} {X : Finset (ℝ^d)} (self : E1088.Ambient n D h X) :
    E1088.RainbowFree n X := self.1

private theorem E1088.Ambient.dim {d : ℕ} {n D h : ℕ} {X : Finset (ℝ^d)} (self : E1088.Ambient n D h X) :
    E1088.affDim X ≤ D := self.2.1

private theorem E1088.Ambient.half {d : ℕ} {n D h : ℕ} {X : Finset (ℝ^d)} (self : E1088.Ambient n D h X) :
    ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h := self.2.2

private noncomputable def E1088.kstar (n : ℕ) : ℕ := 6 ^ n + 2 * n ^ 2

private noncomputable def E1088.smin (n D h : ℕ) : ℝ := 4 ^ (n + 1) * E1088.LRcost (E1088.kstar n) (D + 2) * (h + 1)

private theorem E1088.one_le_smin (n D h : ℕ) : 1 ≤ E1088.smin n D h := by
  unfold E1088.smin
  have h1 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have h2 := E1088.one_le_LRcost (E1088.kstar n) (D + 2)
  have h3 : (1 : ℝ) ≤ h + 1 := by have := Nat.cast_nonneg (α := ℝ) h; linarith
  have := mul_le_mul h1 h2 zero_le_one (by linarith)
  nlinarith

private noncomputable def E1088.Kr (n r : ℕ) : ℕ := 12 * 6 ^ (n - 5 - r)

private def E1088.RainbowFamily {d : ℕ} (S W : Finset (ℝ^d)) (B : Finset (ℝ^d)) (I : Finset ℕ)
    (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ) : Prop :=
  (B.Nonempty) ∧
  (Disjoint S B ∧ E1088.Rainbow (S ∪ B)) ∧
  (∀ k ∈ I, (C k).Nonempty ∧ C k ⊆ W) ∧
  (∀ k ∈ I, ∀ x ∈ C k, ∀ b ∈ B, Dist.dist x b = β k b) ∧
  ((∀ k ∈ I, ∀ k' ∈ I, ∀ b ∈ B, ∀ b' ∈ B, β k b = β k' b' → k = k' ∧ b = b') ∧
    ∀ k ∈ I, ∀ b ∈ B, β k b ∉ E1088.dists (S ∪ B)) ∧
  (∀ k ∈ I, ∀ x ∈ C k, x ∉ S ∪ B ∧ E1088.Rainbow (Insert.insert x (S ∪ B))) ∧
  (∀ k ∈ I, ∀ x ∈ C k, ∀ s ∈ S, ∀ k' ∈ I, ∀ b ∈ B, Dist.dist x s ≠ β k' b)

private theorem E1088.RainbowFamily.Bne {d : ℕ} {S W : Finset (ℝ^d)} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.RainbowFamily S W B I C β) :
    B.Nonempty := self.1

private theorem E1088.RainbowFamily.F1 {d : ℕ} {S W : Finset (ℝ^d)} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.RainbowFamily S W B I C β) :
    Disjoint S B ∧ E1088.Rainbow (S ∪ B) := self.2.1

private theorem E1088.RainbowFamily.Cne {d : ℕ} {S W : Finset (ℝ^d)} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.RainbowFamily S W B I C β) :
    ∀ k ∈ I, (C k).Nonempty ∧ C k ⊆ W := self.2.2.1

private theorem E1088.RainbowFamily.F2 {d : ℕ} {S W : Finset (ℝ^d)} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.RainbowFamily S W B I C β) :
    ∀ k ∈ I, ∀ x ∈ C k, ∀ b ∈ B, Dist.dist x b = β k b := self.2.2.2.1

private theorem E1088.RainbowFamily.F3 {d : ℕ} {S W : Finset (ℝ^d)} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.RainbowFamily S W B I C β) :
    (∀ k ∈ I, ∀ k' ∈ I, ∀ b ∈ B, ∀ b' ∈ B, β k b = β k' b' → k = k' ∧ b = b') ∧
    ∀ k ∈ I, ∀ b ∈ B, β k b ∉ E1088.dists (S ∪ B) := self.2.2.2.2.1

private theorem E1088.RainbowFamily.F4 {d : ℕ} {S W : Finset (ℝ^d)} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.RainbowFamily S W B I C β) :
    ∀ k ∈ I, ∀ x ∈ C k, x ∉ S ∪ B ∧ E1088.Rainbow (Insert.insert x (S ∪ B)) := self.2.2.2.2.2.1

private theorem E1088.RainbowFamily.F5 {d : ℕ} {S W : Finset (ℝ^d)} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.RainbowFamily S W B I C β) :
    ∀ k ∈ I, ∀ x ∈ C k, ∀ s ∈ S, ∀ k' ∈ I, ∀ b ∈ B, Dist.dist x s ≠ β k' b := self.2.2.2.2.2.2

private noncomputable def E1088.kc (n r : ℕ) : ℕ :=
  let w1 := (n - 2) + (n - 2).choose 2 + (n - 4 - r)
  (w1 + 1 + r) + (w1 + 2 * r + r.choose 2)

private noncomputable def E1088.ksl (r p K : ℕ) : ℕ := 3 * K - 1 + (r + p).choose 2 + 2 * p + 2 * r

private theorem E1088.LRcost_mono (r : ℕ) {k k' : ℕ} (h : k ≤ k') : E1088.LRcost k r ≤ E1088.LRcost k' r := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    simp only [E1088.LRcost]
    have h1 := E1088.one_le_roundCost (m + 1) r
    have h2 := E1088.one_le_LRcost m r
    nlinarith

private theorem E1088.kG_le_kstar (n : ℕ) : E1088.kG n ≤ E1088.kstar n := by
  unfold E1088.kG E1088.kstar
  have h1 : (n - 2).choose 2 ≤ (n - 2) * (n - 2) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h2 : (n - 2) * (n - 2) ≤ n * n := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h3 : n < 6 ^ n := Nat.lt_pow_self (by norm_num)
  have h4 : n ^ 2 = n * n := sq n
  have h5 : n ≤ n * n := Nat.le_mul_self n
  rw [h4]
  generalize (n - 2).choose 2 = C at *
  generalize (n - 2) * (n - 2) = P at *
  generalize n * n = Z at *
  generalize 6 ^ n = Y at *
  omega

private theorem E1088.ClaimAt.mono_Γ {d : ℕ} {X : Finset (ℝ^d)} {j : ℕ} {Γ Γ' σmin : ℝ} (hσ : 0 ≤ σmin)
    (hΓ : Γ ≤ Γ') (h : E1088.ClaimAt X j Γ σmin) : E1088.ClaimAt X j Γ' σmin := by
  intro S W σ hc hs
  have := h S W σ hc hs
  have : 0 ≤ σ := hσ.trans hs
  nlinarith

private theorem E1088.claim_top (n : ℕ) (hn : 4 ≤ n) (d D h : ℕ) (X : Finset (ℝ^d)) (hX : E1088.Ambient n D h X) :
    E1088.ClaimAt X (n - 2) (4 * ((n - 2 : ℕ) : ℝ) ^ 2) (E1088.smin n D h) := by
  classical
  intro S W σ hc hσ
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans hσ
  by_contra hcon
  push Not at hcon
  have hS : S.card + 2 = n := by rw [hc.card]; omega
  have hS1 : S.Nonempty := Finset.card_pos.1 (by rw [hc.card]; omega)
  have hWS : ∀ x ∈ W, x ∉ S := fun x hx hxS => Finset.disjoint_left.1 hc.disj hx hxS
  have hn2 : (2 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 2 by omega)
  have hdeg : ∀ v : ℝ, 4 * (n - 2) * (W.filter fun x => v ∈ E1088.labels S x).card ≤ W.card := by
    intro v
    have hsub : (W.filter fun x => v ∈ E1088.labels S x) ⊆ S.biUnion fun s => W.filter fun x => Dist.dist x s = v := by
      intro x hx
      obtain ⟨hxW, hv⟩ := Finset.mem_filter.1 hx
      obtain ⟨s, hs, hsv⟩ := Finset.mem_image.1 hv
      exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hxW, hsv⟩⟩
    have hc1 : ((W.filter fun x => v ∈ E1088.labels S x).card : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * σ := by
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ∀ s ∈ S, ((W.filter fun x => Dist.dist x s = v).card : ℝ) ≤ σ := by
        intro s hs
        by_cases hv : 0 < v
        · exact (hc.cap s hs v hv).le
        · have : (W.filter fun x => Dist.dist x s = v) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx hxv
            have := dist_pos.2 (fun e : x = s => hWS x hx (e ▸ hs))
            rw [hxv] at this; exact hv this
          rw [this, Finset.card_empty, Nat.cast_zero]; linarith
      calc ((W.filter fun x => v ∈ E1088.labels S x).card : ℝ)
          ≤ ∑ s ∈ S, ((W.filter fun x => Dist.dist x s = v).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _s ∈ S, σ := Finset.sum_le_sum h2
        _ = ((n - 2 : ℕ) : ℝ) * σ := by rw [Finset.sum_const, nsmul_eq_mul, hc.card]
    have key : (4 : ℝ) * ((n - 2 : ℕ) : ℝ) * ((W.filter fun x => v ∈ E1088.labels S x).card : ℝ) ≤
        W.card := by
      have h0 : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have : 4 * ((n - 2 : ℕ) : ℝ) * ((W.filter fun x => v ∈ E1088.labels S x).card : ℝ) ≤
          4 * ((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) * σ) :=
        mul_le_mul_of_nonneg_left hc1 (by positivity)
      nlinarith
    exact_mod_cast key
  have hG := E1088.G1_degree n D h X S W hX.free hX.dim hX.half hc.subX hS hS1 hc.subW
    (fun x hx => ⟨hWS x hx, hc.ext x hx⟩) hdeg
  have hL := E1088.LRcost_mono (D + 2) (E1088.kG_le_kstar n)
  have hL1 := E1088.one_le_LRcost (E1088.kG n) (D + 2)
  have h4 : (4 : ℝ) * 4 ^ (n - 2) ≤ 4 ^ (n + 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hbound : 4 * (4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h)) ≤ E1088.smin n D h := by
    unfold E1088.smin
    have e1 : E1088.LRcost (E1088.kG n) (D + 2) * h ≤ E1088.LRcost (E1088.kstar n) (D + 2) * (h + 1) :=
      mul_le_mul hL (by linarith) hh0 (by linarith)
    calc 4 * (4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h))
        = (4 * 4 ^ (n - 2)) * (E1088.LRcost (E1088.kG n) (D + 2) * h) := by ring
      _ ≤ 4 ^ (n + 1) * (E1088.LRcost (E1088.kstar n) (D + 2) * (h + 1)) :=
          mul_le_mul h4 e1 (by positivity) (by positivity)
      _ = _ := by ring
  have hW : 3 * (W.card : ℝ) ≤ E1088.smin n D h := hG.trans hbound
  have hn2' : (1 : ℝ) ≤ 4 * ((n - 2 : ℕ) : ℝ) ^ 2 := by nlinarith
  have : (W.card : ℝ) ≤ σ := by nlinarith [Nat.cast_nonneg (α := ℝ) W.card]
  nlinarith

private theorem E1088.gl_lr_or {d : ℕ} {ι : Type*} [DecidableEq ι] (n D h : ℕ) (X : Finset (ℝ^d))
    (hD : E1088.affDim X ≤ D) (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h)
    (R0 C0 : Finset (ℝ^d)) (hR0 : R0 ⊆ X) (hC0 : C0 ⊆ X) (J : Finset ι)
    (colF : ι → ℝ^d → ℝ) (P : Finset (ℝ^d)) (hk : J.card + P.card ≤ E1088.kstar n)
    (hfew : ∀ c ∈ C0, 16 * (D + 2) ^ (J.card + P.card) *
      (R0.filter fun x => (∀ i ∈ J, ‖x - c‖ ^ 2 ≠ colF i c) ∧
        ∀ s ∈ P, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2).card ≤ R0.card)
    (hbig : 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h < R0.card) :
    (C0.card : ℝ) ≤ 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h := by
  classical
  set k := J.card + P.card with hkdef
  set LRc := E1088.LRcost (E1088.kstar n) (D + 2) with hLRc
  have hLR1 : 1 ≤ LRc := E1088.one_le_LRcost _ _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  rcases C0.eq_empty_or_nonempty with hCe | hCne
  · rw [hCe, Finset.card_empty, Nat.cast_zero]; positivity
  have hRne : R0.Nonempty := by
    rw [← Finset.card_pos]; have : (0 : ℝ) < R0.card := by nlinarith
    exact_mod_cast this
  let B : ℝ^d → ℝ^d → ℝ := fun x c =>
    (∏ i ∈ J, (‖x - c‖ ^ 2 - colF i c)) * ∏ s ∈ P, (‖x - c‖ ^ 2 - ‖x - s‖ ^ 2)
  have hBzero : ∀ x c, B x c ≠ 0 → (∀ i ∈ J, ‖x - c‖ ^ 2 ≠ colF i c) ∧
      ∀ s ∈ P, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2 := by
    intro x c hB
    simp only [B, ne_eq, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at hB
    exact ⟨fun i hi h => hB.1 i hi (by rw [h]; ring),
      fun s hs h => hB.2 s hs (by rw [h]; ring)⟩
  have hrank : E1088.rankOn B R0 C0 ≤ (D + 2) ^ k := by
    unfold E1088.rankOn
    let F : ι ⊕ ℝ^d → ℝ^d → ℝ^d → ℝ := fun t => match t with
      | Sum.inl i => fun x c => ‖x - c‖ ^ 2 - 0 - colF i c
      | Sum.inr s => fun x c => ‖x - c‖ ^ 2 - ‖x - s‖ ^ 2 - 0
    have hB : (Matrix.of fun (x : R0) (c : C0) => B x c) =
        Matrix.of fun (x : R0) (c : C0) => ∏ t ∈ J.disjSum P, F t x c := by
      ext x c
      simp only [Matrix.of_apply, B, Finset.prod_disjSum, F, sub_zero]
    rw [hB]
    refine (E1088.rank_finset_prod_le (J.disjSum P) (fun t => Matrix.of fun (x : R0) (c : C0) =>
      F t x c)).trans ?_
    calc ∏ t ∈ J.disjSum P, (Matrix.of fun (x : R0) (c : C0) => F t x c).rank
        ≤ ∏ _t ∈ J.disjSum P, (D + 2) := by
          refine Finset.prod_le_prod' fun t _ => ?_
          rcases t with i | s
          · exact E1088.rank_sqdist_le_affine X D hD (fun x : R0 => (x : ℝ^d)) (fun c : C0 => (c : ℝ^d))
              (fun x => hR0 x.2) (fun c => hC0 c.2) (fun _ => 0) (fun c => colF i c)
          · exact E1088.rank_sqdist_le_affine X D hD (fun x : R0 => (x : ℝ^d)) (fun c : C0 => (c : ℝ^d))
              (fun x => hR0 x.2) (fun c => hC0 c.2) (fun x => ‖(x : ℝ^d) - s‖ ^ 2) (fun _ => 0)
      _ = (D + 2) ^ k := by rw [Finset.prod_const, Finset.card_disjSum]
  have hsupp : 16 * (D + 2) ^ k * (E1088.supp B R0 C0).card ≤ R0.card * C0.card := by
    rw [E1088.card_supp_eq_sum', Finset.mul_sum]
    calc ∑ c ∈ C0, 16 * (D + 2) ^ k * (R0.filter fun x => B x c ≠ 0).card
        ≤ ∑ _c ∈ C0, R0.card := by
          refine Finset.sum_le_sum fun c hc => le_trans ?_ (hfew c hc)
          exact Nat.mul_le_mul_left _ (Finset.card_le_card fun x hx =>
            Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, hBzero x c (Finset.mem_filter.1 hx).2⟩)
      _ = R0.card * C0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨R1, hR1, C1, hC1, c1, c2, hzero⟩ :=
    E1088.cleaning B R0 C0 ((D + 2) ^ k) (Nat.one_le_pow _ _ (by omega)) hrank hsupp
  have hR1ne : R1.Nonempty := by
    rw [← Finset.card_pos]; have := Finset.card_pos.2 hRne; omega
  have hC1ne : C1.Nonempty := by
    rw [← Finset.card_pos]; have := Finset.card_pos.2 hCne; omega
  let τ : ι ⊕ ℝ^d → E1088.TF (ℝ^d) (ℝ^d) := fun t => match t with
    | Sum.inl i => E1088.TF.col (colF i)
    | Sum.inr s => E1088.TF.row fun x => ‖x - s‖ ^ 2
  let M : ℝ^d → ℝ^d → ℝ := fun x c => ‖x - c‖ ^ 2
  have hcov : E1088.Covers M τ (J.disjSum P) R1 C1 := by
    intro x hx c hc
    have h0 := hzero x hx c hc
    simp only [B, mul_eq_zero, Finset.prod_eq_zero_iff] at h0
    rcases h0 with ⟨i, hi, hi0⟩ | ⟨s, hs, hs0⟩
    · exact ⟨Sum.inl i, Finset.inl_mem_disjSum.2 hi, by simp only [M, τ, E1088.TF.eval]; linarith⟩
    · exact ⟨Sum.inr s, Finset.inr_mem_disjSum.2 hs, by simp only [M, τ, E1088.TF.eval]; linarith⟩
  have hrankM : E1088.rankOn M R1 C1 ≤ D + 2 := by
    unfold E1088.rankOn
    have := E1088.rank_sqdist_le_affine X D hD (fun x : R1 => (x : ℝ^d)) (fun c : C1 => (c : ℝ^d))
      (fun x => hR0 (hR1 x.2)) (fun c => hC0 (hC1 c.2)) (fun _ => 0) (fun _ => 0)
    have e : (Matrix.of fun (x : R1) (c : C1) => M x c) =
        Matrix.of fun (x : R1) (c : C1) => ‖(x : ℝ^d) - c‖ ^ 2 - 0 - 0 := by
      ext; simp [M]
    rw [e]; exact this
  obtain ⟨R2, hR2, C2, hC2, t₀, -, e1, e2, hM⟩ :=
    E1088.theoremLR M τ (D + 2) (E1088.kstar n) (J.disjSum P) R1 C1 (by rw [Finset.card_disjSum]; exact hk)
      hR1ne hC1ne hrankM hcov
  have hortho : ∀ x ∈ R2, ∀ x' ∈ R2, ∀ c ∈ C2, ∀ c' ∈ C2, Inner.inner ℝ (x - x') (c - c') = 0 := by
    rcases t₀ with i | s
    · refine E1088.ortho_of_equidistant R2 C2 (fun c => Real.sqrt (colF i c)) fun x hx c hc => ?_
      have := hM x hx c hc
      simp only [M, τ, E1088.TF.eval] at this
      rw [← this, Real.sqrt_sq (norm_nonneg _)]
    · refine E1088.ortho_of_bisector R2 C2 s fun x hx c hc => ?_
      have := hM x hx c hc
      simp only [M, τ, E1088.TF.eval] at this
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this).symm
  have hRC : E1088.affDim (R2 ∪ C2) ≤ D :=
    (E1088.affDim_mono (Finset.union_subset ((hR2.trans hR1).trans hR0) ((hC2.trans hC1).trans hC0))).trans hD
  have hmin := E1088.min_affDim_le_of_ortho R2 C2 D hRC hortho
  have hc1r : (R0.card : ℝ) ≤ 2 * R1.card := by exact_mod_cast c1
  have hc2r : (C0.card : ℝ) ≤ 2 * C1.card := by exact_mod_cast c2
  rcases le_total (E1088.affDim R2) (E1088.affDim C2) with hle | hle
  · rw [min_eq_left hle] at hmin
    have hR := hh R2 ((hR2.trans hR1).trans hR0) hmin
    have : (R2.card : ℝ) ≤ h := by exact_mod_cast hR
    have : (R0.card : ℝ) ≤ 2 * LRc * h := by
      calc (R0.card : ℝ) ≤ 2 * R1.card := hc1r
        _ ≤ 2 * (LRc * R2.card) := by linarith
        _ ≤ 2 * LRc * h := by nlinarith
    linarith
  · rw [min_eq_right hle] at hmin
    have hC := hh C2 ((hC2.trans hC1).trans hC0) hmin
    have : (C2.card : ℝ) ≤ h := by exact_mod_cast hC
    calc (C0.card : ℝ) ≤ 2 * C1.card := hc2r
      _ ≤ 2 * (LRc * C2.card) := by linarith
      _ ≤ 2 * LRc * h := by nlinarith

private theorem E1088.dists_insert_subset {d : ℕ} (S : Finset (ℝ^d)) (b : ℝ^d) :
    E1088.dists (Insert.insert b S) ⊆ E1088.dists S ∪ S.image (Dist.dist b) := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.1 hp
  rcases Finset.mem_insert.1 h1 with e1 | e1 <;> rcases Finset.mem_insert.1 h2 with e2 | e2
  · exact absurd (e1.trans e2.symm) h12
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.2, e2, by rw [e1]⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.1, e1, by rw [e2, dist_comm]⟩)
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, Finset.mem_offDiag.2 ⟨e1, e2, h12⟩, rfl⟩)

private theorem E1088.union_singleton_eq {d : ℕ} (S : Finset (ℝ^d)) (b : ℝ^d) : S ∪ {b} = Insert.insert b S := by
  rw [Finset.union_comm, ← Finset.insert_eq]

private noncomputable def E1088.Kp (n r p : ℕ) : ℕ := 12 * 6 ^ (n - 4 - r - p)

private noncomputable def E1088.thInv (n D r p : ℕ) (Γ' : ℝ) : ℝ :=
  16 * Γ' * ((D + 2 : ℕ) : ℝ) ^ E1088.ksl r p (E1088.Kp n r (p + 1))

private noncomputable def E1088.McoreHat (n D r : ℕ) (Γ' : ℝ) : ℝ :=
  2 ^ 20 * 4 ^ n * n ^ 2 * Γ' ^ 2 * ((D + 2 : ℕ) : ℝ) ^ (2 * E1088.kc n r)

private noncomputable def E1088.MslHat (n D r p : ℕ) (Γ' : ℝ) : ℝ :=
  2 * n * (n + E1088.Kp n r (p + 1)) * E1088.thInv n D r p Γ'

private noncomputable def E1088.mAux (n D r : ℕ) (Γ' : ℝ) : ℕ → ℝ
  | 0 => E1088.McoreHat n D r Γ'
  | j + 1 => Max.max (E1088.MslHat n D r (n - 4 - r - (j + 1)) Γ')
      (2 * E1088.thInv n D r (n - 4 - r - (j + 1)) Γ' * E1088.mAux n D r Γ' j)

private noncomputable def E1088.mHat (n D r : ℕ) (Γ' : ℝ) (p : ℕ) : ℝ := E1088.mAux n D r Γ' (n - 4 - r - p)

private noncomputable def E1088.ratioE1 (n D r : ℕ) (Γ' : ℝ) : ℝ := 2 * E1088.mHat n D r Γ' 1 + 2 * n * (n + E1088.Kr n r)

private theorem E1088.mHat_top (n D r : ℕ) (Γ' : ℝ) : E1088.mHat n D r Γ' (n - 4 - r) = E1088.McoreHat n D r Γ' := by
  simp [E1088.mHat, E1088.mAux]

private theorem E1088.mHat_step (n D r p : ℕ) (Γ' : ℝ) (hp : p < n - 4 - r) :
    E1088.mHat n D r Γ' p = Max.max (E1088.MslHat n D r p Γ') (2 * E1088.thInv n D r p Γ' * E1088.mHat n D r Γ' (p + 1)) := by
  unfold E1088.mHat
  obtain ⟨j, hj⟩ : ∃ j, n - 4 - r - p = j + 1 := ⟨n - 4 - r - p - 1, by omega⟩
  rw [hj, E1088.mAux]
  have h1 : n - 4 - r - (j + 1) = p := by omega
  have h2 : n - 4 - r - (p + 1) = j := by omega
  rw [h1, h2]

private theorem E1088.mAux_nonneg (n D r : ℕ) (Γ' : ℝ) (hΓ : 1 ≤ Γ') : ∀ j, 0 ≤ E1088.mAux n D r Γ' j := by
  intro j
  induction j with
  | zero => simp only [E1088.mAux, E1088.McoreHat]; positivity
  | succ j ih =>
    simp only [E1088.mAux]
    exact le_max_of_le_right (mul_nonneg (by unfold E1088.thInv; positivity) ih)

private theorem E1088.initial_family {d : ℕ} (X S W : Finset (ℝ^d)) (r : ℕ) (σ τ : ℝ) (hc : E1088.Config X S W r σ)
    (hσ : 0 < σ) (b : ℝ^d) (hb : b ∈ W) (K : ℕ) (hK : K ≤ (E1088.Big S W b τ).card)
    (hτ : r * (r + K) * σ < τ) :
    ∃ (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ), E1088.RainbowFamily S W {b} (Finset.range K) C β ∧
      ∀ k ∈ Finset.range K, τ - r * (r + K) * σ ≤ (C k).card := by
  classical
  obtain ⟨I0, hI0, hI0c⟩ := Finset.exists_subset_card_eq hK
  have hWS : ∀ x ∈ W, x ∉ S := fun x hx hxS => Finset.disjoint_left.1 hc.disj hx hxS
  have hbS := hWS b hb
  let e := I0.equivFin
  let ρ : ℕ → ℝ := fun k => if h : k < K then (e.symm (Fin.cast hI0c.symm ⟨k, h⟩) : ℝ) else 0
  have hρmem : ∀ k ∈ Finset.range K, ρ k ∈ I0 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    simp only [ρ, dif_pos hk']; exact Finset.coe_mem _
  have hρinj : ∀ k ∈ Finset.range K, ∀ k' ∈ Finset.range K, ρ k = ρ k' → k = k' := by
    intro k hk k' hk' h
    have h1 := Finset.mem_range.1 hk; have h2 := Finset.mem_range.1 hk'
    simp only [ρ, dif_pos h1, dif_pos h2] at h
    have := e.symm.injective (Subtype.ext h)
    simpa [Fin.ext_iff] using this
  have hBig : ∀ k ∈ Finset.range K, ρ k ∉ E1088.Rb S b ∧ τ ≤ ((W.filter fun x => Dist.dist x b = ρ k).card : ℝ) ∧
      0 < ρ k := by
    intro k hk
    have hm := hI0 (hρmem k hk)
    obtain ⟨himg, hR, hτk⟩ := Finset.mem_filter.1 hm
    refine ⟨hR, hτk, ?_⟩
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 himg
    rw [← hxe]; exact dist_pos.2 (Finset.ne_of_mem_erase hx)
  set T0 := S.image (Dist.dist b) ∪ I0 with hT0
  set Rem := S.biUnion fun s => W.filter fun x => Dist.dist x s ∈ T0 with hRem
  let C : ℕ → Finset (ℝ^d) := fun k => (W.filter fun x => Dist.dist x b = ρ k) \ Rem
  have hT0pos : ∀ t ∈ T0, 0 < t := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact dist_pos.2 fun h => hbS (h ▸ hs)
    · obtain ⟨himg, -, -⟩ := Finset.mem_filter.1 (hI0 ht)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 himg
      exact dist_pos.2 (Finset.ne_of_mem_erase hx)
  have hRemc : (Rem.card : ℝ) ≤ r * (r + K) * σ := by
    have hsub : Rem ⊆ S.biUnion fun s => T0.biUnion fun t => W.filter fun x => Dist.dist x s = t := by
      intro x hx
      obtain ⟨s, hs, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨hxW, ht⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨_, ht, Finset.mem_filter.2 ⟨hxW, rfl⟩⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ s ∈ S, ((T0.biUnion fun t => W.filter fun x => Dist.dist x s = t).card : ℝ) ≤
        T0.card * σ := by
      intro s hs
      have := Finset.card_biUnion_le (s := T0) (t := fun t => W.filter fun x => Dist.dist x s = t)
      calc ((T0.biUnion fun t => W.filter fun x => Dist.dist x s = t).card : ℝ)
          ≤ ∑ t ∈ T0, ((W.filter fun x => Dist.dist x s = t).card : ℝ) := by exact_mod_cast this
        _ ≤ ∑ _t ∈ T0, σ := Finset.sum_le_sum fun t ht => (hc.cap s hs t (hT0pos t ht)).le
        _ = T0.card * σ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hT0c : (T0.card : ℝ) ≤ r + K := by
      have := Finset.card_union_le (S.image (Dist.dist b)) I0
      rw [← hT0] at this
      have h3 := Finset.card_image_le (s := S) (f := Dist.dist b)
      rw [hc.card] at h3
      have : T0.card ≤ r + K := by omega
      exact_mod_cast this
    calc (Rem.card : ℝ) ≤ ∑ s ∈ S, ((T0.biUnion fun t => W.filter fun x => Dist.dist x s = t).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ _s ∈ S, (T0.card * σ) := Finset.sum_le_sum h2
      _ = r * (T0.card * σ) := by rw [Finset.sum_const, nsmul_eq_mul, hc.card]
      _ ≤ r * ((r + K) * σ) := by gcongr
      _ = r * (r + K) * σ := by ring
  have hCcard : ∀ k ∈ Finset.range K, τ - r * (r + K) * σ ≤ (C k).card := by
    intro k hk
    have h1 := Finset.card_le_card_sdiff_add_card (s := W.filter fun x => Dist.dist x b = ρ k) (t := Rem)
    have h2 : (((W.filter fun x => Dist.dist x b = ρ k).card : ℕ) : ℝ) ≤ (C k).card + Rem.card := by
      exact_mod_cast h1
    have := (hBig k hk).2.1
    linarith
  refine ⟨C, fun k _ => ρ k, ⟨Finset.singleton_nonempty b, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩, hCcard⟩
  · exact Finset.disjoint_singleton_right.2 hbS
  · rw [E1088.union_singleton_eq]; exact hc.ext b hb
  · intro k hk
    refine ⟨?_, fun x hx => (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).1⟩
    rw [← Finset.card_pos]
    have h := hCcard k hk
    have : (0 : ℝ) < (C k).card := by linarith
    exact_mod_cast this
  · intro k hk x hx b' hb'
    rw [Finset.mem_singleton] at hb'; subst hb'
    exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
  · intro k hk k' hk' b1 hb1 b2 hb2 h
    rw [Finset.mem_singleton] at hb1 hb2; subst hb1; subst hb2
    exact ⟨hρinj k hk k' hk' h, rfl⟩
  · intro k hk b' hb' hmem
    rw [Finset.mem_singleton] at hb'; subst hb'
    rw [E1088.union_singleton_eq] at hmem
    exact (hBig k hk).1 (E1088.dists_insert_subset S b' hmem)
  · intro k hk x hx
    obtain ⟨hxf, hxR⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxW, hxb⟩ := Finset.mem_filter.1 hxf
    have hxb' : x ≠ b := by
      rintro rfl; rw [dist_self] at hxb; exact absurd hxb (hBig k hk).2.2.ne
    refine ⟨?_, ?_⟩
    · rw [E1088.union_singleton_eq]
      intro hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · exact hxb' h
      · exact hWS x hxW h
    · rw [E1088.union_singleton_eq]
      have hnot : ∀ s ∈ S, Dist.dist x s ∉ T0 := fun s hs ht =>
        hxR (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hxW, ht⟩⟩)
      refine E1088.rainbow_insert_insert S b x (hc.ext b hb) (hc.ext x hxW) ?_ ?_ ?_ ?_
      · intro s hs s' hs' h
        exact hnot s hs (Finset.mem_union_left _ (Finset.mem_image.2 ⟨s', hs', h.symm⟩))
      · intro s hs h
        rw [hxb] at h
        exact (hBig k hk).1 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨s, hs, h.symm⟩))
      · intro s hs h
        rw [hxb] at h
        exact hnot s hs (Finset.mem_union_right _ (h ▸ hρmem k hk))
      · intro s hs s' hs' hne h
        rw [hxb] at h
        exact (hBig k hk).1 (Finset.mem_union_left _ (h ▸ E1088.mem_dists hs hs' hne))
  · intro k hk x hx s hs k' hk' b' hb' h
    obtain ⟨hxf, hxR⟩ := Finset.mem_sdiff.1 hx
    exact hxR (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hxf).1,
      Finset.mem_union_right _ (h ▸ hρmem k' hk')⟩⟩)

private theorem E1088.conflict_free (I1 : Finset ℕ) (K : ℕ) (hI1 : I1.card = 3 * K) (lam : ℕ → ℝ)
    (lab : ℕ → Finset ℝ) (hout : ∀ k ∈ I1, (I1.filter fun k' => k' ≠ k ∧ lam k ∈ lab k').card ≤ 1) :
    ∃ I' ⊆ I1, I'.card = K ∧ ∀ k ∈ I', ∀ k' ∈ I', k ≠ k' → lam k ∉ lab k' := by
  classical
  let R : ℕ → ℕ → Prop := fun k k' => lam k ∈ lab k'
  let G : SimpleGraph ℕ := SimpleGraph.fromRel R
  obtain ⟨T, hTI, hind, hcw⟩ := E1088.caro_wei G I1
  have hdeg : ∀ k ∈ I1, E1088.degIn G I1 k ≤ (I1.filter fun k' => k' ≠ k ∧ R k k').card +
      (I1.filter fun k' => k' ≠ k ∧ R k' k).card := by
    intro k _
    unfold E1088.degIn
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro k' hk'
    obtain ⟨hk'I, hadj⟩ := Finset.mem_filter.1 hk'
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk'I, hadj.1.symm, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk'I, hadj.1.symm, h⟩)
  have hsum2 : ∑ k ∈ I1, (I1.filter fun k' => k' ≠ k ∧ R k' k).card ≤ I1.card := by
    have : ∑ k ∈ I1, (I1.filter fun k' => k' ≠ k ∧ R k' k).card =
        ∑ k' ∈ I1, (I1.filter fun k => k' ≠ k ∧ R k' k).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [this]
    calc ∑ k' ∈ I1, (I1.filter fun k => k' ≠ k ∧ R k' k).card
        ≤ ∑ _k' ∈ I1, 1 := Finset.sum_le_sum fun k' hk' => by
          have := hout k' hk'
          refine le_trans (Finset.card_le_card fun k hk => ?_) this
          obtain ⟨hkI, hne, hR⟩ := Finset.mem_filter.1 hk
          exact Finset.mem_filter.2 ⟨hkI, Ne.symm hne, hR⟩
      _ = I1.card := by simp
  have hsum : ∑ k ∈ I1, ((E1088.degIn G I1 k : ℝ) + 1) ≤ 3 * I1.card := by
    have h1 : ∑ k ∈ I1, E1088.degIn G I1 k ≤ 2 * I1.card := by
      calc ∑ k ∈ I1, E1088.degIn G I1 k
          ≤ ∑ k ∈ I1, ((I1.filter fun k' => k' ≠ k ∧ R k k').card +
              (I1.filter fun k' => k' ≠ k ∧ R k' k).card) := Finset.sum_le_sum hdeg
        _ = ∑ k ∈ I1, (I1.filter fun k' => k' ≠ k ∧ R k k').card +
            ∑ k ∈ I1, (I1.filter fun k' => k' ≠ k ∧ R k' k).card := Finset.sum_add_distrib
        _ ≤ I1.card + I1.card := by
            refine Nat.add_le_add ?_ hsum2
            calc ∑ k ∈ I1, (I1.filter fun k' => k' ≠ k ∧ R k k').card
                ≤ ∑ _k ∈ I1, 1 := Finset.sum_le_sum hout
              _ = I1.card := by simp
        _ = 2 * I1.card := by ring
    have h2 : (∑ k ∈ I1, E1088.degIn G I1 k : ℝ) ≤ 2 * I1.card := by exact_mod_cast h1
    rw [Finset.sum_add_distrib]; push_cast at h2 ⊢
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hT : K ≤ T.card := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · omega
    have hIpos : (0 : ℝ) < I1.card := by rw [hI1]; push_cast; positivity
    have h1 : ((I1.card : ℝ)) ^ 2 ≤ T.card * (3 * I1.card) :=
      hcw.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
    have h2 : (I1.card : ℝ) ≤ 3 * T.card := by nlinarith
    have h3 : (3 * K : ℝ) ≤ 3 * T.card := by rw [hI1] at h2; push_cast at h2; exact h2
    have : (K : ℝ) ≤ T.card := by linarith
    exact_mod_cast this
  obtain ⟨I', hI'T, hI'c⟩ := Finset.exists_subset_card_eq hT
  refine ⟨I', hI'T.trans hTI, hI'c, fun k hk k' hk' hne hR => ?_⟩
  exact hind (hI'T hk) (hI'T hk') hne ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl hR⟩)

private theorem E1088.family_classes_disjoint {d : ℕ} {S W B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)}
    {β : ℕ → ℝ^d → ℝ} (hF : E1088.RainbowFamily S W B I C β) {k k' : ℕ} (hk : k ∈ I) (hk' : k' ∈ I)
    (hne : k ≠ k') {x : ℝ^d} (hx : x ∈ C k) : x ∉ C k' := by
  intro hx'
  obtain ⟨b, hb⟩ := hF.Bne
  have h1 := hF.F2 k hk x hx b hb
  have h2 := hF.F2 k' hk' x hx' b hb
  exact hne (hF.F3.1 k hk k' hk' b hb b hb (h1.symm.trans h2)).1

private theorem E1088.removal_bound {d : ℕ} {X S W : Finset (ℝ^d)} {r : ℕ} {σ : ℝ} (hc : E1088.Config X S W r σ)
    (T0 : Finset ℝ) (hT0 : ∀ t ∈ T0, 0 < t) :
    ((S.biUnion fun s => W.filter fun x => Dist.dist x s ∈ T0).card : ℝ) ≤ r * (T0.card * σ) := by
  classical
  have hsub : (S.biUnion fun s => W.filter fun x => Dist.dist x s ∈ T0) ⊆
      S.biUnion fun s => T0.biUnion fun t => W.filter fun x => Dist.dist x s = t := by
    intro x hx
    obtain ⟨s, hs, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨hxW, ht⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨_, ht, Finset.mem_filter.2 ⟨hxW, rfl⟩⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ s ∈ S, ((T0.biUnion fun t => W.filter fun x => Dist.dist x s = t).card : ℝ) ≤
      T0.card * σ := by
    intro s hs
    have := Finset.card_biUnion_le (s := T0) (t := fun t => W.filter fun x => Dist.dist x s = t)
    calc ((T0.biUnion fun t => W.filter fun x => Dist.dist x s = t).card : ℝ)
        ≤ ∑ t ∈ T0, ((W.filter fun x => Dist.dist x s = t).card : ℝ) := by exact_mod_cast this
      _ ≤ ∑ _t ∈ T0, σ := Finset.sum_le_sum fun t ht => (hc.cap s hs t (hT0 t ht)).le
      _ = T0.card * σ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ((S.biUnion fun s => W.filter fun x => Dist.dist x s ∈ T0).card : ℝ)
      ≤ ∑ s ∈ S, ((T0.biUnion fun t => W.filter fun x => Dist.dist x s = t).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ _s ∈ S, (T0.card * σ) := Finset.sum_le_sum h2
    _ = r * (T0.card * σ) := by rw [Finset.sum_const, nsmul_eq_mul, hc.card]

private theorem E1088.union_insert_eq {d : ℕ} (S B : Finset (ℝ^d)) (c : ℝ^d) : S ∪ Insert.insert c B = Insert.insert c (S ∪ B) := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto

private theorem E1088.new_family {d : ℕ} (X S W B : Finset (ℝ^d)) (r : ℕ) (σ : ℝ) (hc : E1088.Config X S W r σ)
    (I : Finset ℕ) (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ) (hF : E1088.RainbowFamily S W B I C β)
    (π : ℕ) (hπ : π ∈ I) (c : ℝ^d) (hcπ : c ∈ C π) (I' : Finset ℕ) (hI' : I' ⊆ I.erase π)
    (lam : ℕ → ℝ) (hinj : ∀ k ∈ I', ∀ k' ∈ I', lam k = lam k' → k = k')
    (hΦ : ∀ k ∈ I', lam k ∉ E1088.dists (S ∪ B) ∪ B.image (β π) ∪ S.image (Dist.dist c))
    (hβk : ∀ k ∈ I', lam k ∉ B.image (β k))
    (hindep : ∀ k ∈ I', ∀ k' ∈ I', k ≠ k' → lam k ∉ B.image (β k'))
    (hpos : ∀ k ∈ I', 0 < lam k)
    (hlarge : ∀ k ∈ I', (r : ℝ) * (r + I'.card) * σ <
      ((C k).filter fun x => Dist.dist x c = lam k).card) :
    ∃ (C' : ℕ → Finset (ℝ^d)) (β' : ℕ → ℝ^d → ℝ), E1088.RainbowFamily S W (Insert.insert c B) I' C' β' ∧
      (∀ k ∈ I', C' k ⊆ C k) ∧ ∀ k ∈ I',
        (((C k).filter fun x => Dist.dist x c = lam k).card : ℝ) - r * (r + I'.card) * σ ≤ (C' k).card := by
  classical
  have hI'I : ∀ k ∈ I', k ∈ I := fun k hk => (Finset.mem_erase.1 (hI' hk)).2
  have hI'π : ∀ k ∈ I', k ≠ π := fun k hk => (Finset.mem_erase.1 (hI' hk)).1
  obtain ⟨hcSB, hcR⟩ := hF.F4 π hπ c hcπ
  have hcS : c ∉ S := fun h => hcSB (Finset.mem_union_left _ h)
  have hcB : c ∉ B := fun h => hcSB (Finset.mem_union_right _ h)
  set T0 := S.image (Dist.dist c) ∪ I'.image lam with hT0
  set Rem := S.biUnion fun s => W.filter fun x => Dist.dist x s ∈ T0 with hRem
  let C' : ℕ → Finset (ℝ^d) := fun k => ((C k).filter fun x => Dist.dist x c = lam k) \ Rem
  let β' : ℕ → ℝ^d → ℝ := fun k b => if b = c then lam k else β k b
  have hT0pos : ∀ t ∈ T0, 0 < t := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht; exact dist_pos.2 fun h => hcS (h ▸ hs)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht; exact hpos k hk
  have hT0c : (T0.card : ℝ) ≤ r + I'.card := by
    have h1 := Finset.card_union_le (S.image (Dist.dist c)) (I'.image lam)
    have h2 := Finset.card_image_le (s := S) (f := Dist.dist c)
    have h3 := Finset.card_image_le (s := I') (f := lam)
    rw [hc.card] at h2
    have : T0.card ≤ r + I'.card := by rw [hT0]; omega
    exact_mod_cast this
  have hRemc : (Rem.card : ℝ) ≤ r * (r + I'.card) * σ := by
    by_cases hS : S.Nonempty
    · obtain ⟨s, hs⟩ := hS
      have hσ0 : 0 ≤ σ := le_trans (Nat.cast_nonneg _) (hc.cap s hs 1 one_pos).le
      calc (Rem.card : ℝ) ≤ r * (T0.card * σ) := E1088.removal_bound hc T0 hT0pos
        _ ≤ r * ((r + I'.card) * σ) := by gcongr
        _ = r * (r + I'.card) * σ := by ring
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
      have hr0 : r = 0 := by have := hc.card; rw [hSe, Finset.card_empty] at this; omega
      have : Rem = ∅ := by rw [hRem, hSe, Finset.biUnion_empty]
      rw [this, Finset.card_empty, hr0]; simp
  have hC'card : ∀ k ∈ I', (((C k).filter fun x => Dist.dist x c = lam k).card : ℝ) -
      r * (r + I'.card) * σ ≤ (C' k).card := by
    intro k _
    have h1 := Finset.card_le_card_sdiff_add_card (s := (C k).filter fun x => Dist.dist x c = lam k) (t := Rem)
    have h2 : ((((C k).filter fun x => Dist.dist x c = lam k).card : ℕ) : ℝ) ≤ (C' k).card + Rem.card := by
      exact_mod_cast h1
    linarith
  have hcdist : ∀ y ∈ S ∪ B, Dist.dist c y ∈ E1088.dists (S ∪ B) ∪ B.image (β π) ∪ S.image (Dist.dist c) := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, hy, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, hy, (hF.F2 π hπ c hcπ y hy).symm⟩))
  have hβπ : ∀ k ∈ I', ∀ b ∈ B, ∀ b' ∈ B, β k b ≠ β π b' := fun k hk b hb b' hb' h =>
    hI'π k hk (hF.F3.1 k (hI'I k hk) π hπ b hb b' hb' h).1
  refine ⟨C', β', ⟨Finset.insert_nonempty _ _, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩,
    fun k _ x hx => (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).1, hC'card⟩
  ·
    rw [Finset.disjoint_insert_right]; exact ⟨hcS, hF.F1.1⟩
  · rw [E1088.union_insert_eq]; exact hcR
  ·
    intro k hk
    refine ⟨?_, fun x hx => (hF.Cne k (hI'I k hk)).2 (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).1⟩
    rw [← Finset.card_pos]
    have := hC'card k hk; have := hlarge k hk
    have : (0 : ℝ) < (C' k).card := by linarith
    exact_mod_cast this
  ·
    intro k hk x hx b hb
    obtain ⟨hxf, -⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxC, hxc⟩ := Finset.mem_filter.1 hxf
    rcases Finset.mem_insert.1 hb with hbc | hb
    · simp only [β', if_pos hbc]; rw [hbc]; exact hxc
    · have hbc : b ≠ c := fun h => hcB (h ▸ hb)
      simp only [β', if_neg hbc]; exact hF.F2 k (hI'I k hk) x hxC b hb
  ·
    intro k hk k' hk' b hb b' hb' h
    rcases Finset.mem_insert.1 hb with hbc | hb <;> rcases Finset.mem_insert.1 hb' with hb'c | hb'
    · simp only [β', if_pos hbc, if_pos hb'c] at h
      exact ⟨hinj k hk k' hk' h, hbc.trans hb'c.symm⟩
    · have hb'ne : b' ≠ c := fun e => hcB (e ▸ hb')
      simp only [β', if_pos hbc, if_neg hb'ne] at h
      by_cases hkk : k = k'
      · subst hkk; exact absurd (Finset.mem_image.2 ⟨b', hb', h.symm⟩) (hβk k hk)
      · exact absurd (Finset.mem_image.2 ⟨b', hb', h.symm⟩) (hindep k hk k' hk' hkk)
    · have hbne : b ≠ c := fun e => hcB (e ▸ hb)
      simp only [β', if_pos hb'c, if_neg hbne] at h
      by_cases hkk : k' = k
      · subst hkk; exact absurd (Finset.mem_image.2 ⟨b, hb, h⟩) (hβk k' hk')
      · exact absurd (Finset.mem_image.2 ⟨b, hb, h⟩) (hindep k' hk' k hk hkk)
    · have hbc : b ≠ c := fun e => hcB (e ▸ hb)
      have hb'c : b' ≠ c := fun e => hcB (e ▸ hb')
      simp only [β', if_neg hbc, if_neg hb'c] at h
      exact hF.F3.1 k (hI'I k hk) k' (hI'I k' hk') b hb b' hb' h
  ·
    intro k hk b hb hmem
    rw [E1088.union_insert_eq] at hmem
    have hmem' := E1088.dists_insert_subset (S ∪ B) c hmem
    rcases Finset.mem_insert.1 hb with hbc | hb
    · simp only [β', if_pos hbc] at hmem'
      rcases Finset.mem_union.1 hmem' with h | h
      · exact hΦ k hk (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 h
        exact hΦ k hk (hye ▸ hcdist y hy)
    · have hbc : b ≠ c := fun e => hcB (e ▸ hb)
      simp only [β', if_neg hbc] at hmem'
      rcases Finset.mem_union.1 hmem' with h | h
      · exact hF.F3.2 k (hI'I k hk) b hb h
      · obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 h
        rcases Finset.mem_union.1 hy with hy | hy
        · exact hF.F5 π hπ c hcπ y hy k (hI'I k hk) b hb hye
        · rw [hF.F2 π hπ c hcπ y hy] at hye
          exact hβπ k hk b hb y hy hye.symm
  ·
    intro k hk x hx
    obtain ⟨hxf, hxR⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxC, hxc⟩ := Finset.mem_filter.1 hxf
    obtain ⟨hxSB, hxRb⟩ := hF.F4 k (hI'I k hk) x hxC
    have hxcne : x ≠ c := fun e =>
      E1088.family_classes_disjoint hF (hI'I k hk) hπ (hI'π k hk) hxC (e ▸ hcπ)
    have hnot : ∀ s ∈ S, Dist.dist x s ∉ T0 := fun s hs ht =>
      hxR (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨(hF.Cne k (hI'I k hk)).2 hxC, ht⟩⟩)
    refine ⟨?_, ?_⟩
    · rw [E1088.union_insert_eq]
      intro hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · exact hxcne h
      · exact hxSB h
    · rw [E1088.union_insert_eq]
      refine E1088.rainbow_insert_insert (S ∪ B) c x hcR hxRb ?_ ?_ ?_ ?_
      · intro y hy y' hy' h
        rcases Finset.mem_union.1 hy with hy | hy <;> rcases Finset.mem_union.1 hy' with hy' | hy'
        · exact hnot y hy (Finset.mem_union_left _ (Finset.mem_image.2 ⟨y', hy', h.symm⟩))
        · rw [hF.F2 π hπ c hcπ y' hy'] at h
          exact hF.F5 k (hI'I k hk) x hxC y hy π hπ y' hy' h
        · rw [hF.F2 k (hI'I k hk) x hxC y hy] at h
          exact hF.F5 π hπ c hcπ y' hy' k (hI'I k hk) y hy h.symm
        · rw [hF.F2 k (hI'I k hk) x hxC y hy, hF.F2 π hπ c hcπ y' hy'] at h
          exact hβπ k hk y hy y' hy' h
      · intro y hy h
        rw [hxc] at h
        exact hΦ k hk (h ▸ hcdist y hy)
      · intro y hy h
        rw [hxc] at h
        rcases Finset.mem_union.1 hy with hy | hy
        · exact hnot y hy (Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, hk, h⟩))
        · rw [hF.F2 k (hI'I k hk) x hxC y hy] at h
          exact hβk k hk (Finset.mem_image.2 ⟨y, hy, h.symm⟩)
      · intro y hy y' hy' hne h
        rw [hxc] at h
        exact hΦ k hk (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ E1088.mem_dists hy hy' hne)))
  ·
    intro k hk x hx s hs k' hk' b hb
    obtain ⟨hxf, hxR⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxC, -⟩ := Finset.mem_filter.1 hxf
    rcases Finset.mem_insert.1 hb with hbc | hb
    · simp only [β', if_pos hbc]
      intro h
      exact hxR (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨(hF.Cne k (hI'I k hk)).2 hxC,
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨k', hk', h.symm⟩)⟩⟩)
    · have hbc : b ≠ c := fun e => hcB (e ▸ hb)
      simp only [β', if_neg hbc]
      exact hF.F5 k (hI'I k hk) x hxC s hs k' (hI'I k' hk') b hb

private theorem E1088.dists_mono {d : ℕ} {A A' : Finset (ℝ^d)} (h : A ⊆ A') : E1088.dists A ⊆ E1088.dists A' :=
  Finset.image_subset_image (Finset.offDiag_mono h)

private noncomputable def E1088.slNbr {d : ℕ} (S B : Finset (ℝ^d)) (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ)
    (π : ℕ) (θinv : ℝ) (c : ℝ^d) (k : ℕ) : Finset ℝ :=
  ((C k).image fun x => Dist.dist x c).filter fun l =>
    l ∉ E1088.dists (S ∪ B) ∪ B.image (β π) ∪ S.image (Dist.dist c) ∧ l ∉ B.image (β k) ∧
      ((C k).card : ℝ) ≤ θinv * ((C k).filter fun x => Dist.dist x c = l).card

private noncomputable def E1088.IsSlMatch (L : Finset ℕ) (N : ℕ → Finset ℝ) (Mt : Finset (ℕ × ℝ)) : Prop :=
  (∀ q ∈ Mt, q.1 ∈ L ∧ q.2 ∈ N q.1) ∧ (∀ q ∈ Mt, ∀ q' ∈ Mt, q.1 = q'.1 ∨ q.2 = q'.2 → q = q')

private noncomputable def E1088.slBad {d : ℕ} (S B : Finset (ℝ^d)) (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ)
    (π : ℕ) (θinv : ℝ) (L : Finset ℕ) (K : ℕ) : Finset (ℝ^d) := by
  classical
  exact (C π).filter fun c => ∀ Mt, E1088.IsSlMatch L (E1088.slNbr S B C β π θinv c) Mt → Mt.card < 3 * K

private theorem E1088.mem_slBad {d : ℕ} {S B : Finset (ℝ^d)} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ}
    {π : ℕ} {θinv : ℝ} {L : Finset ℕ} {K : ℕ} {c : ℝ^d} :
    c ∈ E1088.slBad S B C β π θinv L K ↔
      c ∈ C π ∧ ∀ Mt, E1088.IsSlMatch L (E1088.slNbr S B C β π θinv c) Mt → Mt.card < 3 * K := by
  unfold E1088.slBad; simp only [Finset.mem_filter]

private theorem E1088.bad_centres (n : ℕ) (d D h r K : ℕ) (X : Finset (ℝ^d)) (hX : E1088.Ambient n D h X)
    (S W : Finset (ℝ^d)) (σ Γ' : ℝ) (hc : E1088.Config X S W r σ) (hσ : E1088.smin n D h ≤ σ)
    (hΓ' : 1 ≤ Γ') (hHR : E1088.HRholds S W σ Γ') (B : Finset (ℝ^d)) (I : Finset ℕ)
    (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ) (hF : E1088.RainbowFamily S W B I C β)
    (hI : 6 * K ≤ I.card) (hK : 1 ≤ K) (hk : E1088.ksl r B.card K ≤ E1088.kstar n) (M : ℝ)
    (hMk : ∀ k ∈ I, M ≤ (C k).card)
    (hMsl : 2 * n * (n + K) * σ * (16 * Γ' * ((D + 2 : ℕ) : ℝ) ^ E1088.ksl r B.card K) ≤ M)
    (π : ℕ) (hπ : π ∈ I) :
    ((E1088.slBad S B C β π (16 * Γ' * ((D + 2 : ℕ) : ℝ) ^ E1088.ksl r B.card K) (I.erase π) K).card : ℝ) ≤
      4 * E1088.LRcost (E1088.kstar n) (D + 2) * h := by
  set a : ℝ := ((D + 2 : ℕ) : ℝ) with ha
  have ha1 : 1 ≤ a := by rw [ha]; exact_mod_cast (show 1 ≤ D + 2 by omega)
  set θinv := 16 * Γ' * a ^ E1088.ksl r B.card K with hθdef
  have hθ16 : 16 ≤ θinv := by
    have : 1 ≤ a ^ E1088.ksl r B.card K := one_le_pow₀ ha1
    rw [hθdef]; nlinarith
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans hσ
  set LRc := E1088.LRcost (E1088.kstar n) (D + 2) with hLRc
  have hLR1 : 1 ≤ LRc := E1088.one_le_LRcost _ _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ 2 * n * (n + K) := by positivity
  have hnK : (1 : ℝ) ≤ 2 * n * (n + K) := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    rcases Nat.eq_zero_or_pos n with hn | hn
    ·
      exfalso
      subst hn; unfold E1088.ksl E1088.kstar at hk; simp at hk; omega
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have hMσ : θinv * (2 * n * (n + K) * σ) ≤ M := by
    have e : θinv * (2 * n * (n + K) * σ) =
        2 * n * (n + K) * σ * (16 * Γ' * ((D + 2 : ℕ) : ℝ) ^ E1088.ksl r B.card K) := by
      rw [hθdef, ha]; ring
    rw [e]; exact hMsl
  have hsmin : 2 * LRc * h < E1088.smin n D h := by
    unfold E1088.smin
    have h4 : (4 : ℝ) ≤ 4 ^ (n + 1) := by
      calc (4 : ℝ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e : 4 * LRc * (h + 1) ≤ 4 ^ (n + 1) * LRc * (h + 1) := by gcongr
    nlinarith
  set L := I.erase π with hL
  set N := E1088.slNbr S B C β π θinv with hN
  set Zbad := E1088.slBad S B C β π θinv L K with hZbad
  have hcovK : ∀ c ∈ Zbad, ∃ A ⊆ L, ∃ Λ0 : Finset ℝ, (∀ k ∈ L, k ∉ A → N c k ⊆ Λ0) ∧
      A.card + Λ0.card < 3 * K := fun c hc =>
    E1088.konig_cover L (N c) (3 * K) (fun Mt h1 h2 => (E1088.mem_slBad.1 hc).2 Mt ⟨h1, h2⟩)
  choose! A hAL Λ0 hcover hsize using hcovK
  set Zk : ℕ → Finset (ℝ^d) := fun k => Zbad.filter fun c => k ∉ A c with hZk
  have hLc : 6 * K - 1 ≤ L.card := by rw [hL, Finset.card_erase_of_mem hπ]; omega
  have hLne : L.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨kst, hkst, hmax⟩ := Finset.exists_max_image L (fun k => (Zk k).card) hLne
  have havg : Zbad.card ≤ 2 * (Zk kst).card := by
    have h1 : ∑ k ∈ L, (Zk k).card = ∑ c ∈ Zbad, (L.filter fun k => k ∉ A c).card := by
      simp only [hZk, Finset.card_filter]; exact Finset.sum_comm
    have h2 : ∀ c ∈ Zbad, L.card - (3 * K - 1) ≤ (L.filter fun k => k ∉ A c).card := by
      intro c hc
      have e1 := Finset.card_filter_add_card_filter_not (s := L) (fun k => k ∉ A c)
      have e2 : (L.filter fun k => ¬ k ∉ A c).card ≤ (A c).card :=
        Finset.card_le_card fun k hk => by simpa using (Finset.mem_filter.1 hk).2
      have e3 := hsize c hc
      have e4 : (L.filter fun k => ¬ k ∉ A c).card ≤ 3 * K - 1 := by omega
      omega
    have h3 : Zbad.card * (L.card - (3 * K - 1)) ≤ L.card * (Zk kst).card := by
      calc Zbad.card * (L.card - (3 * K - 1)) = ∑ _c ∈ Zbad, (L.card - (3 * K - 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ Zbad, (L.filter fun k => k ∉ A c).card := Finset.sum_le_sum h2
        _ = ∑ k ∈ L, (Zk k).card := h1.symm
        _ ≤ ∑ _k ∈ L, (Zk kst).card := Finset.sum_le_sum hmax
        _ = L.card * (Zk kst).card := by rw [Finset.sum_const, smul_eq_mul]
    have h4 : L.card ≤ 2 * (L.card - (3 * K - 1)) := by omega
    have hLpos : 0 < L.card := Finset.card_pos.2 hLne
    have : L.card * Zbad.card ≤ L.card * (2 * (Zk kst).card) := by
      calc L.card * Zbad.card ≤ 2 * (L.card - (3 * K - 1)) * Zbad.card :=
            Nat.mul_le_mul_right _ h4
        _ = 2 * (Zbad.card * (L.card - (3 * K - 1))) := by ring
        _ ≤ 2 * (L.card * (Zk kst).card) := Nat.mul_le_mul_left _ h3
        _ = L.card * (2 * (Zk kst).card) := by ring
    exact Nat.le_of_mul_le_mul_left this hLpos
  have hkstI : kst ∈ I := (Finset.mem_erase.1 hkst).2
  have hkstπ : kst ≠ π := (Finset.mem_erase.1 hkst).1
  have hCkW : C kst ⊆ W := (hF.Cne kst hkstI).2
  have hCπW : C π ⊆ W := (hF.Cne π hπ).2
  set Cst : Finset ℝ := E1088.dists (S ∪ B) ∪ B.image (β π) ∪ B.image (β kst) with hCst
  let ι := Fin (3 * K - 1) ⊕ (ℝ ⊕ ℝ^d)
  let lam0 : ℝ^d → Fin (3 * K - 1) → ℝ := fun c i =>
    if hi : (i : ℕ) < (Λ0 c).card then ((Λ0 c).equivFin.symm ⟨i, hi⟩ : ℝ) else 0
  let colF : ι → ℝ^d → ℝ := fun t => match t with
    | Sum.inl i => fun c => lam0 c i ^ 2
    | Sum.inr (Sum.inl v) => fun _ => v ^ 2
    | Sum.inr (Sum.inr s) => fun c => Dist.dist c s ^ 2
  let J : Finset ι := (Finset.univ : Finset (Fin (3 * K - 1))).disjSum (Cst.disjSum S)
  have hSB : (S ∪ B).card = r + B.card := by
    rw [Finset.card_union_of_disjoint hF.F1.1, hc.card]
  have hJP : J.card + S.card ≤ E1088.ksl r B.card K := by
    have hJc : J.card = (3 * K - 1) + (Cst.card + S.card) := by
      simp only [J]; rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    rw [hJc]
    have h1 : Cst.card ≤ (r + B.card).choose 2 + B.card + B.card := by
      rw [hCst]
      have e1 := Finset.card_union_le (E1088.dists (S ∪ B) ∪ B.image (β π)) (B.image (β kst))
      have e2 := Finset.card_union_le (E1088.dists (S ∪ B)) (B.image (β π))
      have e3 := E1088.card_dists_le (S ∪ B)
      have e4 := Finset.card_image_le (s := B) (f := β π)
      have e5 := Finset.card_image_le (s := B) (f := β kst)
      rw [hSB] at e3
      omega
    rw [hc.card]; unfold E1088.ksl; omega
  have hfew : ∀ c ∈ Zk kst, 16 * (D + 2) ^ (J.card + S.card) *
      ((C kst).filter fun x => (∀ i ∈ J, ‖x - c‖ ^ 2 ≠ colF i c) ∧
        ∀ s ∈ S, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2).card ≤ (C kst).card := by
    intro c hcZ
    obtain ⟨hcZb, hcA⟩ := Finset.mem_filter.1 hcZ
    have hcπ : c ∈ C π := (E1088.mem_slBad.1 hcZb).1
    have hcW : c ∈ W := hCπW hcπ
    set θ : ℝ := (C kst).card / θinv with hθ
    have hθpos : 0 < θinv := by linarith
    have hθσ : σ ≤ θ := by
      rw [hθ, le_div_iff₀ hθpos]
      have := hMk kst hkstI
      nlinarith
    have hVsub : C kst ⊆ W.erase c := fun x hx => Finset.mem_erase.2 ⟨fun e =>
      E1088.family_classes_disjoint hF hkstI hπ hkstπ hx (e ▸ hcπ), hCkW hx⟩
    have hHRc := hHR c hcW (C kst) hVsub θ hθσ
    have hsub : ((C kst).filter fun x => (∀ i ∈ J, ‖x - c‖ ^ 2 ≠ colF i c) ∧
        ∀ s ∈ S, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2) ⊆ E1088.hrSet S (C kst) c θ := by
      intro x hx
      obtain ⟨hxC, hJ, hP⟩ := Finset.mem_filter.1 hx
      have hxc : ‖x - c‖ = Dist.dist x c := (dist_eq_norm x c).symm
      have hnot : ∀ v : ℝ, ∀ i ∈ J, colF i c = v ^ 2 → Dist.dist x c ≠ v := by
        intro v i hi he hv
        exact hJ i hi (by rw [hxc, hv, he])
      have hΛ : Dist.dist x c ∉ Λ0 c := by
        intro hm
        set j := (Λ0 c).equivFin ⟨Dist.dist x c, hm⟩
        have hj : (j : ℕ) < 3 * K - 1 := by
          have := hsize c hcZb; have := j.2; omega
        refine hnot (Dist.dist x c) (Sum.inl ⟨j, hj⟩) (Finset.inl_mem_disjSum.2 (Finset.mem_univ _)) ?_ rfl
        simp only [colF, lam0, dif_pos j.2]
        simp [j]
      have hCstm : ∀ v ∈ Cst, Dist.dist x c ≠ v := fun v hv =>
        hnot v (Sum.inr (Sum.inl v)) (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hv)) rfl
      have hΦ : Dist.dist x c ∉ E1088.dists (S ∪ B) ∪ B.image (β π) ∪ S.image (Dist.dist c) := by
        intro hm
        rcases Finset.mem_union.1 hm with hm | hm
        · exact hCstm _ (Finset.mem_union_left _ hm) rfl
        · obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hm
          exact hnot (Dist.dist c s) (Sum.inr (Sum.inr s)) (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 hs))
            rfl hse.symm
      have hβk : Dist.dist x c ∉ B.image (β kst) := fun hm => hCstm _ (Finset.mem_union_right _ hm) rfl
      have hbis : ∀ s ∈ S, Dist.dist x c ≠ Dist.dist x s := fun s hs h => hP s hs (by
        rw [hxc, h, dist_eq_norm])
      have hthr : θinv * ((C kst).filter fun y => Dist.dist y c = Dist.dist x c).card < (C kst).card := by
        by_contra hge
        push Not at hge
        have hmemN : Dist.dist x c ∈ N c kst := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, hxC, rfl⟩, hΦ, hβk, hge⟩
        exact hΛ (hcover c hcZb kst hkst hcA hmemN)
      refine Finset.mem_filter.2 ⟨hxC, ?_, hbis, ?_⟩
      · intro hm
        rcases Finset.mem_union.1 hm with hm | hm
        · exact hΦ (Finset.mem_union_left _ (Finset.mem_union_left _ (E1088.dists_mono Finset.subset_union_left hm)))
        · exact hΦ (Finset.mem_union_right _ hm)
      · rw [hθ, lt_div_iff₀ hθpos]; linarith
    have h1 := Finset.card_le_card hsub
    have h2 : ((((C kst).filter fun x => (∀ i ∈ J, ‖x - c‖ ^ 2 ≠ colF i c) ∧
        ∀ s ∈ S, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2).card : ℕ) : ℝ) ≤ Γ' * θ :=
      (by exact_mod_cast h1 : _ ≤ ((hrSet S (C kst) c θ).card : ℝ)).trans hHRc
    have hpow : ((D + 2 : ℕ) : ℝ) ^ (J.card + S.card) ≤ a ^ E1088.ksl r B.card K :=
      pow_le_pow_right₀ ha1 hJP
    have : ((16 * (D + 2) ^ (J.card + S.card) * ((C kst).filter fun x =>
        (∀ i ∈ J, ‖x - c‖ ^ 2 ≠ colF i c) ∧ ∀ s ∈ S, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2).card : ℕ) : ℝ) ≤
        (C kst).card := by
      push_cast
      have e : Γ' * θ * (16 * a ^ E1088.ksl r B.card K) = (C kst).card := by
        rw [hθ, hθdef]; field_simp
      have h0 : (0 : ℝ) ≤ (((C kst).filter fun x => (∀ i ∈ J, ‖x - c‖ ^ 2 ≠ colF i c) ∧
        ∀ s ∈ S, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2).card : ℝ) := Nat.cast_nonneg _
      have hpow' : ((D : ℝ) + 2) ^ (J.card + S.card) ≤ a ^ E1088.ksl r B.card K := by
        rw [ha] at hpow ⊢; push_cast at hpow ⊢; exact hpow
      calc 16 * ((D : ℝ) + 2) ^ (J.card + S.card) * (((C kst).filter fun x =>
            (∀ i ∈ J, ‖x - c‖ ^ 2 ≠ colF i c) ∧ ∀ s ∈ S, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2).card : ℝ)
          ≤ 16 * a ^ E1088.ksl r B.card K * (Γ' * θ) := by gcongr
        _ = (C kst).card := by rw [← e]; ring
    exact_mod_cast this
  have hbig : 2 * LRc * h < (C kst).card := by
    have h1 := hMk kst hkstI
    have e1 : 1 ≤ θinv * (2 * n * (n + K)) := by nlinarith
    have e2 : σ ≤ θinv * (2 * n * (n + K) * σ) := by nlinarith
    linarith
  have hZk := E1088.gl_lr_or n D h X hX.dim hX.half (C kst) (Zk kst) (hCkW.trans hc.subW)
    (fun c hc' => hc.subW (hCπW (E1088.mem_slBad.1 (Finset.mem_filter.1 hc').1).1)) J colF S
    (hJP.trans hk) hfew hbig
  have : (Zbad.card : ℝ) ≤ 2 * (Zk kst).card := by exact_mod_cast havg
  linarith

private theorem E1088.slicing_lemma_proved (n : ℕ) (hn : 6 ≤ n) (d D h r K : ℕ) (hr : r ≤ n - 6) (hK : 1 ≤ K)
    (X : Finset (ℝ^d)) (hX : E1088.Ambient n D h X) (S W : Finset (ℝ^d)) (σ Γ' : ℝ)
    (hc : E1088.Config X S W r σ) (hσ : E1088.smin n D h ≤ σ) (hΓ' : 1 ≤ Γ') (hHR : E1088.HRholds S W σ Γ')
    (B : Finset (ℝ^d)) (I : Finset ℕ) (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ)
    (hF : E1088.RainbowFamily S W B I C β) (hB1 : 1 ≤ B.card) (hB2 : B.card ≤ n - 5 - r)
    (hI : 6 * K ≤ I.card) (hk : E1088.ksl r B.card K ≤ E1088.kstar n) (M : ℝ)
    (hMk : ∀ k ∈ I, M ≤ (C k).card)
    (hMsl : 2 * n * (n + K) * σ * (16 * Γ' * ((D + 2 : ℕ) : ℝ) ^ E1088.ksl r B.card K) ≤ M) :
    ∃ c ∈ I.biUnion C, ∃ I' ⊆ I, I'.card = K ∧ ∃ (C' : ℕ → Finset (ℝ^d)) (β' : ℕ → ℝ^d → ℝ),
      (∀ k ∈ I', C' k ⊆ C k) ∧ E1088.RainbowFamily S W (Insert.insert c B) I' C' β' ∧
      ∀ k ∈ I', M / (2 * (16 * Γ' * ((D + 2 : ℕ) : ℝ) ^ E1088.ksl r B.card K)) ≤ (C' k).card := by
  classical
  obtain ⟨π, hπ⟩ : I.Nonempty := by rw [← Finset.card_pos]; omega
  set a : ℝ := ((D + 2 : ℕ) : ℝ) with ha
  have ha1 : 1 ≤ a := by rw [ha]; exact_mod_cast (show 1 ≤ D + 2 by omega)
  set θinv := 16 * Γ' * a ^ E1088.ksl r B.card K with hθdef
  have hθ16 : 16 ≤ θinv := by
    have : 1 ≤ a ^ E1088.ksl r B.card K := one_le_pow₀ ha1
    rw [hθdef]; nlinarith
  have hθpos : 0 < θinv := by linarith
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans hσ
  have hnK : (1 : ℝ) ≤ 2 * n * (n + K) := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hMσ : θinv * (2 * n * (n + K) * σ) ≤ M := by
    have e : θinv * (2 * n * (n + K) * σ) =
        2 * n * (n + K) * σ * (16 * Γ' * ((D + 2 : ℕ) : ℝ) ^ E1088.ksl r B.card K) := by
      rw [hθdef, ha]; ring
    rw [e]; exact hMsl
  have hσM : σ ≤ M := by
    have e1 : 1 ≤ θinv * (2 * n * (n + K)) := by nlinarith
    nlinarith
  set LRc := E1088.LRcost (E1088.kstar n) (D + 2) with hLRc
  have hLR1 : 1 ≤ LRc := E1088.one_le_LRcost _ _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hsmin : 4 * LRc * h < E1088.smin n D h := by
    unfold E1088.smin
    have h4 : (16 : ℝ) ≤ 4 ^ (n + 1) := by
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e : 16 * LRc * (h + 1) ≤ 4 ^ (n + 1) * LRc * (h + 1) := by gcongr
    nlinarith
  have hbad := E1088.bad_centres n d D h r K X hX S W σ Γ' hc hσ hΓ' hHR B I C β hF hI hK hk M hMk
    hMsl π hπ
  rw [← ha, ← hθdef] at hbad
  set L := I.erase π with hL
  set N := E1088.slNbr S B C β π θinv with hN
  have hlt : (E1088.slBad S B C β π θinv L K).card < (C π).card := by
    have h1 := hMk π hπ
    have : ((E1088.slBad S B C β π θinv L K).card : ℝ) < (C π).card := by linarith
    exact_mod_cast this
  obtain ⟨c, hcπ, hcgood⟩ : ∃ c ∈ C π, c ∉ E1088.slBad S B C β π θinv L K := by
    by_contra hcon
    push Not at hcon
    exact absurd (Finset.card_le_card fun x hx => hcon x hx) (not_le.2 hlt)
  have hmatch : ¬ ∀ Mt, E1088.IsSlMatch L (N c) Mt → Mt.card < 3 * K :=
    fun hall => hcgood (E1088.mem_slBad.2 ⟨hcπ, hall⟩)
  push Not at hmatch
  obtain ⟨Mt, hMt, hMtc⟩ := hmatch
  obtain ⟨Mt', hMt'sub, hMt'c⟩ := Finset.exists_subset_card_eq hMtc
  have hMt'1 : ∀ q ∈ Mt', q.1 ∈ L ∧ q.2 ∈ N c q.1 := fun q hq => hMt.1 q (hMt'sub hq)
  have hMt'2 : ∀ q ∈ Mt', ∀ q' ∈ Mt', q.1 = q'.1 ∨ q.2 = q'.2 → q = q' :=
    fun q hq q' hq' => hMt.2 q (hMt'sub hq) q' (hMt'sub hq')
  set I1 := Mt'.image Prod.fst with hI1
  have hI1c : I1.card = 3 * K := by
    rw [hI1, Finset.card_image_of_injOn (fun q hq q' hq' h => hMt'2 q hq q' hq' (Or.inl h)), hMt'c]
  let lam : ℕ → ℝ := fun k => if hk : ∃ q ∈ Mt', q.1 = k then (Classical.choose hk).2 else 0
  have hlam : ∀ k ∈ I1, (k, lam k) ∈ Mt' := by
    intro k hk
    have hex : ∃ q ∈ Mt', q.1 = k := by
      obtain ⟨q, hq, hqk⟩ := Finset.mem_image.1 hk; exact ⟨q, hq, hqk⟩
    obtain ⟨hq, hqk⟩ := Classical.choose_spec hex
    simp only [lam, dif_pos hex]
    have : (k, (Classical.choose hex).2) = Classical.choose hex := by
      ext
      · exact hqk.symm
      · rfl
    rw [this]; exact hq
  have hlamN : ∀ k ∈ I1, k ∈ L ∧ lam k ∈ N c k := fun k hk => hMt'1 _ (hlam k hk)
  have hlaminj : ∀ k ∈ I1, ∀ k' ∈ I1, lam k = lam k' → k = k' := fun k hk k' hk' h =>
    (Prod.ext_iff.1 (hMt'2 _ (hlam k hk) _ (hlam k' hk') (Or.inr h))).1
  have hout : ∀ k ∈ I1, (I1.filter fun k' => k' ≠ k ∧ lam k ∈ B.image (β k')).card ≤ 1 := by
    intro k hk
    refine Finset.card_le_one.2 fun k1 hk1 k2 hk2 => ?_
    obtain ⟨hk1I, -, hm1⟩ := Finset.mem_filter.1 hk1
    obtain ⟨hk2I, -, hm2⟩ := Finset.mem_filter.1 hk2
    obtain ⟨b1, hb1, he1⟩ := Finset.mem_image.1 hm1
    obtain ⟨b2, hb2, he2⟩ := Finset.mem_image.1 hm2
    have hk1I' := (Finset.mem_erase.1 (hlamN k1 hk1I).1).2
    have hk2I' := (Finset.mem_erase.1 (hlamN k2 hk2I).1).2
    exact (hF.F3.1 k1 hk1I' k2 hk2I' b1 hb1 b2 hb2 (he1.trans he2.symm)).1
  obtain ⟨I', hI'I1, hI'c, hindep⟩ := E1088.conflict_free I1 K hI1c lam (fun k => B.image (β k)) hout
  have hI'L : I' ⊆ L := fun k hk => (hlamN k (hI'I1 hk)).1
  have hedge : ∀ k ∈ I', lam k ∈ (C k).image (fun x => Dist.dist x c) ∧
      lam k ∉ E1088.dists (S ∪ B) ∪ B.image (β π) ∪ S.image (Dist.dist c) ∧ lam k ∉ B.image (β k) ∧
      ((C k).card : ℝ) ≤ θinv * ((C k).filter fun x => Dist.dist x c = lam k).card := by
    intro k hk
    have := (hlamN k (hI'I1 hk)).2
    simp only [hN, E1088.slNbr, Finset.mem_filter] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have hpos : ∀ k ∈ I', 0 < lam k := by
    intro k hk
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (hedge k hk).1
    have hkI := (Finset.mem_erase.1 (hI'L hk)).2
    have hkπ := (Finset.mem_erase.1 (hI'L hk)).1
    rw [← hxe]
    exact dist_pos.2 fun e => E1088.family_classes_disjoint hF hkI hπ hkπ hx (e ▸ hcπ)
  have hrn : (r : ℝ) * (r + K) ≤ n * (n + K) := by
    have : (r : ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith
  have hfilt : ∀ k ∈ I', 2 * n * (n + K) * σ ≤ ((C k).filter fun x => Dist.dist x c = lam k).card := by
    intro k hk
    have h1 := (hedge k hk).2.2.2
    have h2 := hMk k ((Finset.mem_erase.1 (hI'L hk)).2)
    have : θinv * (2 * n * (n + K) * σ) ≤ θinv * ((C k).filter fun x => Dist.dist x c = lam k).card := by
      linarith
    exact le_of_mul_le_mul_left this hθpos
  have hn0 : (0 : ℝ) < n * (n + K) := by
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  obtain ⟨C', β', hF', hsub, hcard⟩ := E1088.new_family X S W B r σ hc I C β hF π hπ c hcπ I' hI'L
    lam (fun k hk k' hk' h => hlaminj k (hI'I1 hk) k' (hI'I1 hk') h)
    (fun k hk => (hedge k hk).2.1) (fun k hk => (hedge k hk).2.2.1)
    (fun k hk k' hk' hne => hindep k hk k' hk' hne) hpos
    (fun k hk => by
      have := hfilt k hk
      rw [hI'c]
      nlinarith)
  refine ⟨c, Finset.mem_biUnion.2 ⟨π, hπ, hcπ⟩, I', fun k hk => (Finset.mem_erase.1 (hI'L hk)).2, hI'c,
    C', β', hsub, hF', fun k hk => ?_⟩
  have h1 := hcard k hk
  rw [hI'c] at h1
  have h2 := (hedge k hk).2.2.2
  have h3 := hMk k ((Finset.mem_erase.1 (hI'L hk)).2)
  have hdiv : M / (2 * θinv) ≤ ((C k).filter fun x => Dist.dist x c = lam k).card - r * (r + K) * σ := by
    rw [div_le_iff₀ (by positivity)]
    set F : ℝ := (((C k).filter fun x => Dist.dist x c = lam k).card : ℝ) with hFdef
    have s1 : M ≤ θinv * F := h3.trans h2
    have s2 : θinv * (2 * ((r : ℝ) * (r + K)) * σ) ≤ θinv * (2 * n * (n + K) * σ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hθpos.le
    have e : (F - r * (r + K) * σ) * (2 * θinv) =
        2 * (θinv * F) - θinv * (2 * ((r : ℝ) * (r + K)) * σ) := by ring
    rw [e]; linarith
  linarith

private theorem E1088.rainbow_insert_one {d : ℕ} (T : Finset (ℝ^d)) (x : ℝ^d) (hT : E1088.Rainbow T) (hxT : x ∉ T)
    (hinj : ∀ y ∈ T, ∀ y' ∈ T, Dist.dist x y = Dist.dist x y' → y = y')
    (hout : ∀ y ∈ T, Dist.dist x y ∉ E1088.dists T) : E1088.Rainbow (Insert.insert x T) := by
  intro a ha a' ha' c hc c' hc' hne hne' hd
  rcases Finset.mem_insert.1 ha with ea | ea <;> rcases Finset.mem_insert.1 ha' with ea' | ea' <;>
    rcases Finset.mem_insert.1 hc with ec | ec <;> rcases Finset.mem_insert.1 hc' with ec' | ec'
  all_goals first
    | exact absurd (ea.trans ea'.symm) hne
    | exact absurd (ec.trans ec'.symm) hne'
    | skip
  · rw [ea, ec] at hd; exact Or.inl ⟨ea.trans ec.symm, hinj _ ea' _ ec' hd⟩
  · rw [ea, ec', dist_comm c x] at hd; exact Or.inr ⟨ea.trans ec'.symm, hinj _ ea' _ ec hd⟩
  · rw [ea] at hd; exact absurd (hd ▸ E1088.mem_dists ec ec' hne') (hout _ ea')
  · rw [ea', ec, dist_comm a x] at hd; exact Or.inr ⟨hinj _ ea _ ec' hd, ea'.trans ec.symm⟩
  · rw [ea', ec', dist_comm a x, dist_comm c x] at hd
    exact Or.inl ⟨hinj _ ea _ ec hd, ea'.trans ec'.symm⟩
  · rw [ea', dist_comm a x] at hd; exact absurd (hd ▸ E1088.mem_dists ec ec' hne') (hout _ ea)
  · rw [ec] at hd; exact absurd (hd.symm ▸ E1088.mem_dists ea ea' hne) (hout _ ec')
  · rw [ec', dist_comm c x] at hd; exact absurd (hd.symm ▸ E1088.mem_dists ea ea' hne) (hout _ ec)
  · exact hT a ea a' ea' c ec c' ec' hne hne' hd

private theorem E1088.RainbowFamily.restrict {d : ℕ} {S W B : Finset (ℝ^d)} {I I' : Finset ℕ} {C : ℕ → Finset (ℝ^d)}
    {β : ℕ → ℝ^d → ℝ} (hF : E1088.RainbowFamily S W B I C β) (h : I' ⊆ I) :
    E1088.RainbowFamily S W B I' C β :=
  ⟨hF.Bne, hF.F1, fun k hk => hF.Cne k (h hk), fun k hk => hF.F2 k (h hk),
    ⟨fun k hk k' hk' => hF.F3.1 k (h hk) k' (h hk'), fun k hk => hF.F3.2 k (h hk)⟩,
    fun k hk => hF.F4 k (h hk), fun k hk x hx s hs k' hk' => hF.F5 k (h hk) x hx s hs k' (h hk')⟩

private theorem E1088.gl_lr_or_avg {d : ℕ} {ι : Type*} [DecidableEq ι] (n D h : ℕ) (X : Finset (ℝ^d))
    (hD : E1088.affDim X ≤ D) (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h)
    (R0 C0 : Finset (ℝ^d)) (hR0 : R0 ⊆ X) (hC0 : C0 ⊆ X) (J : Finset ι)
    (colF : ι → ℝ^d → ℝ) (P : Finset (ℝ^d)) (hk : J.card + P.card ≤ E1088.kstar n)
    (htot : 16 * (D + 2) ^ (J.card + P.card) *
      ((R0 ×ˢ C0).filter fun q => (∀ i ∈ J, ‖q.1 - q.2‖ ^ 2 ≠ colF i q.2) ∧
        ∀ s ∈ P, ‖q.1 - q.2‖ ^ 2 ≠ ‖q.1 - s‖ ^ 2).card ≤ R0.card * C0.card)
    (hbig : 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h < R0.card) :
    (C0.card : ℝ) ≤ 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h := by
  classical
  set k := J.card + P.card with hkdef
  set LRc := E1088.LRcost (E1088.kstar n) (D + 2) with hLRc
  have hLR1 : 1 ≤ LRc := E1088.one_le_LRcost _ _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  rcases C0.eq_empty_or_nonempty with hCe | hCne
  · rw [hCe, Finset.card_empty, Nat.cast_zero]; positivity
  have hRne : R0.Nonempty := by
    rw [← Finset.card_pos]; have : (0 : ℝ) < R0.card := by nlinarith
    exact_mod_cast this
  let B : ℝ^d → ℝ^d → ℝ := fun x c =>
    (∏ i ∈ J, (‖x - c‖ ^ 2 - colF i c)) * ∏ s ∈ P, (‖x - c‖ ^ 2 - ‖x - s‖ ^ 2)
  have hBzero : ∀ x c, B x c ≠ 0 → (∀ i ∈ J, ‖x - c‖ ^ 2 ≠ colF i c) ∧
      ∀ s ∈ P, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2 := by
    intro x c hB
    simp only [B, ne_eq, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at hB
    exact ⟨fun i hi h => hB.1 i hi (by rw [h]; ring),
      fun s hs h => hB.2 s hs (by rw [h]; ring)⟩
  have hrank : E1088.rankOn B R0 C0 ≤ (D + 2) ^ k := by
    unfold E1088.rankOn
    let F : ι ⊕ ℝ^d → ℝ^d → ℝ^d → ℝ := fun t => match t with
      | Sum.inl i => fun x c => ‖x - c‖ ^ 2 - 0 - colF i c
      | Sum.inr s => fun x c => ‖x - c‖ ^ 2 - ‖x - s‖ ^ 2 - 0
    have hB : (Matrix.of fun (x : R0) (c : C0) => B x c) =
        Matrix.of fun (x : R0) (c : C0) => ∏ t ∈ J.disjSum P, F t x c := by
      ext x c
      simp only [Matrix.of_apply, B, Finset.prod_disjSum, F, sub_zero]
    rw [hB]
    refine (E1088.rank_finset_prod_le (J.disjSum P) (fun t => Matrix.of fun (x : R0) (c : C0) =>
      F t x c)).trans ?_
    calc ∏ t ∈ J.disjSum P, (Matrix.of fun (x : R0) (c : C0) => F t x c).rank
        ≤ ∏ _t ∈ J.disjSum P, (D + 2) := by
          refine Finset.prod_le_prod' fun t _ => ?_
          rcases t with i | s
          · exact E1088.rank_sqdist_le_affine X D hD (fun x : R0 => (x : ℝ^d)) (fun c : C0 => (c : ℝ^d))
              (fun x => hR0 x.2) (fun c => hC0 c.2) (fun _ => 0) (fun c => colF i c)
          · exact E1088.rank_sqdist_le_affine X D hD (fun x : R0 => (x : ℝ^d)) (fun c : C0 => (c : ℝ^d))
              (fun x => hR0 x.2) (fun c => hC0 c.2) (fun x => ‖(x : ℝ^d) - s‖ ^ 2) (fun _ => 0)
      _ = (D + 2) ^ k := by rw [Finset.prod_const, Finset.card_disjSum]
  have hsupp : 16 * (D + 2) ^ k * (E1088.supp B R0 C0).card ≤ R0.card * C0.card := by
    refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun q hq => ?_)) htot
    obtain ⟨hqRC, hq0⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2 ⟨hqRC, hBzero q.1 q.2 hq0⟩
  obtain ⟨R1, hR1, C1, hC1, c1, c2, hzero⟩ :=
    E1088.cleaning B R0 C0 ((D + 2) ^ k) (Nat.one_le_pow _ _ (by omega)) hrank hsupp
  have hR1ne : R1.Nonempty := by
    rw [← Finset.card_pos]; have := Finset.card_pos.2 hRne; omega
  have hC1ne : C1.Nonempty := by
    rw [← Finset.card_pos]; have := Finset.card_pos.2 hCne; omega
  let τ : ι ⊕ ℝ^d → E1088.TF (ℝ^d) (ℝ^d) := fun t => match t with
    | Sum.inl i => E1088.TF.col (colF i)
    | Sum.inr s => E1088.TF.row fun x => ‖x - s‖ ^ 2
  let M : ℝ^d → ℝ^d → ℝ := fun x c => ‖x - c‖ ^ 2
  have hcov : E1088.Covers M τ (J.disjSum P) R1 C1 := by
    intro x hx c hc
    have h0 := hzero x hx c hc
    simp only [B, mul_eq_zero, Finset.prod_eq_zero_iff] at h0
    rcases h0 with ⟨i, hi, hi0⟩ | ⟨s, hs, hs0⟩
    · exact ⟨Sum.inl i, Finset.inl_mem_disjSum.2 hi, by simp only [M, τ, E1088.TF.eval]; linarith⟩
    · exact ⟨Sum.inr s, Finset.inr_mem_disjSum.2 hs, by simp only [M, τ, E1088.TF.eval]; linarith⟩
  have hrankM : E1088.rankOn M R1 C1 ≤ D + 2 := by
    unfold E1088.rankOn
    have := E1088.rank_sqdist_le_affine X D hD (fun x : R1 => (x : ℝ^d)) (fun c : C1 => (c : ℝ^d))
      (fun x => hR0 (hR1 x.2)) (fun c => hC0 (hC1 c.2)) (fun _ => 0) (fun _ => 0)
    have e : (Matrix.of fun (x : R1) (c : C1) => M x c) =
        Matrix.of fun (x : R1) (c : C1) => ‖(x : ℝ^d) - c‖ ^ 2 - 0 - 0 := by
      ext; simp [M]
    rw [e]; exact this
  obtain ⟨R2, hR2, C2, hC2, t₀, -, e1, e2, hM⟩ :=
    E1088.theoremLR M τ (D + 2) (E1088.kstar n) (J.disjSum P) R1 C1 (by rw [Finset.card_disjSum]; exact hk)
      hR1ne hC1ne hrankM hcov
  have hortho : ∀ x ∈ R2, ∀ x' ∈ R2, ∀ c ∈ C2, ∀ c' ∈ C2, Inner.inner ℝ (x - x') (c - c') = 0 := by
    rcases t₀ with i | s
    · refine E1088.ortho_of_equidistant R2 C2 (fun c => Real.sqrt (colF i c)) fun x hx c hc => ?_
      have := hM x hx c hc
      simp only [M, τ, E1088.TF.eval] at this
      rw [← this, Real.sqrt_sq (norm_nonneg _)]
    · refine E1088.ortho_of_bisector R2 C2 s fun x hx c hc => ?_
      have := hM x hx c hc
      simp only [M, τ, E1088.TF.eval] at this
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this).symm
  have hRC : E1088.affDim (R2 ∪ C2) ≤ D :=
    (E1088.affDim_mono (Finset.union_subset ((hR2.trans hR1).trans hR0) ((hC2.trans hC1).trans hC0))).trans hD
  have hmin := E1088.min_affDim_le_of_ortho R2 C2 D hRC hortho
  have hc1r : (R0.card : ℝ) ≤ 2 * R1.card := by exact_mod_cast c1
  have hc2r : (C0.card : ℝ) ≤ 2 * C1.card := by exact_mod_cast c2
  rcases le_total (E1088.affDim R2) (E1088.affDim C2) with hle | hle
  · rw [min_eq_left hle] at hmin
    have hR := hh R2 ((hR2.trans hR1).trans hR0) hmin
    have : (R2.card : ℝ) ≤ h := by exact_mod_cast hR
    have : (R0.card : ℝ) ≤ 2 * LRc * h := by
      calc (R0.card : ℝ) ≤ 2 * R1.card := hc1r
        _ ≤ 2 * (LRc * R2.card) := by linarith
        _ ≤ 2 * LRc * h := by nlinarith
    linarith
  · rw [min_eq_right hle] at hmin
    have hC := hh C2 ((hC2.trans hC1).trans hC0) hmin
    have : (C2.card : ℝ) ≤ h := by exact_mod_cast hC
    calc (C0.card : ℝ) ≤ 2 * C1.card := hc2r
      _ ≤ 2 * (LRc * C2.card) := by linarith
      _ ≤ 2 * LRc * h := by nlinarith

private def E1088.CoreCtx {d : ℕ} (n D h r : ℕ) (X S W : Finset (ℝ^d)) (σ Γ' : ℝ) (B : Finset (ℝ^d))
    (I : Finset ℕ) (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ) : Prop :=
  (5 ≤ n) ∧
  (r ≤ n - 5) ∧
  (E1088.Ambient n D h X) ∧
  (E1088.Config X S W r σ) ∧
  (E1088.smin n D h ≤ σ) ∧
  (1 ≤ Γ') ∧
  (E1088.HRholds S W σ Γ') ∧
  (E1088.RainbowFamily S W B I C β) ∧
  (B ⊆ X) ∧
  (B.card = n - 4 - r)

private theorem E1088.CoreCtx.hn {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    5 ≤ n := self.1

private theorem E1088.CoreCtx.hr {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    r ≤ n - 5 := self.2.1

private theorem E1088.CoreCtx.amb {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    E1088.Ambient n D h X := self.2.2.1

private theorem E1088.CoreCtx.conf {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    E1088.Config X S W r σ := self.2.2.2.1

private theorem E1088.CoreCtx.hσ {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    E1088.smin n D h ≤ σ := self.2.2.2.2.1

private theorem E1088.CoreCtx.hΓ {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    1 ≤ Γ' := self.2.2.2.2.2.1

private theorem E1088.CoreCtx.hHR {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    E1088.HRholds S W σ Γ' := self.2.2.2.2.2.2.1

private theorem E1088.CoreCtx.fam {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    E1088.RainbowFamily S W B I C β := self.2.2.2.2.2.2.2.1

private theorem E1088.CoreCtx.BX {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    B ⊆ X := self.2.2.2.2.2.2.2.2.1

private theorem E1088.CoreCtx.hB {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ} (self : E1088.CoreCtx n D h r X S W σ Γ' B I C β) :
    B.card = n - 4 - r := self.2.2.2.2.2.2.2.2.2

private noncomputable def E1088.coreT {d : ℕ} (S B : Finset (ℝ^d)) (a1 a2 : ℝ^d) : Finset (ℝ^d) := Insert.insert a1 (Insert.insert a2 (S ∪ B))

private noncomputable def E1088.Hyp {d : ℕ} (S : Finset (ℝ^d)) (a1 a2 x : ℝ^d) : Prop :=
  ∃ s ∈ S, Dist.dist x s = Dist.dist x a1 ∨ Dist.dist x s = Dist.dist x a2

private noncomputable def E1088.smRadii {d : ℕ} (S : Finset (ℝ^d)) (a1 a2 : ℝ^d) : Finset ℝ :=
  S.image (Dist.dist a1) ∪ S.image (Dist.dist a2) ∪ {Dist.dist a1 a2}

private noncomputable def E1088.Sm {d : ℕ} (S : Finset (ℝ^d)) (a1 a2 x : ℝ^d) : Prop :=
  ∃ s ∈ S, Dist.dist x s ∈ E1088.smRadii S a1 a2

private noncomputable def E1088.LamK {d : ℕ} (S B : Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ) (k : ℕ) (a1 a2 x : ℝ^d) : Prop :=
  Dist.dist x a1 ∈ E1088.dists (E1088.coreT S B a1 a2) ∪ B.image (β k) ∨
    Dist.dist x a2 ∈ E1088.dists (E1088.coreT S B a1 a2) ∪ B.image (β k) ∨ Dist.dist x a1 = Dist.dist x a2 ∨ E1088.Hyp S a1 a2 x

private theorem E1088.dists_coreT_subset {d : ℕ} (S B : Finset (ℝ^d)) (a1 a2 : ℝ^d) :
    E1088.dists (E1088.coreT S B a1 a2) ⊆
      E1088.dists (S ∪ B) ∪ (S ∪ B).image (Dist.dist a2) ∪ (Insert.insert a2 (S ∪ B)).image (Dist.dist a1) := by
  intro v hv
  rcases Finset.mem_union.1 (E1088.dists_insert_subset _ a1 hv) with h | h
  · rcases Finset.mem_union.1 (E1088.dists_insert_subset _ a2 h) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  · exact Finset.mem_union_right _ h

private theorem E1088.core_step0 {d : ℕ} {S W B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)}
    {β : ℕ → ℝ^d → ℝ} (hF : E1088.RainbowFamily S W B I C β) {l m k : ℕ} (hl : l ∈ I) (hm : m ∈ I)
    (hk : k ∈ I) (hkl : k ≠ l) (hkm : k ≠ m) {a1 a2 : ℝ^d} (ha1 : a1 ∈ C l) (ha2 : a2 ∈ C m)
    (hT : E1088.Rainbow (E1088.coreT S B a1 a2)) (hβ : Disjoint (B.image (β k)) (E1088.dists (E1088.coreT S B a1 a2)))
    {x : ℝ^d} (hx : x ∈ C k) (hng : ¬ E1088.Rainbow (Insert.insert x (E1088.coreT S B a1 a2))) :
    E1088.LamK S B β k a1 a2 x ∨ E1088.Sm S a1 a2 x := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hL, hSm⟩ := hcon
  simp only [E1088.LamK, not_or] at hL
  obtain ⟨hL1, hL2, hL12, hHyp⟩ := hL
  simp only [E1088.Hyp, not_exists, not_and, not_or] at hHyp
  simp only [E1088.Sm, not_exists, not_and] at hSm
  obtain ⟨hxSB, hxR⟩ := hF.F4 k hk x hx
  have hxa1 : x ≠ a1 := fun e => E1088.family_classes_disjoint hF hk hl hkl hx (e ▸ ha1)
  have hxa2 : x ≠ a2 := fun e => E1088.family_classes_disjoint hF hk hm hkm hx (e ▸ ha2)
  have hxT : x ∉ E1088.coreT S B a1 a2 := by
    simp only [E1088.coreT, Finset.mem_insert, not_or]; exact ⟨hxa1, hxa2, hxSB⟩
  have hSBinj : ∀ y ∈ S ∪ B, ∀ y' ∈ S ∪ B, Dist.dist x y = Dist.dist x y' → y = y' := by
    intro y hy y' hy' h
    have hxy : x ≠ y := fun e => hxSB (e ▸ hy)
    have hxy' : x ≠ y' := fun e => hxSB (e ▸ hy')
    rcases hxR x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self _ _) y'
      (Finset.mem_insert_of_mem hy') hxy hxy' h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact absurd h1 hxy'
  have hxb : ∀ b ∈ B, Dist.dist x b ∈ B.image (β k) := fun b hb =>
    Finset.mem_image.2 ⟨b, hb, (hF.F2 k hk x hx b hb).symm⟩
  refine hng (E1088.rainbow_insert_one _ x hT hxT ?_ ?_)
  · intro y hy y' hy' h
    simp only [E1088.coreT, Finset.mem_insert] at hy hy'
    rcases hy with rfl | rfl | hy <;> rcases hy' with rfl | rfl | hy'
    · rfl
    · exact absurd h hL12
    · rcases Finset.mem_union.1 hy' with hs | hb
      · exact absurd h.symm ((hHyp _ hs).1)
      · exact absurd (h ▸ hxb y' hb) (fun hm' => hL1 (Finset.mem_union_right _ hm'))
    · exact absurd h.symm hL12
    · rfl
    · rcases Finset.mem_union.1 hy' with hs | hb
      · exact absurd h.symm ((hHyp _ hs).2)
      · exact absurd (h ▸ hxb y' hb) (fun hm' => hL2 (Finset.mem_union_right _ hm'))
    · rcases Finset.mem_union.1 hy with hs | hb
      · exact absurd h ((hHyp _ hs).1)
      · exact absurd (h.symm ▸ hxb y hb) (fun hm' => hL1 (Finset.mem_union_right _ hm'))
    · rcases Finset.mem_union.1 hy with hs | hb
      · exact absurd h ((hHyp _ hs).2)
      · exact absurd (h.symm ▸ hxb y hb) (fun hm' => hL2 (Finset.mem_union_right _ hm'))
    · exact hSBinj y hy y' hy' h
  · intro y hy hmem
    simp only [E1088.coreT, Finset.mem_insert] at hy
    rcases hy with rfl | rfl | hy
    · exact hL1 (Finset.mem_union_left _ hmem)
    · exact hL2 (Finset.mem_union_left _ hmem)
    rcases Finset.mem_union.1 hy with hs | hb
    ·
      rcases Finset.mem_union.1 (E1088.dists_coreT_subset S B a1 a2 hmem) with h | h
      · rcases Finset.mem_union.1 h with h | h
        ·
          obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 h
          obtain ⟨hq1, hq2, hq12⟩ := Finset.mem_offDiag.1 hq
          have hxy : x ≠ y := fun e => hxSB (e ▸ Finset.mem_union_left _ hs)
          rcases hxR x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem (Finset.mem_union_left _ hs)) q.1
            (Finset.mem_insert_of_mem hq1) q.2 (Finset.mem_insert_of_mem hq2) hxy hq12 hqe.symm with
            ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hxSB (h1 ▸ hq1)
          · exact hxSB (h1 ▸ hq2)
        · obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 h
          rcases Finset.mem_union.1 hz with hzS | hzB
          · exact hSm y hs (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨z, hzS, hze⟩)))
          · rw [hF.F2 m hm a2 ha2 z hzB] at hze
            exact hF.F5 k hk x hx y hs m hm z hzB hze.symm
      · obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 h
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hSm y hs (Finset.mem_union_right _ (Finset.mem_singleton.2 hze.symm))
        rcases Finset.mem_union.1 hz with hzS | hzB
        · exact hSm y hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, hzS, hze⟩)))
        · rw [hF.F2 l hl a1 ha1 z hzB] at hze
          exact hF.F5 k hk x hx y hs l hl z hzB hze.symm
    · exact Finset.disjoint_left.1 hβ (hxb y hb) hmem

private noncomputable def E1088.CoverShape {d : ℕ} (S : Finset (ℝ^d)) (C : ℕ → Finset (ℝ^d)) (w : ℕ) (δ : ℝ) (k : ℕ)
    (a1 a2 : ℝ^d) : Prop :=
  ∃ Ω : Finset ℝ, Ω.card ≤ w ∧ ∃ Ex ⊆ C k, (Ex.card : ℝ) ≤ δ * (C k).card ∧
    ∀ x ∈ C k, Dist.dist x a1 ∈ Ω ∨ Dist.dist x a2 ∈ Ω ∨ Dist.dist x a1 = Dist.dist x a2 ∨ E1088.Hyp S a1 a2 x ∨ x ∈ Ex

private noncomputable def E1088.AltII {d : ℕ} (S B : Finset (ℝ^d)) (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ) (ε : ℝ) (k k' : ℕ)
    (a1 a2 : ℝ^d) : Prop := by
  classical
  exact (((C k').filter fun x => ¬ (E1088.LamK S B β k' a1 a2 x ∨ Dist.dist x a1 ∈ B.image (β k) ∨
    Dist.dist x a2 ∈ B.image (β k))).card : ℝ) < 2 * ε * (C k').card

private noncomputable def E1088.CovK {d : ℕ} (S B : Finset (ℝ^d)) (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ) (ε : ℝ) (k' : ℕ)
    (a1 a2 : ℝ^d) : Prop := by
  classical
  exact (((C k').filter fun x => ¬ E1088.LamK S B β k' a1 a2 x).card : ℝ) < 6 * ε * (C k').card

private theorem E1088.G1_pairs {d : ℕ} (n D h : ℕ) (X T P Q : Finset (ℝ^d)) (hfree : E1088.RainbowFree n X)
    (hD : E1088.affDim X ≤ D) (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h)
    (hTX : T ⊆ X) (hTn : T.card + 2 = n) (hT1 : T.Nonempty) (hPX : P ⊆ X) (hQX : Q ⊆ X)
    (hPQ : Disjoint P Q) (hPg : ∀ x ∈ P, x ∉ T ∧ E1088.Rainbow (Insert.insert x T))
    (hQg : ∀ x ∈ Q, x ∉ T ∧ E1088.Rainbow (Insert.insert x T)) :
    (((Q ×ˢ P).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2)).card : ℝ) ≤
      4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) * (P.card + Q.card) := by
  classical
  have hY := E1088.G1_count n D h X T (P ∪ Q) hfree hD hh hTX hTn hT1 (Finset.union_subset hPX hQX)
    (fun x hx => by rcases Finset.mem_union.1 hx with h | h; exact hPg x h; exact hQg x h)
  have hsub : ((Q ×ˢ P).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2)) ⊆
      (((P ∪ Q) ×ˢ (P ∪ Q)).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2)) := by
    intro q hq
    obtain ⟨hqQP, hd⟩ := Finset.mem_filter.1 hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hqQP
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩, hd⟩
  have hc : ((P ∪ Q).card : ℝ) = P.card + Q.card := by
    rw [Finset.card_union_of_disjoint hPQ]; push_cast; ring
  rw [← hc]
  exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hY

private theorem E1088.card_coreT {d : ℕ} {S W B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)}
    {β : ℕ → ℝ^d → ℝ} (hF : E1088.RainbowFamily S W B I C β) {l m : ℕ} (hl : l ∈ I) (hm : m ∈ I)
    (hlm : l ≠ m) {a1 a2 : ℝ^d} (ha1 : a1 ∈ C l) (ha2 : a2 ∈ C m) :
    (E1088.coreT S B a1 a2).card = (S ∪ B).card + 2 := by
  have h12 : a1 ≠ a2 := fun e => E1088.family_classes_disjoint hF hl hm hlm ha1 (e ▸ ha2)
  have h1 : a1 ∉ Insert.insert a2 (S ∪ B) := by
    simp only [Finset.mem_insert, not_or]; exact ⟨h12, (hF.F4 l hl a1 ha1).1⟩
  rw [E1088.coreT, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem (hF.F4 m hm a2 ha2).1]

private theorem E1088.core_step1 {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)}
    {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ}
    (cc : E1088.CoreCtx n D h r X S W σ Γ' B I C β) (M ε δ1 : ℝ) (hM0 : 0 < M)
    (hMk : ∀ k ∈ I, M ≤ (C k).card) (hε : 0 < ε) (hP2 : 2 * n ^ 2 * σ ≤ ε * M)
    (hδ1 : 2 * 4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) / (ε * M) + 3 * n ^ 2 * σ / M ≤ δ1)
    {l m k k' : ℕ} (hl : l ∈ I) (hm : m ∈ I) (hlm : l ≠ m) (hk : k ∈ I) (hk' : k' ∈ I)
    (hkl : k ≠ l) (hkm : k ≠ m) (hk'l : k' ≠ l) (hk'm : k' ≠ m) (hkk : k ≠ k')
    {a1 a2 : ℝ^d} (ha1 : a1 ∈ C l) (ha2 : a2 ∈ C m) (hT : E1088.Rainbow (E1088.coreT S B a1 a2))
    (hβk : Disjoint (B.image (β k)) (E1088.dists (E1088.coreT S B a1 a2)))
    (hβk' : Disjoint (B.image (β k')) (E1088.dists (E1088.coreT S B a1 a2))) :
    E1088.CoverShape S C ((n - 2) + (n - 2).choose 2 + (n - 4 - r)) δ1 k a1 a2 ∨
      E1088.AltII S B C β ε k k' a1 a2 := by
  classical
  obtain ⟨hn, hr, hX, hc, hσ, hΓ, hHR, hF, hBX, hB⟩ := cc
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans hσ
  set T := E1088.coreT S B a1 a2 with hTdef
  set μ0 := E1088.LRcost (E1088.kG n) (D + 2) * h with hμ0
  have hμ : 0 ≤ μ0 := mul_nonneg (E1088.one_le_LRcost' _ _) (Nat.cast_nonneg _)
  have hSB : (S ∪ B).card = r + (n - 4 - r) := by
    rw [Finset.card_union_of_disjoint hF.F1.1, hc.card, hB]
  have hTc : T.card = n - 2 := by rw [hTdef, E1088.card_coreT hF hl hm hlm ha1 ha2, hSB]; omega
  have hTX : T ⊆ X := by
    intro y hy
    simp only [hTdef, E1088.coreT, Finset.mem_insert] at hy
    rcases hy with rfl | rfl | hy
    · exact hc.subW ((hF.Cne l hl).2 ha1)
    · exact hc.subW ((hF.Cne m hm).2 ha2)
    · rcases Finset.mem_union.1 hy with hy | hy
      · exact hc.subX hy
      · exact hBX hy
  have hT1 : T.Nonempty := ⟨a1, Finset.mem_insert_self _ _⟩
  have hTn : T.card + 2 = n := by omega
  have hkW : C k ⊆ W := (hF.Cne k hk).2
  have hk'W : C k' ⊆ W := (hF.Cne k' hk').2
  have hnotT : ∀ j ∈ I, j ≠ l → j ≠ m → ∀ x ∈ C j, x ∉ T := by
    intro j hj hjl hjm x hx hxT
    simp only [hTdef, E1088.coreT, Finset.mem_insert] at hxT
    rcases hxT with e | e | e
    · exact E1088.family_classes_disjoint hF hj hl hjl hx (e ▸ ha1)
    · exact E1088.family_classes_disjoint hF hj hm hjm hx (e ▸ ha2)
    · exact (hF.F4 j hj x hx).1 e
  have hlabT : ∀ j ∈ I, ∀ x ∈ C j, ∀ v ∈ E1088.labels T x,
      (∃ s ∈ S, v = Dist.dist x s) ∨ v ∈ B.image (β j) ∨ v = Dist.dist x a1 ∨ v = Dist.dist x a2 := by
    intro j hj x hx v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    simp only [hTdef, E1088.coreT, Finset.mem_insert] at hy
    rcases hy with rfl | rfl | hy
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases Finset.mem_union.1 hy with hs | hb
      · exact Or.inl ⟨y, hs, rfl⟩
      · exact Or.inr (Or.inl (Finset.mem_image.2 ⟨y, hb, (hF.F2 j hj x hx y hb).symm⟩))
  have hRem : ∀ R0 : Finset ℝ, (∀ t ∈ R0, 0 < t) →
      (((C k).filter fun x => ∃ s ∈ S, Dist.dist x s ∈ R0).card : ℝ) ≤ r * (R0.card * σ) := by
    intro R0 hR0
    refine le_trans ?_ (E1088.removal_bound hc R0 hR0)
    exact_mod_cast Finset.card_le_card fun x hx => by
      obtain ⟨hxC, s, hs, hxs⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hkW hxC, hxs⟩⟩
  have hsmpos : ∀ t ∈ E1088.smRadii S a1 a2, 0 < t := by
    intro t ht
    simp only [E1088.smRadii, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at ht
    rcases ht with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | rfl
    · exact dist_pos.2 fun e => (hF.F4 l hl a1 ha1).1 (Finset.mem_union_left _ (e ▸ hs))
    · exact dist_pos.2 fun e => (hF.F4 m hm a2 ha2).1 (Finset.mem_union_left _ (e ▸ hs))
    · exact dist_pos.2 fun e => E1088.family_classes_disjoint hF hl hm hlm ha1 (e ▸ ha2)
  have hsmc : (E1088.smRadii S a1 a2).card ≤ 2 * r + 1 := by
    have e1 := Finset.card_union_le (S.image (Dist.dist a1) ∪ S.image (Dist.dist a2)) {Dist.dist a1 a2}
    have e2 := Finset.card_union_le (S.image (Dist.dist a1)) (S.image (Dist.dist a2))
    have e3 := Finset.card_image_le (s := S) (f := Dist.dist a1)
    have e4 := Finset.card_image_le (s := S) (f := Dist.dist a2)
    rw [hc.card] at e3 e4
    simp only [E1088.smRadii, Finset.card_singleton] at e1 ⊢
    omega
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hSmk : ∀ j ∈ I, (((C j).filter fun x => E1088.Sm S a1 a2 x).card : ℝ) ≤ 2 * n ^ 2 * σ := by
    intro j hj
    have h1 : (((C j).filter fun x => E1088.Sm S a1 a2 x).card : ℝ) ≤
        r * ((E1088.smRadii S a1 a2).card * σ) := by
      refine le_trans ?_ (E1088.removal_bound hc _ hsmpos)
      exact_mod_cast Finset.card_le_card fun x hx => by
        obtain ⟨hxC, s, hs, hxs⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨(hF.Cne j hj).2 hxC, hxs⟩⟩
    have h2 : ((E1088.smRadii S a1 a2).card : ℝ) ≤ 2 * r + 1 := by exact_mod_cast hsmc
    have h3 : (r : ℝ) * ((E1088.smRadii S a1 a2).card * σ) ≤ r * ((2 * r + 1) * σ) := by gcongr
    have hr5 : (r : ℝ) + 5 ≤ n := by exact_mod_cast (show r + 5 ≤ n by omega)
    have hq : (r : ℝ) * (2 * r + 1) ≤ 2 * n ^ 2 := by nlinarith
    have h4 : (r : ℝ) * ((2 * r + 1) * σ) ≤ 2 * n ^ 2 * σ := by
      have := mul_le_mul_of_nonneg_right hq hσ0
      linarith [show (r : ℝ) * ((2 * r + 1) * σ) = r * (2 * r + 1) * σ by ring]
    linarith
  set P := (C k).filter fun x => E1088.Rainbow (Insert.insert x T) with hP
  set Q := (C k').filter fun x => E1088.Rainbow (Insert.insert x T) with hQ
  set Q' := Q.filter fun w => Disjoint (E1088.labels T w) (B.image (β k)) with hQ'
  have hCk'M : M ≤ (C k').card := hMk k' hk'
  have hCkM : M ≤ (C k).card := hMk k hk
  by_cases hcase : ε * (C k').card ≤ Q'.card
  · left
    have hQ'pos : (0 : ℝ) < Q'.card := lt_of_lt_of_le (mul_pos hε (lt_of_lt_of_le hM0 hCk'M)) hcase
    have hQ'ne : Q'.Nonempty := by rw [← Finset.card_pos]; exact_mod_cast hQ'pos
    set LD := (Q' ×ˢ P).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2) with hLD
    have hLDc : (LD.card : ℝ) ≤ 4 ^ (n - 2) * μ0 * ((C k).card + (C k').card) := by
      have h1 := E1088.G1_pairs n D h X T P Q' hX.free hX.dim hX.half hTX hTn hT1
        ((Finset.filter_subset _ _).trans (hkW.trans hc.subW))
        (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans (hk'W.trans hc.subW))
        (Finset.disjoint_left.2 fun x hxP hxQ => E1088.family_classes_disjoint hF hk hk' hkk
          (Finset.mem_filter.1 hxP).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hxQ).1).1)
        (fun x hx => ⟨hnotT k hk hkl hkm x (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩)
        (fun x hx => ⟨hnotT k' hk' hk'l hk'm x (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1,
          (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2⟩)
      have e1 : (P.card : ℝ) ≤ (C k).card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have e2 : (Q'.card : ℝ) ≤ (C k').card :=
        by exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      calc (LD.card : ℝ) ≤ 4 ^ (n - 2) * μ0 * (P.card + Q'.card) := h1
        _ ≤ 4 ^ (n - 2) * μ0 * ((C k).card + (C k').card) := by gcongr
    let part : ℝ^d → Finset (ℝ^d) := fun w => P.filter fun x => Disjoint (E1088.labels T w) (E1088.labels T x)
    obtain ⟨w0, hw0, hwmin⟩ := Finset.exists_min_image Q' (fun w => (part w).card) hQ'ne
    have hpart : (Q'.card : ℝ) * (part w0).card ≤ LD.card := by
      have : Q'.card * (part w0).card ≤ LD.card := by
        calc Q'.card * (part w0).card = ∑ _w ∈ Q', (part w0).card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ w ∈ Q', (part w).card := Finset.sum_le_sum hwmin
          _ = LD.card := by
              rw [hLD, Finset.card_filter, Finset.sum_product]
              exact Finset.sum_congr rfl fun w _ => by simp only [part, Finset.card_filter]
      have h' : ((Q'.card * (part w0).card : ℕ) : ℝ) ≤ LD.card := by exact_mod_cast this
      rwa [Nat.cast_mul] at h'
    have hw0Q := (Finset.mem_filter.1 hw0).1
    have hw0C : w0 ∈ C k' := (Finset.mem_filter.1 hw0Q).1
    have hw0T : w0 ∉ T := hnotT k' hk' hk'l hk'm w0 hw0C
    have hw0dis : Disjoint (E1088.labels T w0) (B.image (β k)) := (Finset.mem_filter.1 hw0).2
    set R0 := S.image (Dist.dist w0) ∪ {Dist.dist w0 a1, Dist.dist w0 a2} with hR0
    have hR0pos : ∀ t ∈ R0, 0 < t := by
      intro t ht
      simp only [hR0, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ⟨s, hs, rfl⟩ | rfl | rfl
      · exact dist_pos.2 fun e => hw0T (by simp [hTdef, E1088.coreT, e ▸ hs])
      · exact dist_pos.2 fun e => hw0T (by simp [hTdef, E1088.coreT, e])
      · exact dist_pos.2 fun e => hw0T (by simp [hTdef, E1088.coreT, e])
    have hR0c : R0.card ≤ r + 2 := by
      have e1 := Finset.card_union_le (S.image (Dist.dist w0)) {Dist.dist w0 a1, Dist.dist w0 a2}
      have e2 := Finset.card_image_le (s := S) (f := Dist.dist w0)
      have e3 : ({Dist.dist w0 a1, Dist.dist w0 a2} : Finset ℝ).card ≤ 2 := Finset.card_le_two
      rw [hc.card] at e2
      rw [hR0]; omega
    refine ⟨E1088.labels T w0 ∪ E1088.dists T ∪ B.image (β k), ?_,
      part w0 ∪ ((C k).filter fun x => ∃ s ∈ S, Dist.dist x s ∈ R0) ∪ ((C k).filter fun x => E1088.Sm S a1 a2 x),
      ?_, ?_, ?_⟩
    · have e1 := Finset.card_union_le (E1088.labels T w0 ∪ E1088.dists T) (B.image (β k))
      have e2 := Finset.card_union_le (E1088.labels T w0) (E1088.dists T)
      have e3 : (E1088.labels T w0).card ≤ T.card := Finset.card_image_le
      have e4 := E1088.card_dists_le T
      have e5 := Finset.card_image_le (s := B) (f := β k)
      rw [hTc] at e3 e4
      rw [hB] at e5
      omega
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · rcases Finset.mem_union.1 hx with hx | hx
        · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
        · exact (Finset.mem_filter.1 hx).1
      · exact (Finset.mem_filter.1 hx).1
    ·
      have h1 : ((part w0).card : ℝ) ≤ 4 ^ (n - 2) * μ0 * ((C k).card + (C k').card) / Q'.card := by
        rw [le_div_iff₀ hQ'pos]; linarith
      have h2 := hRem R0 hR0pos
      have h3 := hSmk k hk
      have hR0r : (R0.card : ℝ) ≤ r + 2 := by exact_mod_cast hR0c
      have h4 : (r : ℝ) * (R0.card * σ) ≤ r * ((r + 2) * σ) := by gcongr
      have hex : ((part w0 ∪ ((C k).filter fun x => ∃ s ∈ S, Dist.dist x s ∈ R0) ∪
          ((C k).filter fun x => E1088.Sm S a1 a2 x)).card : ℝ) ≤
          4 ^ (n - 2) * μ0 * ((C k).card + (C k').card) / Q'.card + 3 * n ^ 2 * σ := by
        have c1 := Finset.card_union_le (part w0 ∪ ((C k).filter fun x => ∃ s ∈ S, Dist.dist x s ∈ R0))
          ((C k).filter fun x => E1088.Sm S a1 a2 x)
        have c2 := Finset.card_union_le (part w0) ((C k).filter fun x => ∃ s ∈ S, Dist.dist x s ∈ R0)
        have c3 : ((part w0 ∪ ((C k).filter fun x => ∃ s ∈ S, Dist.dist x s ∈ R0) ∪
            ((C k).filter fun x => E1088.Sm S a1 a2 x)).card : ℝ) ≤ (part w0).card +
            ((C k).filter fun x => ∃ s ∈ S, Dist.dist x s ∈ R0).card +
            ((C k).filter fun x => E1088.Sm S a1 a2 x).card := by exact_mod_cast c1.trans (by omega)
        have hrn2' : (r : ℝ) * ((r + 2) * σ) ≤ n ^ 2 * σ := by
          have hr5 : (r : ℝ) + 5 ≤ n := by exact_mod_cast (show r + 5 ≤ n by omega)
          have hq : (r : ℝ) * (r + 2) ≤ n ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_right hq hσ0
          linarith [show (r : ℝ) * ((r + 2) * σ) = r * (r + 2) * σ by ring]
        linarith only [c3, h1, h2, h3, h4, hrn2']
      have hCkpos : (0 : ℝ) < (C k).card := lt_of_lt_of_le hM0 hCkM
      have hfrac : 4 ^ (n - 2) * μ0 * ((C k).card + (C k').card) / Q'.card ≤
          2 * 4 ^ (n - 2) * μ0 / (ε * M) * (C k).card := by
        have hA : (0 : ℝ) ≤ 4 ^ (n - 2) * μ0 := mul_nonneg (by positivity) hμ
        rw [div_le_iff₀ hQ'pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hε hM0)]
        have hCk0 : (0 : ℝ) ≤ (C k).card := Nat.cast_nonneg _
        have hCk'0 : (0 : ℝ) ≤ (C k').card := Nat.cast_nonneg _
        have f1 : ((C k).card : ℝ) * M ≤ (C k).card * (C k').card :=
          mul_le_mul_of_nonneg_left hCk'M hCk0
        have f2 : ((C k').card : ℝ) * M ≤ (C k).card * (C k').card := by
          have := mul_le_mul_of_nonneg_right hCkM hCk'0
          linarith [mul_comm ((C k').card : ℝ) M]
        have e2 : ((C k).card + (C k').card) * (ε * M) ≤ 2 * (C k).card * (ε * (C k').card) := by
          have := mul_le_mul_of_nonneg_left (add_le_add f1 f2) hε.le
          linarith [show (((C k).card : ℝ) + (C k').card) * (ε * M) =
            ε * ((C k).card * M + (C k').card * M) by ring,
            show 2 * ((C k).card : ℝ) * (ε * (C k').card) =
            ε * ((C k).card * (C k').card + (C k).card * (C k').card) by ring]
        have e3 : 2 * (C k).card * (ε * (C k').card) ≤ 2 * (C k).card * Q'.card := by
          have : (0 : ℝ) ≤ 2 * (C k).card := by linarith [hCk0]
          exact mul_le_mul_of_nonneg_left hcase this
        calc 4 ^ (n - 2) * μ0 * ((C k).card + (C k').card) * (ε * M)
            = 4 ^ (n - 2) * μ0 * (((C k).card + (C k').card) * (ε * M)) := by ring
          _ ≤ 4 ^ (n - 2) * μ0 * (2 * (C k).card * Q'.card) := by
              exact mul_le_mul_of_nonneg_left (e2.trans e3) hA
          _ = 2 * 4 ^ (n - 2) * μ0 * (C k).card * Q'.card := by ring
      have hlast : 3 * n ^ 2 * σ ≤ 3 * n ^ 2 * σ / M * (C k).card := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hM0]
        have : (0 : ℝ) ≤ 3 * n ^ 2 * σ := mul_nonneg (by positivity) hσ0
        nlinarith
      have hδ1' : 0 ≤ (C k).card := Nat.zero_le _
      calc ((part w0 ∪ ((C k).filter fun x => ∃ s ∈ S, Dist.dist x s ∈ R0) ∪
            ((C k).filter fun x => E1088.Sm S a1 a2 x)).card : ℝ)
          ≤ 4 ^ (n - 2) * μ0 * ((C k).card + (C k').card) / Q'.card + 3 * n ^ 2 * σ := hex
        _ ≤ 2 * 4 ^ (n - 2) * μ0 / (ε * M) * (C k).card + 3 * n ^ 2 * σ / M * (C k).card := by
            linarith only [hfrac, hlast]
        _ = (2 * 4 ^ (n - 2) * μ0 / (ε * M) + 3 * n ^ 2 * σ / M) * (C k).card := by ring
        _ ≤ δ1 * (C k).card := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _)
    ·
      intro x hxC
      by_cases hgen : E1088.Rainbow (Insert.insert x T)
      · have hxP : x ∈ P := Finset.mem_filter.2 ⟨hxC, hgen⟩
        by_cases hpx : x ∈ part w0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ hpx)))))
        · have hnd : ¬ Disjoint (E1088.labels T w0) (E1088.labels T x) := fun hd => hpx (Finset.mem_filter.2 ⟨hxP, hd⟩)
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨v, hvw, hvx⟩ := hnd
          rcases hlabT k hk x hxC v hvx with ⟨s, hs, rfl⟩ | hvb | rfl | rfl
          ·
            rcases hlabT k' hk' w0 hw0C _ hvw with ⟨s', hs', he⟩ | hvb' | he | he
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.2 ⟨hxC, s, hs, by
                  rw [he]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨s', hs', rfl⟩)⟩))))))
            · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hvb'
              exact absurd hbe.symm (hF.F5 k hk x hxC s hs k' hk' b hb)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.2 ⟨hxC, s, hs, by rw [he]; simp [hR0]⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.2 ⟨hxC, s, hs, by rw [he]; simp [hR0]⟩))))))
          · exact absurd hvb (Finset.disjoint_left.1 hw0dis hvw)
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hvw))
          · exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hvw)))
      · rcases E1088.core_step0 hF hl hm hk hkl hkm ha1 ha2 hT hβk hxC hgen with hL | hS
        · rcases hL with h | h | h | h
          · exact Or.inl (by
              rcases Finset.mem_union.1 h with h | h
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
              · exact Finset.mem_union_right _ h)
          · exact Or.inr (Or.inl (by
              rcases Finset.mem_union.1 h with h | h
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
              · exact Finset.mem_union_right _ h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxC, hS⟩)))))
  · right
    push Not at hcase
    have hsub : ((C k').filter fun x => ¬ (E1088.LamK S B β k' a1 a2 x ∨ Dist.dist x a1 ∈ B.image (β k) ∨
        Dist.dist x a2 ∈ B.image (β k))) ⊆ Q' ∪ ((C k').filter fun x => E1088.Sm S a1 a2 x) := by
      intro x hx
      obtain ⟨hxC, hnot⟩ := Finset.mem_filter.1 hx
      push Not at hnot
      obtain ⟨hnL, hn1, hn2⟩ := hnot
      by_cases hgen : E1088.Rainbow (Insert.insert x T)
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxC, hgen⟩, ?_⟩)
        rw [Finset.disjoint_left]
        intro v hvx hvb
        rcases hlabT k' hk' x hxC v hvx with ⟨s, hs, rfl⟩ | hvb' | rfl | rfl
        · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hvb
          exact hF.F5 k' hk' x hxC s hs k hk b hb hbe.symm
        · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hvb
          obtain ⟨b', hb', hbe'⟩ := Finset.mem_image.1 hvb'
          exact hkk (hF.F3.1 k hk k' hk' b hb b' hb' (hbe.trans hbe'.symm)).1
        · exact hn1 hvb
        · exact hn2 hvb
      · rcases E1088.core_step0 hF hl hm hk' hk'l hk'm ha1 ha2 hT hβk' hxC hgen with hL | hS
        · exact absurd hL hnL
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxC, hS⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le Q' ((C k').filter fun x => E1088.Sm S a1 a2 x)
    have h3 := hSmk k' hk'
    have h4 : (2 : ℝ) * n ^ 2 * σ ≤ ε * (C k').card := hP2.trans (by gcongr)
    have : (((C k').filter fun x => ¬ (E1088.LamK S B β k' a1 a2 x ∨ Dist.dist x a1 ∈ B.image (β k) ∨
        Dist.dist x a2 ∈ B.image (β k))).card : ℝ) ≤ Q'.card +
        ((C k').filter fun x => E1088.Sm S a1 a2 x).card := by exact_mod_cast h1.trans h2
    unfold E1088.AltII
    linarith

private theorem E1088.core_step2 {d : ℕ} {S W B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)}
    {β : ℕ → ℝ^d → ℝ} (hF : E1088.RainbowFamily S W B I C β) (ε : ℝ) (hε : 0 < ε) (M : ℝ)
    (hM0 : 0 < M) {k' : ℕ} (hMk' : M ≤ (C k').card) {a1 a2 : ℝ^d}
    (J : Finset ℕ) (hJI : J ⊆ I) (hJ3 : 3 ≤ J.card)
    (hII : ∀ k ∈ J, E1088.AltII S B C β ε k k' a1 a2) : E1088.CovK S B C β ε k' a1 a2 := by
  classical
  set A := (C k').filter fun x => ¬ E1088.LamK S B β k' a1 a2 x with hA
  set N : ℝ := ((C k').card : ℝ) with hN
  have hNpos : 0 < N := lt_of_lt_of_le hM0 hMk'
  unfold E1088.CovK
  by_contra hcon
  push Not at hcon
  set U1 : ℕ → Finset (ℝ^d) := fun k => A.filter fun x => Dist.dist x a1 ∈ B.image (β k) with hU1
  set U2 : ℕ → Finset (ℝ^d) := fun k => A.filter fun x => Dist.dist x a2 ∈ B.image (β k) with hU2
  have hlow : ∀ k ∈ J, (A.card : ℝ) - 2 * ε * N < (U1 k).card + (U2 k).card := by
    intro k hk
    have h1 := hII k hk
    unfold E1088.AltII at h1
    have hsub : A ⊆ ((C k').filter fun x => ¬ (E1088.LamK S B β k' a1 a2 x ∨ Dist.dist x a1 ∈ B.image (β k) ∨
        Dist.dist x a2 ∈ B.image (β k))) ∪ (U1 k ∪ U2 k) := by
      intro x hx
      by_cases h1' : Dist.dist x a1 ∈ B.image (β k)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h1'⟩))
      by_cases h2' : Dist.dist x a2 ∈ B.image (β k)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h2'⟩))
      obtain ⟨hxC, hxL⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxC, ?_⟩)
      rintro (h | h | h)
      · exact hxL h
      · exact h1' h
      · exact h2' h
    have e1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have e2 := Finset.card_union_le (U1 k) (U2 k)
    have : (A.card : ℝ) ≤ ((C k').filter fun x => ¬ (E1088.LamK S B β k' a1 a2 x ∨
        Dist.dist x a1 ∈ B.image (β k) ∨ Dist.dist x a2 ∈ B.image (β k))).card +
        ((U1 k).card + (U2 k).card) := by
      exact_mod_cast e1.trans (by omega)
    linarith
  have hdisj : ∀ (f : ℝ^d → ℝ),
      ∑ k ∈ J, (A.filter fun x => f x ∈ B.image (β k)).card ≤ A.card := by
    intro f
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun k _ => Finset.filter_subset _ _)
    · intro k hk k'' hk'' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hx1).2
      obtain ⟨b', hb', hbe'⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hx2).2
      exact hne (hF.F3.1 k (hJI hk) k'' (hJI hk'') b hb b' hb' (hbe.trans hbe'.symm)).1
  have hs1 := hdisj (fun x => Dist.dist x a1)
  have hs2 := hdisj (fun x => Dist.dist x a2)
  have hJpos : 0 < J.card := by omega
  have hsum : (J.card : ℝ) * ((A.card : ℝ) - 2 * ε * N) < 2 * A.card := by
    calc (J.card : ℝ) * ((A.card : ℝ) - 2 * ε * N) = ∑ _k ∈ J, ((A.card : ℝ) - 2 * ε * N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ k ∈ J, (((U1 k).card : ℝ) + (U2 k).card) :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 hJpos) hlow
      _ = ((∑ k ∈ J, (U1 k).card + ∑ k ∈ J, (U2 k).card : ℕ) : ℝ) := by
          push_cast; rw [Finset.sum_add_distrib]
      _ ≤ 2 * A.card := by
          have : ∑ k ∈ J, (U1 k).card + ∑ k ∈ J, (U2 k).card ≤ 2 * A.card := by
            simp only [hU1, hU2]; omega
          exact_mod_cast this
  have hJ3r : (3 : ℝ) ≤ J.card := by exact_mod_cast hJ3
  have hεN : 0 < ε * N := mul_pos hε hNpos
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  nlinarith

private theorem E1088.gl_lr_or_sets {d : ℕ} (n D h : ℕ) (X : Finset (ℝ^d))
    (hD : E1088.affDim X ≤ D) (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h)
    (R0 C0 : Finset (ℝ^d)) (hR0 : R0 ⊆ X) (hC0 : C0 ⊆ X) (w : ℕ) (Val : ℝ^d → Finset ℝ)
    (hVal : ∀ c ∈ C0, (Val c).card ≤ w) (P : Finset (ℝ^d)) (hk : w + P.card ≤ E1088.kstar n)
    (hfew : ∀ c ∈ C0, 16 * (((D + 2 : ℕ) : ℝ)) ^ (w + P.card) *
      ((R0.filter fun x => ‖x - c‖ ^ 2 ∉ Val c ∧ ∀ s ∈ P, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2).card : ℝ) ≤
        R0.card)
    (hbig : 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h < R0.card) :
    (C0.card : ℝ) ≤ 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h := by
  refine E1088.gl_lr_or n D h X hD hh R0 C0 hR0 hC0 (Finset.range w) (fun i c => (Val c).toList.getD i 0) P
    (by rwa [Finset.card_range]) ?_ hbig
  intro c hc
  rw [Finset.card_range]
  have h1' : 16 * (D + 2) ^ (w + P.card) * (R0.filter fun x => ‖x - c‖ ^ 2 ∉ Val c ∧
      ∀ s ∈ P, ‖x - c‖ ^ 2 ≠ ‖x - s‖ ^ 2).card ≤ R0.card := by exact_mod_cast hfew c hc
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) h1'
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  obtain ⟨hxR, hA, hB⟩ := hx
  refine ⟨hxR, fun hv => ?_, hB⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hv)
  have hiw : i < w := lt_of_lt_of_le hi (by rw [Finset.length_toList]; exact hVal c hc)
  apply hA i (Finset.mem_range.2 hiw)
  rw [List.getD_eq_getElem _ _ hi, he]

private theorem E1088.gl_lr_or_avg_sets {d : ℕ} (n D h : ℕ) (X : Finset (ℝ^d))
    (hD : E1088.affDim X ≤ D) (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h)
    (R0 C0 : Finset (ℝ^d)) (hR0 : R0 ⊆ X) (hC0 : C0 ⊆ X) (w : ℕ) (Val : ℝ^d → Finset ℝ)
    (hVal : ∀ c ∈ C0, (Val c).card ≤ w) (P : Finset (ℝ^d)) (hk : w + P.card ≤ E1088.kstar n)
    (htot : 16 * (((D + 2 : ℕ) : ℝ)) ^ (w + P.card) *
      (((R0 ×ˢ C0).filter fun q => ‖q.1 - q.2‖ ^ 2 ∉ Val q.2 ∧
        ∀ s ∈ P, ‖q.1 - q.2‖ ^ 2 ≠ ‖q.1 - s‖ ^ 2).card : ℝ) ≤ R0.card * C0.card)
    (hbig : 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h < R0.card) :
    (C0.card : ℝ) ≤ 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h := by
  refine E1088.gl_lr_or_avg n D h X hD hh R0 C0 hR0 hC0 (Finset.range w) (fun i c => (Val c).toList.getD i 0)
    P (by rwa [Finset.card_range]) ?_ hbig
  rw [Finset.card_range]
  have h1' : 16 * (D + 2) ^ (w + P.card) * ((R0 ×ˢ C0).filter fun q => ‖q.1 - q.2‖ ^ 2 ∉ Val q.2 ∧
      ∀ s ∈ P, ‖q.1 - q.2‖ ^ 2 ≠ ‖q.1 - s‖ ^ 2).card ≤ R0.card * C0.card := by exact_mod_cast htot
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) h1'
  intro q hq
  rw [Finset.mem_filter] at hq ⊢
  obtain ⟨hqR, hA, hB⟩ := hq
  refine ⟨hqR, fun hv => ?_, hB⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hv)
  have hiw : i < w :=
    lt_of_lt_of_le hi (by rw [Finset.length_toList]; exact hVal q.2 (Finset.mem_product.1 hqR).2)
  apply hA i (Finset.mem_range.2 hiw)
  rw [List.getD_eq_getElem _ _ hi, he]

private theorem E1088.e_lt_smin (n D h : ℕ) : 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h < E1088.smin n D h := by
  unfold E1088.smin
  have h1 : (4 : ℝ) ≤ 4 ^ (n + 1) := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := E1088.one_le_LRcost (E1088.kstar n) (D + 2)
  have h3 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have h4 : 4 * E1088.LRcost (E1088.kstar n) (D + 2) * (h + 1) ≤ 4 ^ (n + 1) * E1088.LRcost (E1088.kstar n) (D + 2) * (h + 1) := by
    gcongr
  nlinarith

private theorem E1088.e_nonneg (n D h : ℕ) : (0 : ℝ) ≤ 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h :=
  mul_nonneg (mul_nonneg zero_le_two (E1088.one_le_LRcost' _ _)) (Nat.cast_nonneg _)

private noncomputable def E1088.Few {d : ℕ} (S : Finset (ℝ^d)) (C : ℕ → Finset (ℝ^d)) (Γ' σ θ : ℝ) (r w j : ℕ) (a2 : ℝ^d) : Prop :=
  ∃ Ξ : Finset ℝ, Ξ.card ≤ w + r + r.choose 2 ∧
    (((C j).filter fun x => Dist.dist x a2 ∉ Ξ ∧ ∀ s ∈ S, Dist.dist x a2 ≠ Dist.dist x s).card : ℝ) ≤
      Γ' * (θ + r * σ)

private theorem E1088.core_step3 {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)}
    {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ}
    (cc : E1088.CoreCtx n D h r X S W σ Γ' B I C β) {l m j : ℕ} (hl : l ∈ I) (hm : m ∈ I) (hj : j ∈ I)
    (hjl : j ≠ l) (hjm : j ≠ m) {a2 : ℝ^d} (ha2 : a2 ∈ C m) (w : ℕ) (δ θ : ℝ) (hθ : σ ≤ θ)
    (hδ : 16 * (((D + 2 : ℕ) : ℝ)) ^ (w + 1 + r) * (δ * (C j).card) ≤ θ)
    (hk : w + 1 + r ≤ E1088.kstar n) (Z : Finset (ℝ^d)) (hZ : Z ⊆ C l)
    (hcov : ∀ a1 ∈ Z, E1088.CoverShape S C w δ j a1 a2) :
    E1088.Few S C Γ' σ θ r w j a2 ∨ (Z.card : ℝ) ≤ (w + 1) * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) := by
  classical
  obtain ⟨hn, hr, hX, hc, hσ, hΓ, hHR, hF, hBX, hB⟩ := cc
  have he := E1088.e_lt_smin n D h
  have he0 := E1088.e_nonneg n D h
  choose! Ω hΩ Ex hExC hEx hcv using hcov
  let R : ℝ → Finset (ℝ^d) := fun t => (C j).filter fun x => Dist.dist x a2 = t ∧ ∀ s ∈ S, Dist.dist x s ≠ t
  let Zl : ℝ → Finset (ℝ^d) := fun t => Z.filter fun a1 => t ∉ Ω a1
  have hCjX : C j ⊆ X := (hF.Cne j hj).2.trans hc.subW
  have hClX : C l ⊆ X := (hF.Cne l hl).2.trans hc.subW
  have claim : ∀ t, θ ≤ ((R t).card : ℝ) → ((Zl t).card : ℝ) ≤ 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h := by
    intro t hRt
    refine E1088.gl_lr_or_sets n D h X hX.dim hX.half (R t) (Zl t) ((Finset.filter_subset _ _).trans hCjX)
      ((Finset.filter_subset _ _).trans (hZ.trans hClX)) (w + 1)
      (fun a1 => (Insert.insert t (Ω a1)).image (· ^ 2)) ?_ S (by rw [hc.card]; exact hk) ?_ (by linarith)
    · intro a1 ha1
      exact Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (by
        have := hΩ a1 (Finset.mem_filter.1 ha1).1; omega))
    · intro a1 ha1
      obtain ⟨ha1Z, htΩ⟩ := Finset.mem_filter.1 ha1
      rw [hc.card]
      have hEx1 : ((Ex a1).card : ℝ) ≤ δ * (C j).card := hEx a1 ha1Z
      refine le_trans (mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hEx1)
        (by positivity)) (hδ.trans hRt)
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxR, hv, hps⟩ := hx
      simp only [R, Finset.mem_filter] at hxR
      obtain ⟨hxC, hxl, hxs⟩ := hxR
      rcases hcv a1 ha1Z x hxC with h1 | h1 | h1 | h1 | h1
      · exact absurd (Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem h1, by rw [dist_eq_norm]⟩) hv
      · exact absurd (hxl ▸ h1) htΩ
      · exact absurd (Finset.mem_image.2 ⟨t, Finset.mem_insert_self _ _, by rw [← dist_eq_norm, h1, hxl]⟩) hv
      · obtain ⟨s, hs, h2 | h2⟩ := h1
        · exact absurd (by rw [← dist_eq_norm, ← dist_eq_norm, h2]) (hps s hs)
        · exact absurd (h2.trans hxl) (hxs s hs)
      · exact h1
  set Λ := ((C j).image fun x => Dist.dist x a2).filter fun t => θ ≤ ((R t).card : ℝ) with hΛdef
  by_cases hΛ : w + 1 ≤ Λ.card
  · right
    obtain ⟨Λ', hΛ'sub, hΛ'c⟩ := Finset.exists_subset_card_eq hΛ
    have hZsub : Z ⊆ Λ'.biUnion Zl := by
      intro a1 ha1
      by_contra hno
      have hsub : Λ' ⊆ Ω a1 := fun t ht => by
        by_contra htΩ
        exact hno (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨ha1, htΩ⟩⟩)
      have := Finset.card_le_card hsub
      have := hΩ a1 ha1
      omega
    calc (Z.card : ℝ) ≤ (Λ'.biUnion Zl).card := by exact_mod_cast Finset.card_le_card hZsub
      _ ≤ ∑ t ∈ Λ', ((Zl t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Λ', 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h :=
          Finset.sum_le_sum fun t ht => claim t (Finset.mem_filter.1 (hΛ'sub ht)).2
      _ = (w + 1) * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) := by
          rw [Finset.sum_const, hΛ'c, nsmul_eq_mul]; push_cast; ring
  · left
    push Not at hΛ
    refine ⟨Λ ∪ E1088.Rb S a2, ?_, ?_⟩
    · have e1 := Finset.card_union_le Λ (E1088.Rb S a2)
      have e2 : (E1088.Rb S a2).card ≤ (E1088.dists S).card + (S.image (Dist.dist a2)).card := Finset.card_union_le _ _
      have e3 := E1088.card_dists_le S
      have e4 := Finset.card_image_le (s := S) (f := Dist.dist a2)
      rw [hc.card] at e3 e4
      omega
    · have hCjW : C j ⊆ W.erase a2 := fun y hy =>
        Finset.mem_erase.2 ⟨fun e => E1088.family_classes_disjoint hF hj hm hjm hy (e ▸ ha2), (hF.Cne j hj).2 hy⟩
      have hG : ((C j).filter fun x => Dist.dist x a2 ∉ Λ ∪ E1088.Rb S a2 ∧ ∀ s ∈ S, Dist.dist x a2 ≠ Dist.dist x s) ⊆
          E1088.hrSet S (C j) a2 (θ + r * σ) := by
        intro x hx
        obtain ⟨hxC, hxn, hxs⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨hxC, fun h => hxn (Finset.mem_union_right _ h), hxs, ?_⟩
        have hRl : ((R (Dist.dist x a2)).card : ℝ) < θ := by
          by_contra hh
          push Not at hh
          exact hxn (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, hxC, rfl⟩, hh⟩))
        have hlpos : 0 < Dist.dist x a2 :=
          dist_pos.2 fun e => E1088.family_classes_disjoint hF hj hm hjm hxC (e ▸ ha2)
        have hsub2 : (C j).filter (fun y => Dist.dist y a2 = Dist.dist x a2) ⊆ R (Dist.dist x a2) ∪
            S.biUnion fun s => W.filter fun y => Dist.dist y s ∈ ({Dist.dist x a2} : Finset ℝ) := by
          intro y hy
          obtain ⟨hyC, hyl⟩ := Finset.mem_filter.1 hy
          by_cases hys : ∃ s ∈ S, Dist.dist y s = Dist.dist x a2
          · obtain ⟨s, hs, hse⟩ := hys
            exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, hs,
              Finset.mem_filter.2 ⟨(hF.Cne j hj).2 hyC, Finset.mem_singleton.2 hse⟩⟩)
          · push Not at hys
            exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyC, hyl, hys⟩)
        have hrb := E1088.removal_bound hc {Dist.dist x a2} (by simpa using hlpos)
        rw [Finset.card_singleton, Nat.cast_one, one_mul] at hrb
        have h3 : (((C j).filter (fun y => Dist.dist y a2 = Dist.dist x a2)).card : ℝ) ≤
            (R (Dist.dist x a2)).card +
              (S.biUnion fun s => W.filter fun y => Dist.dist y s ∈ ({Dist.dist x a2} : Finset ℝ)).card := by
          exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
        linarith
      have hr0 : (0 : ℝ) ≤ r * σ := mul_nonneg (Nat.cast_nonneg _) (by linarith [E1088.one_le_smin n D h])
      calc (((C j).filter fun x => Dist.dist x a2 ∉ Λ ∪ E1088.Rb S a2 ∧ ∀ s ∈ S, Dist.dist x a2 ≠ Dist.dist x s).card : ℝ)
          ≤ (E1088.hrSet S (C j) a2 (θ + r * σ)).card := by exact_mod_cast Finset.card_le_card hG
        _ ≤ Γ' * (θ + r * σ) := hHR a2 ((hF.Cne m hm).2 ha2) (C j) hCjW _ (by linarith)

private theorem E1088.core_step4 {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)}
    {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ}
    (cc : E1088.CoreCtx n D h r X S W σ Γ' B I C β) {m j : ℕ} (hm : m ∈ I) (hj : j ∈ I)
    (w : ℕ) (θ : ℝ) (hk : w + r + r.choose 2 + r ≤ E1088.kstar n)
    (hA : 16 * (((D + 2 : ℕ) : ℝ)) ^ (w + r + r.choose 2 + r) * (Γ' * (θ + r * σ)) ≤ (C j).card)
    (hbig : 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h < (C j).card) (F : Finset (ℝ^d)) (hFm : F ⊆ C m)
    (hFew : ∀ a2 ∈ F, E1088.Few S C Γ' σ θ r w j a2) :
    (F.card : ℝ) ≤ 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h := by
  classical
  obtain ⟨hn, hr, hX, hc, hσ, hΓ, hHR, hF, hBX, hB⟩ := cc
  choose! Ξ hΞc hΞ using hFew
  refine E1088.gl_lr_or_sets n D h X hX.dim hX.half (C j) F ((hF.Cne j hj).2.trans hc.subW)
    (hFm.trans ((hF.Cne m hm).2.trans hc.subW)) (w + r + r.choose 2)
    (fun a2 => (Ξ a2).image (· ^ 2)) (fun a2 ha2 => Finset.card_image_le.trans (hΞc a2 ha2)) S
    (by rw [hc.card]; exact hk) ?_ hbig
  intro a2 ha2
  rw [hc.card]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.2 (Finset.card_le_card ?_))
    (hΞ a2 ha2)) (by positivity)) hA
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  obtain ⟨hxC, hv, hps⟩ := hx
  exact ⟨hxC, fun h => hv (Finset.mem_image.2 ⟨_, h, by rw [dist_eq_norm]⟩),
    fun s hs h => hps s hs (by rw [← dist_eq_norm, ← dist_eq_norm, h])⟩

private theorem E1088.core_cor34 {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)}
    {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ}
    (cc : E1088.CoreCtx n D h r X S W σ Γ' B I C β) {l m j : ℕ} (hl : l ∈ I) (hm : m ∈ I) (hj : j ∈ I)
    (hjl : j ≠ l) (hjm : j ≠ m) (w : ℕ) (δ θ : ℝ) (hθ : σ ≤ θ)
    (hδ : 16 * (((D + 2 : ℕ) : ℝ)) ^ (w + 1 + r) * (δ * (C j).card) ≤ θ)
    (hk3 : w + 1 + r ≤ E1088.kstar n) (hk4 : w + r + r.choose 2 + r ≤ E1088.kstar n)
    (hA : 16 * (((D + 2 : ℕ) : ℝ)) ^ (w + r + r.choose 2 + r) * (Γ' * (θ + r * σ)) ≤ (C j).card)
    (hbig : 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h < (C j).card)
    (Pr : ℝ^d → ℝ^d → Prop) [DecidablePred fun q : ℝ^d × ℝ^d => Pr q.1 q.2]
    (hPr : ∀ a1 ∈ C l, ∀ a2 ∈ C m, Pr a1 a2 → E1088.CoverShape S C w δ j a1 a2) :
    ((((C l ×ˢ C m).filter fun q => Pr q.1 q.2).card : ℕ) : ℝ) ≤
      2 * E1088.LRcost (E1088.kstar n) (D + 2) * h * (C l).card +
        (w + 1) * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) * (C m).card := by
  classical
  set e := 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h with hedef
  have he0 : 0 ≤ e := E1088.e_nonneg n D h
  let Z : ℝ^d → Finset (ℝ^d) := fun a2 => (C l).filter fun a1 => Pr a1 a2
  have hcount : ((C l ×ˢ C m).filter fun q => Pr q.1 q.2).card = ∑ a2 ∈ C m, (Z a2).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun a2 _ => by
      simp only [Z, Finset.card_filter]; exact Finset.sum_congr rfl fun x _ => by by_cases hp : Pr x a2 <;> simp [hp]
  set F := (C m).filter fun a2 => E1088.Few S C Γ' σ θ r w j a2 with hFdef
  have hF := E1088.core_step4 cc hm hj w θ hk4 hA hbig F (Finset.filter_subset _ _)
    (fun a2 ha2 => (Finset.mem_filter.1 ha2).2)
  have hsplit := Finset.sum_filter_add_sum_filter_not (C m) (fun a2 => E1088.Few S C Γ' σ θ r w j a2)
    (fun a2 => ((Z a2).card : ℝ))
  have h1 : ∑ a2 ∈ F, ((Z a2).card : ℝ) ≤ e * (C l).card := by
    calc ∑ a2 ∈ F, ((Z a2).card : ℝ) ≤ ∑ _a2 ∈ F, ((C l).card : ℝ) :=
          Finset.sum_le_sum fun a2 _ => by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = F.card * (C l).card := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ e * (C l).card := by gcongr
  have h2 : ∑ a2 ∈ (C m).filter (fun a2 => ¬ E1088.Few S C Γ' σ θ r w j a2), ((Z a2).card : ℝ) ≤
      (w + 1) * e * (C m).card := by
    calc ∑ a2 ∈ (C m).filter (fun a2 => ¬ E1088.Few S C Γ' σ θ r w j a2), ((Z a2).card : ℝ)
        ≤ ∑ _a2 ∈ (C m).filter (fun a2 => ¬ E1088.Few S C Γ' σ θ r w j a2), (w + 1) * e := by
          refine Finset.sum_le_sum fun a2 ha2 => ?_
          obtain ⟨ha2m, hnf⟩ := Finset.mem_filter.1 ha2
          rcases E1088.core_step3 cc hl hm hj hjl hjm ha2m w δ θ hθ hδ hk3 (Z a2) (Finset.filter_subset _ _)
            (fun a1 ha1 => hPr a1 (Finset.mem_filter.1 ha1).1 a2 ha2m (Finset.mem_filter.1 ha1).2) with h | h
          · exact absurd h hnf
          · exact h
      _ = ((C m).filter (fun a2 => ¬ E1088.Few S C Γ' σ θ r w j a2)).card * ((w + 1) * e) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C m).card * ((w + 1) * e) := by
          have : (((C m).filter (fun a2 => ¬ E1088.Few S C Γ' σ θ r w j a2)).card : ℝ) ≤ (C m).card := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          have : 0 ≤ (w + 1 : ℝ) * e := by positivity
          nlinarith
      _ = (w + 1) * e * (C m).card := by ring
  have : ((((C l ×ˢ C m).filter fun q => Pr q.1 q.2).card : ℕ) : ℝ) =
      ∑ a2 ∈ C m, ((Z a2).card : ℝ) := by rw [hcount]; push_cast; rfl
  rw [this, ← hsplit]
  linarith

private noncomputable def E1088.Ty {d : ℕ} (S B : Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ) (l m : ℕ) (a1 a2 : ℝ^d) : Finset ℝ :=
  E1088.dists (S ∪ B) ∪ B.image (β l) ∪ B.image (β m) ∪ S.image (Dist.dist a1) ∪ S.image (Dist.dist a2)

private theorem E1088.class_point_facts {d : ℕ} {S W B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)}
    {β : ℕ → ℝ^d → ℝ} (hF : E1088.RainbowFamily S W B I C β) {k : ℕ} (hk : k ∈ I) {x : ℝ^d}
    (hx : x ∈ C k) :
    (∀ y ∈ S ∪ B, ∀ y' ∈ S ∪ B, Dist.dist x y = Dist.dist x y' → y = y') ∧
      ∀ y ∈ S ∪ B, Dist.dist x y ∉ E1088.dists (S ∪ B) := by
  obtain ⟨hxSB, hxR⟩ := hF.F4 k hk x hx
  refine ⟨fun y hy y' hy' h => ?_, fun y hy h => ?_⟩
  · have hxy : x ≠ y := fun e => hxSB (e ▸ hy)
    have hxy' : x ≠ y' := fun e => hxSB (e ▸ hy')
    rcases hxR x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self _ _) y'
      (Finset.mem_insert_of_mem hy') hxy hxy' h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact absurd h1 hxy'
  · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 h
    obtain ⟨hq1, hq2, hq12⟩ := Finset.mem_offDiag.1 hq
    have hxy : x ≠ y := fun e => hxSB (e ▸ hy)
    rcases hxR x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) q.1
      (Finset.mem_insert_of_mem hq1) q.2 (Finset.mem_insert_of_mem hq2) hxy hq12 hqe.symm with
      ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hxSB (h1 ▸ hq1)
    · exact hxSB (h1 ▸ hq2)

private theorem E1088.coreT_rainbow {d : ℕ} {S W B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)}
    {β : ℕ → ℝ^d → ℝ} (hF : E1088.RainbowFamily S W B I C β) {l m : ℕ} (hl : l ∈ I) (hm : m ∈ I)
    (hlm : l ≠ m) {a1 a2 : ℝ^d} (ha1 : a1 ∈ C l) (ha2 : a2 ∈ C m)
    (hPi : ∀ s ∈ S, ∀ s' ∈ S, Dist.dist a1 s ≠ Dist.dist a2 s') (hTy : Dist.dist a1 a2 ∉ E1088.Ty S B β l m a1 a2) :
    E1088.Rainbow (E1088.coreT S B a1 a2) := by
  classical
  have h12 : a1 ≠ a2 := fun e => E1088.family_classes_disjoint hF hl hm hlm ha1 (e ▸ ha2)
  obtain ⟨hinj1, hout1⟩ := E1088.class_point_facts hF hl ha1
  have hTy1 : ∀ s ∈ S, Dist.dist a1 a2 ≠ Dist.dist a1 s := fun s hs e =>
    hTy (by unfold E1088.Ty; rw [e]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)))
  have hTy2 : ∀ b ∈ B, Dist.dist a1 a2 ≠ Dist.dist a1 b := fun b hb e => hTy (by
    unfold E1088.Ty; rw [e, hF.F2 l hl a1 ha1 b hb]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hb)))))
  have hTy3 : ∀ s ∈ S, Dist.dist a1 a2 ≠ Dist.dist a2 s := fun s hs e =>
    hTy (by unfold E1088.Ty; rw [e]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
  have hTy4 : ∀ b ∈ B, Dist.dist a1 a2 ≠ Dist.dist a2 b := fun b hb e => hTy (by
    unfold E1088.Ty; rw [e, hF.F2 m hm a2 ha2 b hb]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))))
  have hTy5 : Dist.dist a1 a2 ∉ E1088.dists (S ∪ B) := fun h => hTy (by
    unfold E1088.Ty
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
  refine E1088.rainbow_insert_one _ a1 (hF.F4 m hm a2 ha2).2 ?_ ?_ ?_
  · simp only [Finset.mem_insert, not_or]; exact ⟨h12, (hF.F4 l hl a1 ha1).1⟩
  · intro y hy y' hy' h
    rcases Finset.mem_insert.1 hy with ey | hy <;> rcases Finset.mem_insert.1 hy' with ey' | hy'
    · exact ey.trans ey'.symm
    · rw [ey] at h
      rcases Finset.mem_union.1 hy' with hs | hb
      · exact absurd h (hTy1 _ hs)
      · exact absurd h (hTy2 _ hb)
    · rw [ey'] at h
      rcases Finset.mem_union.1 hy with hs | hb
      · exact absurd h.symm (hTy1 _ hs)
      · exact absurd h.symm (hTy2 _ hb)
    · exact hinj1 y hy y' hy' h
  · intro y hy hmem
    rcases Finset.mem_union.1 (E1088.dists_insert_subset _ a2 hmem) with h | h
    · rcases Finset.mem_insert.1 hy with ey | hy
      · rw [ey] at h; exact hTy5 h
      · exact hout1 y hy h
    · obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 h
      rcases Finset.mem_insert.1 hy with ey | hy
      · rw [ey] at hze
        rcases Finset.mem_union.1 hz with hzS | hzB
        · exact hTy3 z hzS hze.symm
        · exact hTy4 z hzB hze.symm
      · rcases Finset.mem_union.1 hy with hyS | hyB <;> rcases Finset.mem_union.1 hz with hzS | hzB
        · exact hPi y hyS z hzS hze.symm
        · rw [hF.F2 m hm a2 ha2 z hzB] at hze
          exact hF.F5 l hl a1 ha1 y hyS m hm z hzB hze.symm
        · rw [hF.F2 l hl a1 ha1 y hyB] at hze
          exact hF.F5 m hm a2 ha2 z hzS l hl y hyB hze
        · rw [hF.F2 l hl a1 ha1 y hyB, hF.F2 m hm a2 ha2 z hzB] at hze
          exact hlm (hF.F3.1 m hm l hl z hzB y hyB hze).1.symm

private theorem E1088.beta_disjoint {d : ℕ} {S W B : Finset (ℝ^d)} {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)}
    {β : ℕ → ℝ^d → ℝ} (hF : E1088.RainbowFamily S W B I C β) {l m k : ℕ} (hl : l ∈ I) (hm : m ∈ I)
    (hk : k ∈ I) (hkl : k ≠ l) (hkm : k ≠ m) {a1 a2 : ℝ^d} (ha1 : a1 ∈ C l) (ha2 : a2 ∈ C m)
    (hk12 : Dist.dist a1 a2 ∉ B.image (β k)) :
    Disjoint (B.image (β k)) (E1088.dists (E1088.coreT S B a1 a2)) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv hvT
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
  rcases Finset.mem_union.1 (E1088.dists_coreT_subset S B a1 a2 hvT) with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact hF.F3.2 k hk b hb h
    · obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 h
      rcases Finset.mem_union.1 hz with hzS | hzB
      · exact hF.F5 m hm a2 ha2 z hzS k hk b hb hze
      · rw [hF.F2 m hm a2 ha2 z hzB] at hze
        exact hkm (hF.F3.1 m hm k hk z hzB b hb hze).1.symm
  · obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 h
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hk12 (hze ▸ hv)
    rcases Finset.mem_union.1 hz with hzS | hzB
    · exact hF.F5 l hl a1 ha1 z hzS k hk b hb hze
    · rw [hF.F2 l hl a1 ha1 z hzB] at hze
      exact hkl (hF.F3.1 l hl k hk z hzB b hb hze).1.symm

private theorem E1088.cov_shape {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)}
    {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ}
    (cc : E1088.CoreCtx n D h r X S W σ Γ' B I C β) {l m j : ℕ} (hl : l ∈ I) (hm : m ∈ I)
    (hlm : l ≠ m) {a1 a2 : ℝ^d} (ha1 : a1 ∈ C l) (ha2 : a2 ∈ C m) (ε : ℝ)
    (hcov : E1088.CovK S B C β ε j a1 a2) :
    E1088.CoverShape S C ((n - 2).choose 2 + (n - 4 - r)) (6 * ε) j a1 a2 := by
  classical
  obtain ⟨hn, hr, hX, hc, hσ, hΓ, hHR, hF, hBX, hB⟩ := cc
  refine ⟨E1088.dists (E1088.coreT S B a1 a2) ∪ B.image (β j), ?_, (C j).filter fun x => ¬ E1088.LamK S B β j a1 a2 x,
    Finset.filter_subset _ _, hcov.le, ?_⟩
  · have e1 := Finset.card_union_le (E1088.dists (E1088.coreT S B a1 a2)) (B.image (β j))
    have e2 := E1088.card_dists_le (E1088.coreT S B a1 a2)
    have e3 := Finset.card_image_le (s := B) (f := β j)
    rw [E1088.card_coreT hF hl hm hlm ha1 ha2, Finset.card_union_of_disjoint hF.F1.1, hc.card, hB] at e2
    rw [hB] at e3
    have : r + (n - 4 - r) + 2 = n - 2 := by omega
    rw [this] at e2
    omega
  · intro x hx
    by_cases hL : E1088.LamK S B β j a1 a2 x
    · rcases hL with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.2 ⟨hx, hL⟩))))

private theorem E1088.pair_count {d : ℕ} {n D h r : ℕ} {X S W : Finset (ℝ^d)} {σ Γ' : ℝ} {B : Finset (ℝ^d)}
    {I : Finset ℕ} {C : ℕ → Finset (ℝ^d)} {β : ℕ → ℝ^d → ℝ}
    (cc : E1088.CoreCtx n D h r X S W σ Γ' B I C β) (hI : I.card = 12) (M ε δ1 : ℝ) (hM0 : 0 < M)
    (hMk : ∀ k ∈ I, M ≤ (C k).card) (hε : 0 < ε) (hP2 : 2 * n ^ 2 * σ ≤ ε * M)
    (hδ1 : 2 * 4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) / (ε * M) + 3 * n ^ 2 * σ / M ≤ δ1)
    {l m : ℕ} (hl : l ∈ I) (hm : m ∈ I) (hlm : l ≠ m) {a1 a2 : ℝ^d} (ha1 : a1 ∈ C l)
    (ha2 : a2 ∈ C m) (hPi : ∀ s ∈ S, ∀ s' ∈ S, Dist.dist a1 s ≠ Dist.dist a2 s')
    (hTy : Dist.dist a1 a2 ∉ E1088.Ty S B β l m a1 a2) : (by
  classical
  exact (6 ≤ (((I.erase l).erase m).filter fun j =>
          E1088.CoverShape S C ((n - 2) + (n - 2).choose 2 + (n - 4 - r)) δ1 j a1 a2).card +
        (((I.erase l).erase m).filter fun j => E1088.CovK S B C β ε j a1 a2).card)) := by
  classical
  classical
  have hF := cc.fam
  have hT := E1088.coreT_rainbow hF hl hm hlm ha1 ha2 hPi hTy
  set I2 := (I.erase l).erase m with hI2
  have hI2c : I2.card = 10 := by
    rw [hI2, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun e => hlm e.symm, hm⟩), Finset.card_erase_of_mem hl, hI]
  set I0 := I2.filter fun k => Dist.dist a1 a2 ∉ B.image (β k) with hI0
  have hbad : (I2.filter fun k => Dist.dist a1 a2 ∈ B.image (β k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk k' hk'
    obtain ⟨hkI, hk1⟩ := Finset.mem_filter.1 hk
    obtain ⟨hk'I, hk'1⟩ := Finset.mem_filter.1 hk'
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hk1
    obtain ⟨b', hb', hbe'⟩ := Finset.mem_image.1 hk'1
    exact (hF.F3.1 k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkI)) k'
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk'I)) b hb b' hb' (hbe.trans hbe'.symm)).1
  have hI0c : 9 ≤ I0.card := by
    have := Finset.card_filter_add_card_filter_not (s := I2) (fun k => Dist.dist a1 a2 ∈ B.image (β k))
    rw [hI2c] at this
    rw [hI0]
    omega
  have hmemI0 : ∀ k ∈ I0, k ∈ I ∧ k ≠ l ∧ k ≠ m ∧ Dist.dist a1 a2 ∉ B.image (β k) := by
    intro k hk
    obtain ⟨hk2, hk1⟩ := Finset.mem_filter.1 hk
    obtain ⟨hkm, hk2'⟩ := Finset.mem_erase.1 hk2
    obtain ⟨hkl, hkI⟩ := Finset.mem_erase.1 hk2'
    exact ⟨hkI, hkl, hkm, hk1⟩
  have hI0sub : I0 ⊆ I2 := Finset.filter_subset _ _
  set g := (I0.filter fun k =>
    E1088.CoverShape S C ((n - 2) + (n - 2).choose 2 + (n - 4 - r)) δ1 k a1 a2).card with hg
  by_cases hgc : I0.card ≤ g + 3
  · have : g ≤ (I2.filter fun j =>
        E1088.CoverShape S C ((n - 2) + (n - 2).choose 2 + (n - 4 - r)) δ1 j a1 a2).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hI0sub)
    omega
  · push Not at hgc
    have hall : ∀ k' ∈ I0, E1088.CovK S B C β ε k' a1 a2 := by
      intro k' hk'
      obtain ⟨hk'I, hk'l, hk'm, hk'12⟩ := hmemI0 k' hk'
      set J := (I0.erase k').filter fun k =>
        ¬ E1088.CoverShape S C ((n - 2) + (n - 2).choose 2 + (n - 4 - r)) δ1 k a1 a2 with hJ
      have hJ3 : 3 ≤ J.card := by
        have e1 := Finset.card_filter_add_card_filter_not (s := I0.erase k') (fun k =>
          E1088.CoverShape S C ((n - 2) + (n - 2).choose 2 + (n - 4 - r)) δ1 k a1 a2)
        have e2 : ((I0.erase k').filter fun k =>
            E1088.CoverShape S C ((n - 2) + (n - 2).choose 2 + (n - 4 - r)) δ1 k a1 a2).card ≤ g :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        rw [Finset.card_erase_of_mem hk'] at e1
        rw [hJ]
        omega
      have hJI : J ⊆ I := fun k hk => (hmemI0 k (Finset.mem_of_mem_erase (Finset.mem_filter.1 hk).1)).1
      refine E1088.core_step2 hF ε hε M hM0 (hMk k' hk'I) J hJI hJ3 fun k hk => ?_
      obtain ⟨hkI0', hnG⟩ := Finset.mem_filter.1 hk
      obtain ⟨hkk', hkI0⟩ := Finset.mem_erase.1 hkI0'
      obtain ⟨hkI, hkl, hkm, hk12⟩ := hmemI0 k hkI0
      rcases E1088.core_step1 cc M ε δ1 hM0 hMk hε hP2 hδ1 hl hm hlm hkI hk'I hkl hkm hk'l hk'm hkk'
          ha1 ha2 hT (E1088.beta_disjoint hF hl hm hkI hkl hkm ha1 ha2 hk12)
          (E1088.beta_disjoint hF hl hm hk'I hk'l hk'm ha1 ha2 hk'12) with h | h
      · exact absurd h hnG
      · exact h
    have : I0.card ≤ (I2.filter fun j => E1088.CovK S B C β ε j a1 a2).card := by
      calc I0.card = (I0.filter fun j => E1088.CovK S B C β ε j a1 a2).card := by
            rw [Finset.filter_true_of_mem hall]
        _ ≤ _ := Finset.card_le_card (Finset.filter_subset_filter _ hI0sub)
    omega

private theorem E1088.choose_two_le_sq' (m : ℕ) : m.choose 2 ≤ m * m := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

private theorem E1088.quad_le_six_pow (n : ℕ) (hn : 5 ≤ n) : n ^ 2 + 7 * n + 1 ≤ 6 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ 6 k]
      nlinarith

private theorem E1088.kc_le_kstar (n r : ℕ) (hn : 5 ≤ n) (hr : r ≤ n) : E1088.kc n r ≤ E1088.kstar n := by
  have h0 : E1088.kc n r ≤ 3 * n ^ 2 + 7 * n + 1 := by
    show (n - 2) + (n - 2).choose 2 + (n - 4 - r) + 1 + r +
      ((n - 2) + (n - 2).choose 2 + (n - 4 - r) + 2 * r + r.choose 2) ≤ 3 * n ^ 2 + 7 * n + 1
    have h1 := E1088.choose_two_le_sq' (n - 2)
    have h2 := E1088.choose_two_le_sq' r
    have h3 : (n - 2) * (n - 2) ≤ n * n := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have h4 : r * r ≤ n * n := Nat.mul_le_mul hr hr
    have h6 : n ^ 2 = n * n := sq n
    rw [h6]
    generalize (n - 2).choose 2 = C1 at *
    generalize r.choose 2 = C2 at *
    generalize (n - 2) * (n - 2) = P at *
    generalize r * r = R at *
    generalize n * n = Z at *
    omega
  have := E1088.quad_le_six_pow n hn
  unfold E1088.kstar
  omega

private theorem E1088.params34 (E Γ' σ δ Cj K : ℝ) (a b r n : ℕ) (hE : 1 ≤ E) (hΓ : 1 ≤ Γ') (hσ : 0 ≤ σ)
    (hK : E ^ (a + b) ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (512 * Γ' * K)) (hrn : r + 1 ≤ n)
    (hM : 32 * K * Γ' * n * σ ≤ Cj) :
    σ ≤ Cj / (32 * Γ' * E ^ b) + σ ∧
      16 * E ^ a * (δ * Cj) ≤ Cj / (32 * Γ' * E ^ b) + σ ∧
      16 * E ^ b * (Γ' * (Cj / (32 * Γ' * E ^ b) + σ + r * σ)) ≤ Cj := by
  have hEa : 1 ≤ E ^ a := one_le_pow₀ hE
  have hEb : 1 ≤ E ^ b := one_le_pow₀ hE
  have hab : E ^ a * E ^ b ≤ K := by rw [← pow_add]; exact hK
  have hK1 : 1 ≤ K := le_trans (by nlinarith) hab
  have hEbK : E ^ b ≤ K := le_trans (by nlinarith) hab
  have hn1 : (r : ℝ) + 1 ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hKσ : 0 ≤ 32 * K * Γ' * n * σ := by
    have : (0 : ℝ) ≤ n := by linarith
    positivity
  have hCj : 0 ≤ Cj := hKσ.trans hM
  have hpos : 0 < 32 * Γ' * E ^ b := by positivity
  refine ⟨by have := div_nonneg hCj hpos.le; linarith, ?_, ?_⟩
  · have h1 : δ * Cj ≤ Cj / (512 * Γ' * K) := by
      calc δ * Cj ≤ 1 / (512 * Γ' * K) * Cj := mul_le_mul_of_nonneg_right hδ hCj
        _ = Cj / (512 * Γ' * K) := by ring
    have h2 : 16 * E ^ a * (Cj / (512 * Γ' * K)) ≤ Cj / (32 * Γ' * E ^ b) := by
      rw [show 16 * E ^ a * (Cj / (512 * Γ' * K)) = 16 * E ^ a * Cj / (512 * Γ' * K) by ring,
        div_le_div_iff₀ (by positivity) hpos]
      have := mul_le_mul_of_nonneg_left hab (show 0 ≤ 512 * Γ' * Cj by positivity)
      nlinarith
    have h3 : 16 * E ^ a * (δ * Cj) ≤ 16 * E ^ a * (Cj / (512 * Γ' * K)) := by gcongr
    linarith
  · have h1 : 16 * E ^ b * (Γ' * (Cj / (32 * Γ' * E ^ b))) = Cj / 2 := by
      field_simp; ring
    have h2 : 16 * E ^ b * (Γ' * (σ + r * σ)) ≤ Cj / 2 := by
      have e1 : 16 * E ^ b * (Γ' * (σ + r * σ)) = 16 * E ^ b * Γ' * ((r + 1) * σ) := by ring
      have e2 : (r + 1 : ℝ) * σ ≤ n * σ := mul_le_mul_of_nonneg_right hn1 hσ
      have e3 : 16 * E ^ b * Γ' * ((r + 1) * σ) ≤ 16 * K * Γ' * (n * σ) := by
        have : 0 ≤ (r + 1 : ℝ) * σ := by positivity
        calc 16 * E ^ b * Γ' * ((r + 1) * σ) ≤ 16 * K * Γ' * ((r + 1) * σ) := by gcongr
          _ ≤ 16 * K * Γ' * (n * σ) := by gcongr
      nlinarith
    have : 16 * E ^ b * (Γ' * (Cj / (32 * Γ' * E ^ b) + σ + r * σ)) =
        16 * E ^ b * (Γ' * (Cj / (32 * Γ' * E ^ b))) + 16 * E ^ b * (Γ' * (σ + r * σ)) := by ring
    linarith

private theorem E1088.mu_le_sigma (n D h : ℕ) (σ : ℝ) (hσ : E1088.smin n D h ≤ σ) :
    E1088.LRcost (E1088.kG n) (D + 2) * h ≤ σ := by
  have h1 := E1088.LRcost_mono (D + 2) (E1088.kG_le_kstar n)
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have h2 : E1088.LRcost (E1088.kG n) (D + 2) * h ≤ E1088.LRcost (E1088.kstar n) (D + 2) * h :=
    mul_le_mul_of_nonneg_right h1 h0
  have h3 : E1088.LRcost (E1088.kstar n) (D + 2) * h ≤ E1088.smin n D h := by
    unfold E1088.smin
    have e1 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have e2 := E1088.one_le_LRcost (E1088.kstar n) (D + 2)
    have a1 : E1088.LRcost (E1088.kstar n) (D + 2) * h ≤ E1088.LRcost (E1088.kstar n) (D + 2) * (h + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : E1088.LRcost (E1088.kstar n) (D + 2) * (h + 1) ≤ 4 ^ (n + 1) * (E1088.LRcost (E1088.kstar n) (D + 2) * (h + 1)) :=
      le_mul_of_one_le_left (by positivity) e1
    linarith [show 4 ^ (n + 1) * E1088.LRcost (E1088.kstar n) (D + 2) * ((h : ℝ) + 1) =
      4 ^ (n + 1) * (E1088.LRcost (E1088.kstar n) (D + 2) * (h + 1)) by ring]
  linarith

private theorem E1088.window_pair_count_bound (n r p w1 w2 : ℕ) (hn : 5 ≤ n) (hp : p = n - 4 - r)
    (hw1 : w1 = (n - 2) + (n - 2).choose 2 + p) (hw2 : w2 = (n - 2).choose 2 + p) : (w1 + w2 + 2 : ℝ) ≤ 3 * n ^ 2 := by
  classical
  have h1 := E1088.choose_two_le_sq' (n - 2)
  have h3 : (n - 2) * (n - 2) ≤ n * n := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have : w1 + w2 + 2 ≤ 3 * (n * n) := by
    rw [hw1, hw2, hp]
    generalize (n - 2).choose 2 = C1 at *
    generalize (n - 2) * (n - 2) = P at *
    have : 5 * 5 ≤ n * n := Nat.mul_le_mul hn hn
    have : 5 * n ≤ n * n := Nat.mul_le_mul_right n hn
    generalize n * n = Z at *
    omega
  have : ((w1 + w2 + 2 : ℕ) : ℝ) ≤ ((3 * (n * n) : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this
  nlinarith

private theorem E1088.core_ratio_estimate (n D h : ℕ) (G M0 σ ε δ1 : ℝ) (hn : 5 ≤ n)
    (hn1 : (5:ℝ) ≤ n) (hGpos : 0 < G) (hσ0 : 0 ≤ σ) (hM0pos : 0 < M0)
    (hM0G : M0 = 2^20 * 4^n * n^2 * G^2 * σ)
    (hεM : ε*M0 = M0/(3072*G)) (hδ1def : δ1 = 1/(512*G))
    (hμ : E1088.LRcost (E1088.kG n) (D+2) * h ≤ σ) (hμ0 : 0 ≤ E1088.LRcost (E1088.kG n) (D+2) * h)
    (hbase : 2^20 * ((n:ℝ)^2 * G * σ) ≤ M0)
    (hnG : 0 ≤ (n:ℝ)^2 * G * σ) :
    2 * 4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) / (ε * M0) + 3 * n ^ 2 * σ / M0 ≤ δ1 := by
  have h4 : (4 : ℝ) ^ n = 16 * 4 ^ (n - 2) := by
    rw [show n = (n - 2) + 2 by omega, pow_add]; norm_num; ring_nf
  have h4' : (0 : ℝ) ≤ 4 ^ (n - 2) := by positivity
  have t1 : 2 * 4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) / (ε * M0) ≤ 1 / (1024 * G) := by
    rw [hεM, div_div_eq_mul_div, div_le_div_iff₀ hM0pos (by positivity), hM0G, h4]
    generalize hμg : E1088.LRcost (E1088.kG n) (D + 2) * (h : ℝ) = μg at hμ hμ0 ⊢
    generalize hFg : (4 : ℝ) ^ (n - 2) = F4 at h4' ⊢
    have e1 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
    have e2 : F4 * μg * G ^ 2 ≤ F4 * σ * G ^ 2 := by
      have : 0 ≤ F4 * G ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hμ this
      linarith [show F4 * G ^ 2 * μg = F4 * μg * G ^ 2 by ring,
        show F4 * G ^ 2 * σ = F4 * σ * G ^ 2 by ring]
    have e3 : F4 * σ * G ^ 2 ≤ F4 * σ * G ^ 2 * n ^ 2 := by
      have : 0 ≤ F4 * σ * G ^ 2 := by positivity
      exact le_mul_of_one_le_right this e1
    have l : 2 * F4 * μg * (3072 * G) * (1024 * G) = 6291456 * (F4 * μg * G ^ 2) := by ring
    have r : 1 * (2 ^ 20 * (16 * F4) * n ^ 2 * G ^ 2 * σ) = 16777216 * (F4 * σ * G ^ 2 * n ^ 2) := by
      ring
    rw [l, r]
    have : 0 ≤ F4 * σ * G ^ 2 := by positivity
    linarith
  have t2 : 3 * n ^ 2 * σ / M0 ≤ 1 / (1024 * G) := by
    rw [div_le_div_iff₀ hM0pos (by positivity)]
    linarith [show 3 * (n : ℝ) ^ 2 * σ * (1024 * G) = 3072 * ((n : ℝ) ^ 2 * G * σ) by ring]
  have : 1 / (1024 * G) + 1 / (1024 * G) = δ1 := by rw [hδ1def]; field_simp; ring
  linarith

private theorem E1088.bad_pair_weight_bound (n r w1 w2 : ℕ) (e σ A Bm v p bad : ℝ)
    (hn1 : (5 : ℝ) ≤ n) (hσ0 : 0 ≤ σ) (he0 : 0 ≤ e) (heσ : e < σ)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ Bm) (hbaddef : bad = v + p)
    (hr2 : (r:ℝ) * (r * σ) ≤ n^2 * σ) (hw12 : (w1 + w2 + 2 : ℝ) ≤ 3*n^2)
    (hVbound : 6*v ≤ 10*(2*e*A + (w1+w2+2 : ℝ)*e*Bm))
    (hPibound : p ≤ r*(r*σ)*Bm) :
    6 * bad ≤ 56 * n ^ 2 * σ * (A + Bm) := by
  have e1 : e * A ≤ σ * A := mul_le_mul_of_nonneg_right heσ.le hA0
  have e2 : (w1 + w2 + 2 : ℝ) * e * Bm ≤ 3 * n ^ 2 * σ * Bm := by
    have : (w1 + w2 + 2 : ℝ) * e ≤ 3 * n ^ 2 * σ := by
      have : (0 : ℝ) ≤ w1 + w2 + 2 := by positivity
      calc (w1 + w2 + 2 : ℝ) * e ≤ (w1 + w2 + 2) * σ := by gcongr
        _ ≤ 3 * n ^ 2 * σ := by gcongr
    exact mul_le_mul_of_nonneg_right this hB0
  have e3 : r * (r * σ) * Bm ≤ n ^ 2 * σ * Bm := mul_le_mul_of_nonneg_right hr2 hB0
  have e4 : σ * A ≤ n ^ 2 * σ * A := by
    have : 0 ≤ σ * A := by positivity
    have h1 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 this
    linarith [show (n : ℝ) ^ 2 * (σ * A) = n ^ 2 * σ * A by ring]
  have f1 : 0 ≤ (n : ℝ) ^ 2 * σ * A := by positivity
  have f2 : 0 ≤ (n : ℝ) ^ 2 * σ * Bm := by positivity
  rw [hbaddef]
  linarith [hVbound, hPibound]

private theorem E1088.core_lemma_proved (n : ℕ) (hn : 5 ≤ n) (d D h r : ℕ) (hr : r ≤ n - 5) (X : Finset (ℝ^d))
    (hX : E1088.Ambient n D h X) (S W : Finset (ℝ^d)) (σ Γ' : ℝ) (hc : E1088.Config X S W r σ)
    (hσ : E1088.smin n D h ≤ σ) (hΓ' : 1 ≤ Γ') (hHR : E1088.HRholds S W σ Γ')
    (B : Finset (ℝ^d)) (I : Finset ℕ) (C : ℕ → Finset (ℝ^d)) (β : ℕ → ℝ^d → ℝ)
    (hF : E1088.RainbowFamily S W B I C β) (hBX : B ⊆ X) (hB : B.card = n - 4 - r) (hI : 12 ≤ I.card)
    (hM : ∀ k ∈ I, 2 ^ 20 * 4 ^ n * n ^ 2 * Γ' ^ 2 * ((D + 2 : ℕ) : ℝ) ^ (2 * E1088.kc n r) * σ ≤
      (C k).card) : False := by
  classical
  obtain ⟨I', hI'sub, hI'c⟩ := Finset.exists_subset_card_eq hI
  have hF' := hF.restrict hI'sub
  have cc : E1088.CoreCtx n D h r X S W σ Γ' B I' C β := ⟨hn, hr, hX, hc, hσ, hΓ', hHR, hF', hBX, hB⟩
  obtain ⟨l, hl, m, hm, hlm⟩ := Finset.one_lt_card.1 (by omega : 1 < I'.card)
  set E : ℝ := ((D + 2 : ℕ) : ℝ) with hEdef
  have hE1 : 1 ≤ E := by rw [hEdef]; exact_mod_cast (by omega : 1 ≤ D + 2)
  set K : ℝ := E ^ E1088.kc n r with hKdef
  have hK1 : 1 ≤ K := one_le_pow₀ hE1
  set p := n - 4 - r with hp
  set w1 := (n - 2) + (n - 2).choose 2 + p with hw1
  set w2 := (n - 2).choose 2 + p with hw2
  have hkc : E1088.kc n r = (w1 + 1 + r) + (w1 + r + r.choose 2 + r) := by
    simp only [E1088.kc]; omega
  have hkst := E1088.kc_le_kstar n r hn (by omega)
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans hσ
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  set e := 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h with hedef
  have he0 : 0 ≤ e := E1088.e_nonneg n D h
  have heσ : e < σ := lt_of_lt_of_le (E1088.e_lt_smin n D h) hσ
  set G := Γ' * K with hGdef
  have hG1 : 1 ≤ G := by rw [hGdef]; nlinarith
  have hGpos : 0 < G := by linarith
  set M0 := 2 ^ 20 * 4 ^ n * n ^ 2 * Γ' ^ 2 * E ^ (2 * E1088.kc n r) * σ with hM0def
  have hn1 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hM0G : M0 = 2 ^ 20 * 4 ^ n * n ^ 2 * G ^ 2 * σ := by
    rw [hM0def, hGdef, hKdef, pow_mul, mul_pow]; ring
  have h4n : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hbase : 2 ^ 20 * (n ^ 2 * G * σ) ≤ M0 := by
    rw [hM0G]
    have e1 : G ≤ G ^ 2 := by nlinarith
    have e2 : G ≤ 4 ^ n * G ^ 2 := le_trans e1 (le_mul_of_one_le_left (by positivity) h4n)
    have e3 : (0 : ℝ) ≤ 2 ^ 20 * n ^ 2 * σ := by positivity
    have := mul_le_mul_of_nonneg_left e2 e3
    linarith [show 2 ^ 20 * n ^ 2 * σ * G = 2 ^ 20 * ((n : ℝ) ^ 2 * G * σ) by ring,
      show 2 ^ 20 * n ^ 2 * σ * (4 ^ n * G ^ 2) = 2 ^ 20 * 4 ^ n * (n : ℝ) ^ 2 * G ^ 2 * σ by ring]
  have hnG : (0 : ℝ) ≤ n ^ 2 * G * σ := by positivity
  have hn2 : (25 : ℝ) ≤ n ^ 2 := by nlinarith
  have hσM : σ ≤ M0 := by
    have h1 : (1 : ℝ) ≤ n ^ 2 * G := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hσ0
    linarith
  have hM0pos : 0 < M0 := by linarith
  have hMk : ∀ k ∈ I', M0 ≤ (C k).card := fun k hk => hM k (hI'sub hk)
  set ε : ℝ := 1 / (3072 * G) with hεdef
  set δ1 : ℝ := 1 / (512 * G) with hδ1def
  have hε : 0 < ε := by positivity
  have hεM : ε * M0 = M0 / (3072 * G) := by rw [hεdef]; field_simp
  have hP2 : 2 * n ^ 2 * σ ≤ ε * M0 := by
    rw [hεM, le_div_iff₀ (by positivity)]
    linarith [show 2 * (n : ℝ) ^ 2 * σ * (3072 * G) = 6144 * ((n : ℝ) ^ 2 * G * σ) by ring]
  have hμ := E1088.mu_le_sigma n D h σ hσ
  have hμ0 : 0 ≤ E1088.LRcost (E1088.kG n) (D + 2) * h :=
    mul_nonneg (E1088.one_le_LRcost' _ _) (Nat.cast_nonneg _)
  have hδ1 := E1088.core_ratio_estimate n D h G M0 σ ε δ1 hn hn1 hGpos hσ0 hM0pos hM0G hεM hδ1def hμ hμ0 hbase hnG
  set I2 := (I'.erase l).erase m with hI2
  have hI2c : I2.card = 10 := by
    rw [hI2, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun e => hlm e.symm, hm⟩), Finset.card_erase_of_mem hl, hI'c]
  have hmemI2 : ∀ j ∈ I2, j ∈ I' ∧ j ≠ l ∧ j ≠ m := by
    intro j hj
    obtain ⟨hjm, hj'⟩ := Finset.mem_erase.1 hj
    obtain ⟨hjl, hjI⟩ := Finset.mem_erase.1 hj'
    exact ⟨hjI, hjl, hjm⟩
  have hClX : C l ⊆ X := (hF'.Cne l hl).2.trans hc.subW
  have hCmX : C m ⊆ X := (hF'.Cne m hm).2.trans hc.subW
  set A : ℝ := ((C l).card : ℝ) with hAdef
  set Bm : ℝ := ((C m).card : ℝ) with hBmdef
  have hA : M0 ≤ A := hMk l hl
  have hBm : M0 ≤ Bm := hMk m hm
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
  have hkc3 : ∀ w, w ≤ w1 → w + 1 + r + (w + r + r.choose 2 + r) ≤ E1088.kc n r := by
    intro w hw; rw [hkc]; omega
  have hEmono : ∀ a, a ≤ E1088.kc n r → E ^ a ≤ K := fun a ha => pow_le_pow_right₀ hE1 ha
  have hCjbig : ∀ j ∈ I', 32 * K * Γ' * n * σ ≤ (C j).card := by
    intro j hj
    refine le_trans ?_ (hMk j hj)
    have : 32 * K * Γ' * n * σ ≤ 2 ^ 20 * (n ^ 2 * G * σ) := by
      rw [hGdef]
      have e1 : (n : ℝ) ≤ n ^ 2 := by nlinarith
      have : 0 ≤ K * Γ' * σ := by positivity
      nlinarith
    linarith
  have hcor : ∀ j ∈ I2, ∀ w : ℕ, w ≤ w1 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / (512 * Γ' * K) →
      ∀ (Pr : ℝ^d → ℝ^d → Prop),
      (∀ a1 ∈ C l, ∀ a2 ∈ C m, Pr a1 a2 → E1088.CoverShape S C w δ j a1 a2) →
      ((((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) => Pr q.1 q.2).card : ℕ) : ℝ) ≤ e * A + (w + 1) * e * Bm := by
    intro j hj w hw δ hδ0 hδ Pr hPr
    obtain ⟨hjI, hjl, hjm⟩ := hmemI2 j hj
    obtain ⟨p1, p2, p3⟩ := E1088.params34 E Γ' σ δ (C j).card K (w + 1 + r) (w + r + r.choose 2 + r) r n
      hE1 hΓ' hσ0 (hEmono _ (hkc3 w hw)) hδ0 hδ (by omega) (hCjbig j hjI)
    exact E1088.core_cor34 cc hl hm hjI hjl hjm w δ _ p1 p2 (by have := hkc3 w hw; omega)
      (by have := hkc3 w hw; omega) p3
      (by linarith [hMk j hjI]) Pr hPr
  have hGoodj : ∀ j ∈ I2, ((((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) =>
      E1088.CoverShape S C w1 δ1 j q.1 q.2).card : ℕ) : ℝ) ≤ e * A + (w1 + 1) * e * Bm := by
    intro j hj
    refine hcor j hj w1 le_rfl δ1 (by positivity) (by rw [hδ1def, hGdef, mul_assoc]) _ ?_
    intro a1 _ a2 _ h; exact h
  have hCovj : ∀ j ∈ I2, ((((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) =>
      E1088.CovK S B C β ε j q.1 q.2).card : ℕ) : ℝ) ≤ e * A + (w2 + 1) * e * Bm := by
    intro j hj
    refine hcor j hj w2 (by omega) (6 * ε) (by positivity)
      (by rw [hεdef, hGdef]; field_simp; norm_num) _ ?_
    intro a1 ha1 a2 ha2 h
    exact E1088.cov_shape cc hl hm hlm ha1 ha2 ε h
  set V := (C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) =>
    (∀ s ∈ S, ∀ s' ∈ S, Dist.dist q.1 s ≠ Dist.dist q.2 s') ∧ Dist.dist q.1 q.2 ∉ E1088.Ty S B β l m q.1 q.2 with hVdef
  set Pi := (C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) => ∃ s ∈ S, ∃ s' ∈ S, Dist.dist q.1 s = Dist.dist q.2 s' with hPidef
  have hV6 : 6 * V.card ≤ ∑ j ∈ I2, ((((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) =>
      E1088.CoverShape S C w1 δ1 j q.1 q.2).card) + (((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) =>
      E1088.CovK S B C β ε j q.1 q.2).card)) := by
    have h1 : ∀ q ∈ V, 6 ≤ (I2.filter fun j => E1088.CoverShape S C w1 δ1 j q.1 q.2).card +
        (I2.filter fun j => E1088.CovK S B C β ε j q.1 q.2).card := by
      intro q hq
      obtain ⟨hqp, hPi, hTy⟩ := Finset.mem_filter.1 hq
      obtain ⟨ha1, ha2⟩ := Finset.mem_product.1 hqp
      exact E1088.pair_count cc hI'c M0 ε δ1 hM0pos hMk hε hP2 hδ1 hl hm hlm ha1 ha2 hPi hTy
    calc 6 * V.card = ∑ _q ∈ V, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ V, ((I2.filter fun j => E1088.CoverShape S C w1 δ1 j q.1 q.2).card +
          (I2.filter fun j => E1088.CovK S B C β ε j q.1 q.2).card) := Finset.sum_le_sum h1
      _ = ∑ j ∈ I2, ((V.filter fun q => E1088.CoverShape S C w1 δ1 j q.1 q.2).card +
          (V.filter fun q => E1088.CovK S B C β ε j q.1 q.2).card) := by
          simp only [Finset.card_filter, Finset.sum_add_distrib]
          rw [Finset.sum_comm, Finset.sum_comm (s := V) (t := I2)]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun j _ => add_le_add ?_ ?_
          · exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          · exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hVbound : 6 * (V.card : ℝ) ≤ 10 * (2 * e * A + (w1 + w2 + 2) * e * Bm) := by
    have h1 : (6 * V.card : ℝ) ≤ ∑ j ∈ I2, (((((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) =>
        E1088.CoverShape S C w1 δ1 j q.1 q.2).card : ℕ) : ℝ) + ((((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) =>
        E1088.CovK S B C β ε j q.1 q.2).card : ℕ) : ℝ)) := by exact_mod_cast hV6
    have h2 : ∑ j ∈ I2, (((((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) =>
        E1088.CoverShape S C w1 δ1 j q.1 q.2).card : ℕ) : ℝ) + ((((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) =>
        E1088.CovK S B C β ε j q.1 q.2).card : ℕ) : ℝ)) ≤
        ∑ _j ∈ I2, ((e * A + (w1 + 1) * e * Bm) + (e * A + (w2 + 1) * e * Bm)) :=
      Finset.sum_le_sum fun j hj => add_le_add (hGoodj j hj) (hCovj j hj)
    rw [Finset.sum_const, hI2c, nsmul_eq_mul] at h2
    push_cast at h2
    nlinarith
  have hPibound : (Pi.card : ℝ) ≤ r * (r * σ) * Bm := by
    have hcount : Pi.card = ∑ a2 ∈ C m,
        ((C l).filter fun a1 => ∃ s ∈ S, ∃ s' ∈ S, Dist.dist a1 s = Dist.dist a2 s').card := by
      rw [hPidef, Finset.card_filter, Finset.sum_product_right]
      exact Finset.sum_congr rfl fun a2 _ => (Finset.card_filter _ _).symm
    have hper : ∀ a2 ∈ C m, ((((C l).filter fun a1 =>
        ∃ s ∈ S, ∃ s' ∈ S, Dist.dist a1 s = Dist.dist a2 s').card : ℕ) : ℝ) ≤ r * (r * σ) := by
      intro a2 ha2
      have hpos : ∀ t ∈ S.image (Dist.dist a2), 0 < t := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        exact dist_pos.2 fun e => (hF'.F4 m hm a2 ha2).1 (Finset.mem_union_left _ (e ▸ hs))
      have hsub : ((C l).filter fun a1 => ∃ s ∈ S, ∃ s' ∈ S, Dist.dist a1 s = Dist.dist a2 s') ⊆
          S.biUnion fun s => W.filter fun x => Dist.dist x s ∈ S.image (Dist.dist a2) := by
        intro a1 ha1
        obtain ⟨ha1C, s, hs, s', hs', he⟩ := Finset.mem_filter.1 ha1
        exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨(hF'.Cne l hl).2 ha1C,
          Finset.mem_image.2 ⟨s', hs', he.symm⟩⟩⟩
      have h1 := E1088.removal_bound hc (S.image (Dist.dist a2)) hpos
      have h2 : ((S.image (Dist.dist a2)).card : ℝ) ≤ r := by
        rw [← hc.card]; exact_mod_cast Finset.card_image_le
      have h3 : (r : ℝ) * ((S.image (Dist.dist a2)).card * σ) ≤ r * (r * σ) := by gcongr
      exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (h1.trans h3)
    rw [hcount]; push_cast
    calc ∑ a2 ∈ C m, ((((C l).filter fun a1 => ∃ s ∈ S, ∃ s' ∈ S, Dist.dist a1 s = Dist.dist a2 s').card : ℕ) : ℝ)
        ≤ ∑ _a2 ∈ C m, (r * (r * σ)) := Finset.sum_le_sum hper
      _ = r * (r * σ) * Bm := by rw [Finset.sum_const, nsmul_eq_mul, hBmdef]; ring
  set Val : ℝ^d → Finset ℝ := fun a2 =>
    (E1088.dists (S ∪ B) ∪ B.image (β l) ∪ B.image (β m) ∪ S.image (Dist.dist a2)).image (· ^ 2) with hValdef
  have hValc : ∀ a2 ∈ C m, (Val a2).card ≤ w1 := by
    intro a2 _
    refine Finset.card_image_le.trans ?_
    have e1 := Finset.card_union_le (E1088.dists (S ∪ B) ∪ B.image (β l) ∪ B.image (β m)) (S.image (Dist.dist a2))
    have e2 := Finset.card_union_le (E1088.dists (S ∪ B) ∪ B.image (β l)) (B.image (β m))
    have e3 := Finset.card_union_le (E1088.dists (S ∪ B)) (B.image (β l))
    have e4 := E1088.card_dists_le (S ∪ B)
    rw [Finset.card_union_of_disjoint hF'.F1.1, hc.card, hB] at e4
    have e5 : (r + p).choose 2 ≤ (n - 2).choose 2 := Nat.choose_le_choose 2 (by omega)
    have e6 := Finset.card_image_le (s := B) (f := β l)
    have e7 := Finset.card_image_le (s := B) (f := β m)
    have e8 := Finset.card_image_le (s := S) (f := Dist.dist a2)
    rw [hB] at e6 e7
    rw [hc.card] at e8
    omega
  have hbad : ((C l ×ˢ C m).filter fun q : (ℝ^d) × (ℝ^d) => ‖q.1 - q.2‖ ^ (2 : ℕ) ∉ Val q.2 ∧
      ∀ s ∈ S, (‖q.1 - q.2‖ ^ (2 : ℕ) : ℝ) ≠ ‖q.1 - s‖ ^ (2 : ℕ)) ⊆ V ∪ Pi := by
    intro q hq
    obtain ⟨hqp, hv, hps⟩ := Finset.mem_filter.1 hq
    have hTy : Dist.dist q.1 q.2 ∉ E1088.Ty S B β l m q.1 q.2 := by
      intro hT
      simp only [E1088.Ty, Finset.mem_union] at hT
      rcases hT with (((h1 | h1) | h1) | h1) | h1
      · exact hv (Finset.mem_image.2 ⟨_, by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl h1)),
          by rw [dist_eq_norm]⟩)
      · exact hv (Finset.mem_image.2 ⟨_, by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inr h1)),
          by rw [dist_eq_norm]⟩)
      · exact hv (Finset.mem_image.2 ⟨_, by simp only [Finset.mem_union]; exact Or.inl (Or.inr h1),
          by rw [dist_eq_norm]⟩)
      · obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 h1
        exact hps s hs (by rw [← dist_eq_norm, ← dist_eq_norm, hse])
      · exact hv (Finset.mem_image.2 ⟨_, by simp only [Finset.mem_union]; exact Or.inr h1,
          by rw [dist_eq_norm]⟩)
    by_cases hPi : ∃ s ∈ S, ∃ s' ∈ S, Dist.dist q.1 s = Dist.dist q.2 s'
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqp, hPi⟩)
    · push Not at hPi
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hqp, hPi, hTy⟩)
  have hw12 := E1088.window_pair_count_bound n r p w1 w2 hn hp hw1 hw2
  have hEW : E ^ (w1 + S.card) ≤ K := by rw [hc.card]; exact hEmono _ (by rw [hkc]; omega)
  have hfin := E1088.gl_lr_or_avg_sets n D h X hX.dim hX.half (C l) (C m) hClX hCmX w1 Val hValc S
    (by rw [hc.card]; rw [hkc] at hkst; omega) ?_ (by rw [← hAdef]; linarith)
  · rw [← hBmdef] at hfin
    linarith
  · rw [← hAdef, ← hBmdef]
    set bad : ℝ := (V.card : ℝ) + Pi.card with hbaddef
    have hA0 : 0 ≤ A := by linarith
    have hB0 : 0 ≤ Bm := by linarith
    have hr2 : (r : ℝ) * (r * σ) ≤ n ^ 2 * σ := by
      have : (r : ℝ) * r ≤ n * n := mul_le_mul hrn hrn (Nat.cast_nonneg _) (by linarith)
      nlinarith
    have hbadb := E1088.bad_pair_weight_bound n r w1 w2 e σ A Bm V.card Pi.card bad hn1 hσ0 he0 heσ hA0 hB0 hbaddef hr2 hw12 hVbound hPibound
    have hKbig : 16 * K * (56 * n ^ 2 * σ) ≤ 3 * M0 := by
      have : 16 * K * (56 * n ^ 2 * σ) ≤ 2 ^ 20 * (n ^ 2 * G * σ) := by
        rw [hGdef]
        have h0 : 0 ≤ K * n ^ 2 * σ := by positivity
        have := mul_le_mul_of_nonneg_left hΓ' h0
        linarith [show 16 * K * (56 * (n : ℝ) ^ 2 * σ) = 896 * (K * n ^ 2 * σ) by ring,
          show 2 ^ 20 * ((n : ℝ) ^ 2 * (Γ' * K) * σ) = 2 ^ 20 * (K * n ^ 2 * σ * Γ') by ring]
      linarith
    have hEW0 : 0 ≤ E ^ (w1 + S.card) := by positivity
    have hbad0 : 0 ≤ bad := by rw [hbaddef]; positivity
    refine le_trans (mul_le_mul_of_nonneg_left (c := bad) (by
      rw [hbaddef]; exact_mod_cast (Finset.card_le_card hbad).trans (Finset.card_union_le V Pi)) (by positivity)) ?_
    calc 16 * E ^ (w1 + S.card) * bad ≤ 16 * K * bad := by gcongr
      _ ≤ 16 * K * (56 * n ^ 2 * σ * (A + Bm) / 6) := by gcongr; linarith
      _ = 16 * K * (56 * n ^ 2 * σ) * (A + Bm) / 6 := by ring
      _ ≤ 3 * M0 * (A + Bm) / 6 := by gcongr
      _ = M0 * (A + Bm) / 2 := by ring
      _ ≤ A * Bm := by nlinarith [mul_nonneg hA0 (sub_nonneg.2 hBm), mul_nonneg hB0 (sub_nonneg.2 hA)]

private theorem E1088.choose_two_le_sq (m : ℕ) : m.choose 2 ≤ m * m := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

private theorem E1088.ksl_le_kstar (n r p : ℕ) (hn : 5 ≤ n) (hr : r ≤ n - 5) (hp : p ≤ n - 4 - r) :
    E1088.ksl r p (E1088.Kp n r (p + 1)) ≤ E1088.kstar n := by
  unfold E1088.ksl E1088.Kp E1088.kstar
  have h1 : 3 * (12 * 6 ^ (n - 4 - r - (p + 1))) ≤ 6 ^ n := by
    have : 3 * (12 * 6 ^ (n - 4 - r - (p + 1))) = 6 ^ (n - 4 - r - (p + 1) + 2) := by
      rw [pow_add]; ring
    rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := E1088.choose_two_le_sq (r + p)
  have h3 : r + p ≤ n := by omega
  have h4 : (r + p) * (r + p) ≤ n * n := Nat.mul_le_mul h3 h3
  have h5 : 2 * p + 2 * r ≤ n * n := by nlinarith
  have h6 : n ^ 2 = n * n := sq n
  rw [h6]
  generalize 3 * (12 * 6 ^ (n - 4 - r - (p + 1))) = X at *
  generalize (r + p).choose 2 = C at *
  generalize n * n = Z at *
  generalize 6 ^ n = Y at *
  omega

private theorem E1088.natCast_le_pow (A : ℝ) (hA : 2 ≤ A) (N : ℕ) : (N : ℝ) ≤ A ^ N := by
  have h1 : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
  exact h1.le.trans (pow_le_pow_left₀ (by norm_num) hA N)

private theorem E1088.kc_le (n r : ℕ) (hr : r ≤ n) : E1088.kc n r ≤ 3 * n ^ 2 + 7 * n + 1 := by
  show (n - 2) + (n - 2).choose 2 + (n - 4 - r) + 1 + r +
    ((n - 2) + (n - 2).choose 2 + (n - 4 - r) + 2 * r + r.choose 2) ≤ 3 * n ^ 2 + 7 * n + 1
  have h1 := E1088.choose_two_le_sq (n - 2)
  have h2 := E1088.choose_two_le_sq r
  have h3 : (n - 2) * (n - 2) ≤ n * n := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h4 : r * r ≤ n * n := Nat.mul_le_mul hr hr
  have h6 : n ^ 2 = n * n := sq n
  rw [h6]
  generalize (n - 2).choose 2 = C1 at *
  generalize r.choose 2 = C2 at *
  generalize (n - 2) * (n - 2) = P at *
  generalize r * r = R at *
  generalize n * n = Z at *
  omega

private noncomputable def E1088.cE1 (n : ℕ) : ℕ :=
  (22 + 2 * n + n ^ 2 + 2 * (3 * n ^ 2 + 7 * n + 1)) +
    n * (2 * n * (n + 12 * 6 ^ n) + 6 + E1088.kstar n) + 2 * n * (n + 12 * 6 ^ n) + 3

private theorem E1088.ratioE1_le (n D r : ℕ) (hn : 5 ≤ n) (hr : r ≤ n - 5) (Γ' : ℝ) (hΓ : 1 ≤ Γ') :
    E1088.ratioE1 n D r Γ' ≤ ((D + 2 : ℕ) : ℝ) ^ E1088.cE1 n * Γ' ^ E1088.cE1 n := by
  set a : ℝ := ((D + 2 : ℕ) : ℝ) with ha
  have ha2 : 2 ≤ a := by rw [ha]; push_cast; have := Nat.cast_nonneg (α := ℝ) D; linarith
  set A := a * Γ' with hA
  have hA2 : 2 ≤ A := by rw [hA]; nlinarith
  have hA1 : 1 ≤ A := by linarith
  have haA : a ≤ A := by rw [hA]; nlinarith
  have hΓA : Γ' ≤ A := by rw [hA]; nlinarith
  have mono : ∀ {p q : ℕ}, p ≤ q → A ^ p ≤ A ^ q := fun h => pow_le_pow_right₀ hA1 h
  set e0 := 22 + 2 * n + n ^ 2 + 2 * (3 * n ^ 2 + 7 * n + 1) with he0
  set N1 := 2 * n * (n + 12 * 6 ^ n) + 6 + E1088.kstar n with hN1
  have hK : ∀ p, E1088.Kp n r p ≤ 12 * 6 ^ n := fun p =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hth : ∀ p, p ≤ n - 4 - r → E1088.thInv n D r p Γ' ≤ A ^ (5 + E1088.kstar n) := by
    intro p hp
    unfold E1088.thInv
    have h16 : (16 : ℝ) ≤ A ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ A ^ 4 := pow_le_pow_left₀ (by norm_num) hA2 4
    have hak : a ^ E1088.ksl r p (E1088.Kp n r (p + 1)) ≤ A ^ E1088.kstar n :=
      (pow_le_pow_left₀ (by linarith) haA _).trans (mono (E1088.ksl_le_kstar n r p hn hr hp))
    calc 16 * Γ' * a ^ E1088.ksl r p (E1088.Kp n r (p + 1)) ≤ A ^ 4 * A * A ^ E1088.kstar n := by
          gcongr
      _ = A ^ (5 + E1088.kstar n) := by ring
  have hMsl : ∀ p, p ≤ n - 4 - r → E1088.MslHat n D r p Γ' ≤ A ^ N1 := by
    intro p hp
    unfold E1088.MslHat
    have h1 : (2 * n * (n + E1088.Kp n r (p + 1)) : ℝ) ≤ A ^ (2 * n * (n + 12 * 6 ^ n)) := by
      have := E1088.natCast_le_pow A hA2 (2 * n * (n + E1088.Kp n r (p + 1)))
      push_cast at this
      exact this.trans (mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hK _) _)))
    calc (2 * n * (n + E1088.Kp n r (p + 1)) : ℝ) * E1088.thInv n D r p Γ'
        ≤ A ^ (2 * n * (n + 12 * 6 ^ n)) * A ^ (5 + E1088.kstar n) :=
          mul_le_mul h1 (hth p hp) (by unfold E1088.thInv; positivity) (by positivity)
      _ ≤ A ^ N1 := by rw [← pow_add]; exact mono (by omega)
  have hcore : E1088.McoreHat n D r Γ' ≤ A ^ e0 := by
    unfold E1088.McoreHat
    have h20 : (2 : ℝ) ^ 20 ≤ A ^ 20 := pow_le_pow_left₀ (by norm_num) hA2 20
    have h4 : (4 : ℝ) ^ n ≤ A ^ (2 * n) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) n
    have hn2 : ((n : ℝ)) ^ 2 ≤ A ^ (n ^ 2) := by
      have := E1088.natCast_le_pow A hA2 (n ^ 2); push_cast at this; exact this
    have hG : Γ' ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by linarith) hΓA 2
    have hkc : a ^ (2 * E1088.kc n r) ≤ A ^ (2 * (3 * n ^ 2 + 7 * n + 1)) :=
      (pow_le_pow_left₀ (by linarith) haA _).trans
        (mono (Nat.mul_le_mul_left _ (E1088.kc_le n r (by omega))))
    calc (2 : ℝ) ^ 20 * 4 ^ n * n ^ 2 * Γ' ^ 2 * a ^ (2 * E1088.kc n r)
        ≤ A ^ 20 * A ^ (2 * n) * A ^ (n ^ 2) * A ^ 2 * A ^ (2 * (3 * n ^ 2 + 7 * n + 1)) := by
          gcongr
      _ = A ^ e0 := by rw [he0]; simp only [← pow_add]; ring_nf
  have haux : ∀ j, j ≤ n - 4 - r → E1088.mAux n D r Γ' j ≤ A ^ (e0 + j * N1) := by
    intro j
    induction j with
    | zero => intro _; simpa [E1088.mAux] using hcore
    | succ j ih =>
      intro hj
      simp only [E1088.mAux]
      have hN1' : 6 + E1088.kstar n ≤ N1 := by
        rw [hN1]; generalize 2 * n * (n + 12 * 6 ^ n) = Q; omega
      have hjN : e0 + (j + 1) * N1 = e0 + j * N1 + N1 := by ring
      apply max_le
      · exact (hMsl _ (by omega)).trans (mono (by rw [hjN]; omega))
      · have h1 := ih (by omega)
        have h2 := hth (n - 4 - r - (j + 1)) (by omega)
        have h0 : 0 ≤ E1088.thInv n D r (n - 4 - r - (j + 1)) Γ' := by unfold E1088.thInv; positivity
        calc 2 * E1088.thInv n D r (n - 4 - r - (j + 1)) Γ' * E1088.mAux n D r Γ' j
            ≤ A * A ^ (5 + E1088.kstar n) * A ^ (e0 + j * N1) :=
              mul_le_mul (mul_le_mul (by linarith) h2 h0 (by linarith)) h1
                (E1088.mAux_nonneg n D r Γ' hΓ j) (by positivity)
          _ = A ^ (e0 + j * N1 + 6 + E1088.kstar n) := by ring
          _ ≤ A ^ (e0 + (j + 1) * N1) := mono (by rw [hjN]; omega)
  have hm1 : E1088.mHat n D r Γ' 1 ≤ A ^ (e0 + n * N1) :=
    (haux _ (by omega)).trans (mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
  have hrest : (2 * n * (n + E1088.Kr n r) : ℝ) ≤ A ^ (2 * n * (n + 12 * 6 ^ n)) := by
    have := E1088.natCast_le_pow A hA2 (2 * n * (n + E1088.Kr n r))
    push_cast at this
    refine this.trans (mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hfin : E1088.ratioE1 n D r Γ' ≤ A ^ E1088.cE1 n := by
    unfold E1088.ratioE1
    set P := e0 + n * N1 + 2 * n * (n + 12 * 6 ^ n) with hP
    have e1 : A ^ (e0 + n * N1) ≤ A ^ P := mono (by omega)
    have e2 : A ^ (2 * n * (n + 12 * 6 ^ n)) ≤ A ^ P := mono (by omega)
    have e3 : A ^ E1088.cE1 n = A ^ P * A ^ 3 := by rw [← pow_add]; rfl
    have e5 : 8 ≤ A ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA2 3; norm_num at this; linarith
    have hP0 : 0 ≤ A ^ P := by positivity
    rw [e3]
    nlinarith
  calc E1088.ratioE1 n D r Γ' ≤ A ^ E1088.cE1 n := hfin
    _ = a ^ E1088.cE1 n * Γ' ^ E1088.cE1 n := by rw [hA, mul_pow]

private theorem E1088.iterate_families (n : ℕ) (hn : 5 ≤ n) (d D h r : ℕ) (hr : r ≤ n - 5) (X : Finset (ℝ^d))
    (hX : E1088.Ambient n D h X) (S W : Finset (ℝ^d)) (σ Γ' : ℝ) (hc : E1088.Config X S W r σ)
    (hσ : E1088.smin n D h ≤ σ) (hΓ' : 1 ≤ Γ') (hHR : E1088.HRholds S W σ Γ') (b : ℝ^d) (hb : b ∈ W)
    (hbig : E1088.Kr n r ≤ (E1088.Big S W b (E1088.ratioE1 n D r Γ' * σ)).card) :
    ∀ p, 1 ≤ p → p ≤ n - 4 - r → ∃ (B : Finset (ℝ^d)) (I : Finset ℕ) (C : ℕ → Finset (ℝ^d))
      (β : ℕ → ℝ^d → ℝ), E1088.RainbowFamily S W B I C β ∧ B ⊆ X ∧ B.card = p ∧ I.card = E1088.Kp n r p ∧
        ∀ k ∈ I, E1088.mHat n D r Γ' p * σ ≤ (C k).card := by
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans hσ
  have hσpos : 0 < σ := by linarith
  have hm0 : ∀ p, 0 ≤ E1088.mHat n D r Γ' p := fun p => E1088.mAux_nonneg n D r Γ' hΓ' _
  intro p hp1 hpq
  induction p, hp1 using Nat.le_induction with
  | base =>
    have hK1 : E1088.Kr n r = E1088.Kp n r 1 := by unfold E1088.Kr E1088.Kp; congr 2; omega
    set τ := E1088.ratioE1 n D r Γ' * σ with hτ
    have hrn : (r : ℝ) * (r + E1088.Kr n r) ≤ n * (n + E1088.Kr n r) := by
      have : (r : ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    have hn0 : (0 : ℝ) < n * (n + E1088.Kr n r) := by
      have : (5 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    have hm1 := hm0 1
    have hτbig : (r : ℝ) * (r + E1088.Kr n r) * σ < τ := by
      rw [hτ]; unfold E1088.ratioE1; nlinarith
    obtain ⟨C, β, hF, hC⟩ := E1088.initial_family X S W r σ τ hc hσpos b hb (E1088.Kr n r) hbig hτbig
    refine ⟨{b}, Finset.range (E1088.Kr n r), C, β, hF, Finset.singleton_subset_iff.2 (hc.subW hb), Finset.card_singleton b,
      by rw [Finset.card_range, hK1], ?_⟩
    intro k hk
    have := hC k hk
    have h2 : E1088.mHat n D r Γ' 1 * σ ≤ τ - r * (r + E1088.Kr n r) * σ := by
      rw [hτ]; unfold E1088.ratioE1; nlinarith
    linarith
  | succ p hp1 ih =>
    obtain ⟨B, I, C, β, hF, hBX, hB, hI, hM⟩ := ih (by omega)
    have hpq' : p < n - 4 - r := by omega
    have hstep := E1088.mHat_step n D r p Γ' hpq'
    set K := E1088.Kp n r (p + 1) with hKdef
    have hthpos : 0 < E1088.thInv n D r p Γ' := by unfold E1088.thInv; positivity
    have hMsl : 2 * n * (n + K) * σ * (16 * Γ' * ((D + 2 : ℕ) : ℝ) ^ E1088.ksl r B.card K) ≤
        E1088.mHat n D r Γ' p * σ := by
      rw [hB]
      have : E1088.MslHat n D r p Γ' ≤ E1088.mHat n D r Γ' p := by rw [hstep]; exact le_max_left _ _
      unfold E1088.MslHat E1088.thInv at this
      nlinarith
    have hI6 : 6 * K ≤ I.card := by
      rw [hI, hKdef]; unfold E1088.Kp
      have : 6 * (12 * 6 ^ (n - 4 - r - (p + 1))) = 12 * 6 ^ (n - 4 - r - p) := by
        rw [show n - 4 - r - p = (n - 4 - r - (p + 1)) + 1 by omega, pow_succ]; ring
      omega
    obtain ⟨c, hcI, I', hI'I, hI'c, C', β', hC'C, hF', hC'⟩ :=
      E1088.slicing_lemma_proved n (by omega) d D h r K (by omega) (by rw [hKdef]; unfold E1088.Kp; exact Nat.one_le_iff_ne_zero.2 (by positivity))
        X hX S W σ Γ' hc hσ hΓ' hHR B I C β hF (by omega) (by omega) hI6
        (by rw [hB]; exact E1088.ksl_le_kstar n r p hn hr (by omega)) (E1088.mHat n D r Γ' p * σ) hM hMsl
    refine ⟨Insert.insert c B, I', C', β', hF', ?_, ?_, hI'c, ?_⟩
    · obtain ⟨k, hk, hck⟩ := Finset.mem_biUnion.1 hcI
      exact Finset.insert_subset (hc.subW ((hF.Cne k hk).2 hck)) hBX
    · obtain ⟨k, hk, hck⟩ := Finset.mem_biUnion.1 hcI
      have hcB : c ∉ B := fun h => (hF.F4 k hk c hck).1 (Finset.mem_union_right _ h)
      rw [Finset.card_insert_of_notMem hcB, hB]
    · intro k hk
      have h1 := hC' k hk
      rw [hB] at h1
      have h2 : 2 * E1088.thInv n D r p Γ' * E1088.mHat n D r Γ' (p + 1) ≤ E1088.mHat n D r Γ' p := by
        rw [hstep]; exact le_max_right _ _
      have h3 : E1088.mHat n D r Γ' (p + 1) * σ ≤
          E1088.mHat n D r Γ' p * σ / (2 * (16 * Γ' * ((D + 2 : ℕ) : ℝ) ^ E1088.ksl r p K)) := by
        rw [le_div_iff₀ (by positivity)]
        unfold E1088.thInv at h2
        nlinarith
      linarith

private theorem E1088.theorem_E1_proved (n : ℕ) (hn : 5 ≤ n) :
    ∃ c : ℕ, ∀ (d D h r : ℕ), r ≤ n - 5 → ∀ (Γ' : ℝ), 1 ≤ Γ' →
      ∃ ratio : ℝ, 1 ≤ ratio ∧ ratio ≤ ((D + 2 : ℕ) : ℝ) ^ c * Γ' ^ c ∧
        ∀ (X : Finset (ℝ^d)), E1088.Ambient n D h X → ∀ (S W : Finset (ℝ^d)) (σ : ℝ),
          E1088.Config X S W r σ → E1088.smin n D h ≤ σ → E1088.HRholds S W σ Γ' →
          ∀ b ∈ W, (E1088.Big S W b (ratio * σ)).card < E1088.Kr n r := by
  refine ⟨E1088.cE1 n, fun d D h r hr Γ' hΓ' =>
    ⟨E1088.ratioE1 n D r Γ', ?_, E1088.ratioE1_le n D r hn hr Γ' hΓ', ?_⟩⟩
  · unfold E1088.ratioE1
    have := E1088.mAux_nonneg n D r Γ' hΓ' (n - 4 - r - 1)
    have h1 : (1 : ℝ) ≤ 2 * n * (n + E1088.Kr n r) := by
      have : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ E1088.Kr n r := Nat.cast_nonneg _
      nlinarith
    unfold E1088.mHat
    linarith
  · intro X hX S W σ hc hσ hHR b hb
    by_contra hcon
    push Not at hcon
    obtain ⟨B, I, C, β, hF, hBX, hB, hI, hM⟩ :=
      E1088.iterate_families n hn d D h r hr X hX S W σ Γ' hc hσ hΓ' hHR b hb hcon (n - 4 - r)
        (by omega) le_rfl
    refine E1088.core_lemma_proved n hn d D h r hr X hX S W σ Γ' hc hσ hΓ' hHR B I C β hF hBX hB ?_ ?_
    · rw [hI]; unfold E1088.Kp; simp
    · intro k hk
      have := hM k hk
      rw [E1088.mHat_top] at this
      unfold E1088.McoreHat at this
      exact this

private theorem E1088.two_dist {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α) (Q : Finset β)
    (f : α → ℝ) (g : β → ℝ) (ρ ρ' κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hN : ((((P ×ˢ Q).filter fun q => f q.1 ≠ ρ' ∧ g q.2 ≠ ρ ∧ f q.1 ≠ g q.2).card : ℕ) : ℝ) ≤
      κ ^ 4 * P.card * Q.card) :
    ∃ t : ℝ, (((P.filter fun x => f x ≠ ρ' ∧ f x ≠ t).card : ℕ) : ℝ) ≤ κ * P.card ∨
      (((Q.filter fun w => g w ≠ ρ ∧ g w ≠ t).card : ℕ) : ℝ) ≤ κ * Q.card := by
  classical
  set P1 := P.filter fun x => f x ≠ ρ' with hP1
  set Q1 := Q.filter fun w => g w ≠ ρ with hQ1
  set Pc : ℝ := (P.card : ℝ) with hPc
  set Qc : ℝ := (Q.card : ℝ) with hQc
  have hP0 : 0 ≤ Pc := Nat.cast_nonneg _
  have hQ0 : 0 ≤ Qc := Nat.cast_nonneg _
  by_cases ha : (P1.card : ℝ) ≤ κ * Pc
  · have hs : (P.filter fun x => f x ≠ ρ' ∧ f x ≠ ρ') ⊆ P1 := fun x hx =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.1⟩
    exact ⟨ρ', Or.inl (le_trans (by exact_mod_cast Finset.card_le_card hs) ha)⟩
  by_cases hb : (Q1.card : ℝ) ≤ κ * Qc
  · have hs : (Q.filter fun w => g w ≠ ρ ∧ g w ≠ ρ) ⊆ Q1 := fun w hw =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.1⟩
    exact ⟨ρ, Or.inr (le_trans (by exact_mod_cast Finset.card_le_card hs) hb)⟩
  push Not at ha hb
  set a : ℝ := (P1.card : ℝ) with hadef
  set b : ℝ := (Q1.card : ℝ) with hbdef
  let c : ℝ → ℕ := fun t => (Q1.filter fun w => g w = t).card
  have hQ1ne : Q1.Nonempty := by
    rw [← Finset.card_pos]; have : (0 : ℝ) < Q1.card := lt_of_le_of_lt (by positivity) hb
    exact_mod_cast this
  obtain ⟨t0, ht0, hmax0⟩ := Finset.exists_max_image (Q1.image g) c (hQ1ne.image g)
  have hmax : ∀ t, c t ≤ c t0 := by
    intro t
    by_cases ht : t ∈ Q1.image g
    · exact hmax0 t ht
    · have : c t = 0 := by
        simp only [c, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hwt; exact ht (Finset.mem_image.2 ⟨w, hw, hwt⟩)
      omega
  have hfib : ∀ s, s ≠ t0 → c s + c t0 ≤ Q1.card := by
    intro s hs
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    · rw [Finset.disjoint_left]; intro w h1 h2
      exact hs ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  set m : ℕ := ∑ x ∈ P1, c (f x) with hm
  have hmN : (P1.card * Q1.card : ℕ) ≤ m +
      ((P ×ˢ Q).filter fun q => f q.1 ≠ ρ' ∧ g q.2 ≠ ρ ∧ f q.1 ≠ g q.2).card := by
    have e1 : P1.card * Q1.card = ((P1 ×ˢ Q1).filter fun q => f q.1 = g q.2).card +
        ((P1 ×ˢ Q1).filter fun q => ¬ f q.1 = g q.2).card := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_product]
    have e2 : ((P1 ×ˢ Q1).filter fun q => f q.1 = g q.2).card = m := by
      rw [hm, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [c, Finset.card_filter]
      exact Finset.sum_congr rfl fun w _ => by by_cases h : f x = g w <;> simp [h, eq_comm]
    have e3 : ((P1 ×ˢ Q1).filter fun q => ¬ f q.1 = g q.2) ⊆
        ((P ×ˢ Q).filter fun q => f q.1 ≠ ρ' ∧ g q.2 ≠ ρ ∧ f q.1 ≠ g q.2) := by
      intro q hq
      obtain ⟨hq1, hne⟩ := Finset.mem_filter.1 hq
      obtain ⟨hx, hw⟩ := Finset.mem_product.1 hq1
      obtain ⟨hxP, hx'⟩ := Finset.mem_filter.1 hx
      obtain ⟨hwQ, hw'⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxP, hwQ⟩, hx', hw', hne⟩
    have := Finset.card_le_card e3
    omega
  have hmN' : a * b ≤ (m : ℝ) + κ ^ 4 * Pc * Qc := by
    have : ((P1.card * Q1.card : ℕ) : ℝ) ≤ (m : ℝ) +
        ((((P ×ˢ Q).filter fun q => f q.1 ≠ ρ' ∧ g q.2 ≠ ρ ∧ f q.1 ≠ g q.2).card : ℕ) : ℝ) := by
      exact_mod_cast hmN
    push_cast at this
    linarith
  set cs : ℝ := (c t0 : ℝ) with hcs
  have hm1 : (m : ℝ) ≤ a * cs := by
    have : m ≤ P1.card * c t0 := by
      rw [hm]
      calc ∑ x ∈ P1, c (f x) ≤ ∑ _x ∈ P1, c t0 := Finset.sum_le_sum fun x _ => hmax _
        _ = P1.card * c t0 := by rw [Finset.sum_const, smul_eq_mul]
    rw [hadef, hcs]; exact_mod_cast this
  set u := (P.filter fun x => f x ≠ ρ' ∧ f x ≠ t0).card with hu
  have hm2 : (m : ℝ) ≤ (a - u) * cs + u * (b - cs) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not P1 (fun x => f x = t0) (fun x => c (f x))
    have hu' : (P1.filter fun x => ¬ f x = t0).card = u := by
      rw [hu, hP1, Finset.filter_filter]
    have hu'' : (P1.filter fun x => f x = t0).card + u = P1.card := by
      rw [← hu', Finset.card_filter_add_card_filter_not]
    have s1 : ∑ x ∈ P1.filter (fun x => f x = t0), c (f x) =
        (P1.filter fun x => f x = t0).card * c t0 := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, smul_eq_mul]
    have s2 : ∑ x ∈ P1.filter (fun x => ¬ f x = t0), c (f x) ≤ u * (Q1.card - c t0) := by
      calc ∑ x ∈ P1.filter (fun x => ¬ f x = t0), c (f x)
          ≤ ∑ _x ∈ P1.filter (fun x => ¬ f x = t0), (Q1.card - c t0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have := hfib (f x) (Finset.mem_filter.1 hx).2
            omega
        _ = u * (Q1.card - c t0) := by rw [Finset.sum_const, smul_eq_mul, hu']
    have hcQ : c t0 ≤ Q1.card := Finset.card_le_card (Finset.filter_subset _ _)
    have : (m : ℝ) ≤ ((P1.filter fun x => f x = t0).card : ℝ) * cs + u * (b - cs) := by
      have h1 : m ≤ (P1.filter fun x => f x = t0).card * c t0 + u * (Q1.card - c t0) := by
        rw [hm, ← hsplit, s1]; omega
      have h2 : ((u * (Q1.card - c t0) : ℕ) : ℝ) = u * (b - cs) := by
        rw [Nat.cast_mul, Nat.cast_sub hcQ]
      have h3 : (m : ℝ) ≤ (((P1.filter fun x => f x = t0).card * c t0 : ℕ) : ℝ) +
          ((u * (Q1.card - c t0) : ℕ) : ℝ) := by exact_mod_cast h1
      rw [h2] at h3; push_cast at h3; exact h3
    have hpa : ((P1.filter fun x => f x = t0).card : ℝ) = a - u := by
      rw [hadef, ← hu'']; push_cast; ring
    rw [hpa] at this; exact this
  refine ⟨t0, Or.inl ?_⟩
  by_contra hcon
  push Not at hcon
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hcs0 : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have hcsb : cs ≤ b := by rw [hcs, hbdef]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have haP : a ≤ Pc := by rw [hadef, hPc]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have k1 : u * cs ≤ κ ^ 4 * Pc * Qc := by
    have : (a - u) * cs + u * (b - cs) ≤ (a - u) * cs + a * (b - cs) := by
      have hs : (P.filter fun x => f x ≠ ρ' ∧ f x ≠ t0) ⊆ P1 := fun x hx =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.1⟩
      have hua : (u : ℝ) ≤ a := by rw [hadef, hu]; exact_mod_cast Finset.card_le_card hs
      have : 0 ≤ b - cs := by linarith
      have := mul_le_mul_of_nonneg_right hua this
      linarith
    have e : (a - u) * cs + a * (b - cs) = a * b - u * cs := by ring
    linarith
  have k2 : a * b - κ ^ 4 * Pc * Qc ≤ a * cs := by linarith
  have hκP : κ * Pc < u := hcon
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hb0 : 0 < b := lt_of_le_of_lt (by positivity) hb
  have k3 : u * (a * b - κ ^ 4 * Pc * Qc) ≤ a * (κ ^ 4 * Pc * Qc) := by
    calc u * (a * b - κ ^ 4 * Pc * Qc) ≤ u * (a * cs) := mul_le_mul_of_nonneg_left k2 hu0
      _ = a * (u * cs) := by ring
      _ ≤ a * (κ ^ 4 * Pc * Qc) := mul_le_mul_of_nonneg_left k1 ha0.le
  have hκ2 : κ ^ 2 ≤ 1 / 4 := by nlinarith
  have hPQ0 : 0 ≤ κ ^ 2 * Pc * Qc := by positivity
  have hpos : κ ^ 2 * Pc * Qc * (1 - κ ^ 2) ≥ κ ^ 4 * Pc * Qc := by
    have := mul_nonneg hPQ0 (show 0 ≤ 1 - 2 * κ ^ 2 by linarith)
    have e : κ ^ 2 * Pc * Qc * (1 - κ ^ 2) - κ ^ 4 * Pc * Qc = κ ^ 2 * Pc * Qc * (1 - 2 * κ ^ 2) := by
      ring
    linarith
  have hab : a * b > κ * Pc * (κ * Qc) := by
    have : κ * Pc * (κ * Qc) ≤ a * (κ * Qc) := mul_le_mul_of_nonneg_right ha.le (by positivity)
    have : a * (κ * Qc) < a * b := mul_lt_mul_of_pos_left hb ha0
    linarith
  have hD : 0 < a * b - κ ^ 4 * Pc * Qc := by
    have e : κ * Pc * (κ * Qc) = κ ^ 2 * Pc * Qc := by ring
    have : κ ^ 4 * Pc * Qc ≤ κ ^ 2 * Pc * Qc := by
      have := mul_le_mul_of_nonneg_left (show κ ^ 2 ≤ 1 by linarith) hPQ0
      linarith [show κ ^ 2 * Pc * Qc * κ ^ 2 = κ ^ 4 * Pc * Qc by ring]
    linarith
  have k4 : κ * Pc * (a * b - κ ^ 4 * Pc * Qc) < a * (κ ^ 4 * Pc * Qc) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hκP hD) k3
  rcases eq_or_lt_of_le hκ0 with hκe | hκpos
  · subst hκe; norm_num at k4
  have hPpos : 0 < Pc := by
    by_contra h; push Not at h; have : Pc = 0 := le_antisymm h hP0; rw [this] at ha; linarith
  have k5 : a * b - κ ^ 4 * Pc * Qc < a * (κ ^ 3 * Qc) := by
    have hkP : 0 < κ * Pc := mul_pos hκpos hPpos
    have : κ * Pc * (a * b - κ ^ 4 * Pc * Qc) < κ * Pc * (a * (κ ^ 3 * Qc)) := by
      calc κ * Pc * (a * b - κ ^ 4 * Pc * Qc) < a * (κ ^ 4 * Pc * Qc) := k4
        _ = κ * Pc * (a * (κ ^ 3 * Qc)) := by ring
    exact lt_of_mul_lt_mul_left this hkP.le
  have k6 : a * (b - κ ^ 3 * Qc) ≥ κ * Pc * (κ * Qc * (1 - κ ^ 2)) := by
    have e1 : b - κ ^ 3 * Qc ≥ κ * Qc * (1 - κ ^ 2) := by
      linarith [show κ * Qc * (1 - κ ^ 2) = κ * Qc - κ ^ 3 * Qc by ring]
    have e2 : 0 ≤ κ * Qc * (1 - κ ^ 2) := by
      have : 0 ≤ 1 - κ ^ 2 := by nlinarith
      positivity
    calc a * (b - κ ^ 3 * Qc) ≥ a * (κ * Qc * (1 - κ ^ 2)) := mul_le_mul_of_nonneg_left e1 ha0.le
      _ ≥ κ * Pc * (κ * Qc * (1 - κ ^ 2)) := mul_le_mul_of_nonneg_right ha.le e2
  have e1 : a * (b - κ ^ 3 * Qc) = a * b - a * (κ ^ 3 * Qc) := by ring
  have e2 : κ * Pc * (κ * Qc * (1 - κ ^ 2)) = κ ^ 2 * Pc * Qc * (1 - κ ^ 2) := by ring
  linarith

private theorem E1088.rainbow_subset {d : ℕ} {A B : Finset (ℝ^d)} (h : A ⊆ B) (hB : E1088.Rainbow B) : E1088.Rainbow A :=
  fun a ha a' ha' c hc c' hc' => hB a (h ha) a' (h ha') c (h hc) c' (h hc')

private theorem E1088.removal_bound' {d : ℕ} {X S W : Finset (ℝ^d)} {r : ℕ} {σ : ℝ} (hc : E1088.Config X S W r σ)
    {S' : Finset (ℝ^d)} (hS' : S' ⊆ S) (T0 : Finset ℝ) (hT0 : ∀ t ∈ T0, 0 < t) :
    ((S'.biUnion fun s => W.filter fun x => Dist.dist x s ∈ T0).card : ℝ) ≤ S'.card * (T0.card * σ) := by
  classical
  have hsub : (S'.biUnion fun s => W.filter fun x => Dist.dist x s ∈ T0) ⊆
      S'.biUnion fun s => T0.biUnion fun t => W.filter fun x => Dist.dist x s = t := by
    intro x hx
    obtain ⟨s, hs, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨hxW, ht⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨_, ht, Finset.mem_filter.2 ⟨hxW, rfl⟩⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ s ∈ S', ((T0.biUnion fun t => W.filter fun x => Dist.dist x s = t).card : ℝ) ≤
      T0.card * σ := by
    intro s hs
    have := Finset.card_biUnion_le (s := T0) (t := fun t => W.filter fun x => Dist.dist x s = t)
    calc ((T0.biUnion fun t => W.filter fun x => Dist.dist x s = t).card : ℝ)
        ≤ ∑ t ∈ T0, ((W.filter fun x => Dist.dist x s = t).card : ℝ) := by exact_mod_cast this
      _ ≤ ∑ _t ∈ T0, σ := Finset.sum_le_sum fun t ht => (hc.cap s (hS' hs) t (hT0 t ht)).le
      _ = T0.card * σ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ((S'.biUnion fun s => W.filter fun x => Dist.dist x s ∈ T0).card : ℝ)
      ≤ ∑ s ∈ S', ((T0.biUnion fun t => W.filter fun x => Dist.dist x s = t).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ _s ∈ S', (T0.card * σ) := Finset.sum_le_sum h2
    _ = S'.card * (T0.card * σ) := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem E1088.config_point_facts {d : ℕ} {X S W : Finset (ℝ^d)} {r : ℕ} {σ : ℝ} (hc : E1088.Config X S W r σ)
    {x : ℝ^d} (hx : x ∈ W) :
    (∀ y ∈ S, ∀ y' ∈ S, Dist.dist x y = Dist.dist x y' → y = y') ∧ ∀ y ∈ S, Dist.dist x y ∉ E1088.dists S := by
  have hxS : x ∉ S := fun h => Finset.disjoint_left.1 hc.disj hx h
  have hxR := hc.ext x hx
  refine ⟨fun y hy y' hy' h => ?_, fun y hy h => ?_⟩
  · have hxy : x ≠ y := fun e => hxS (e ▸ hy)
    have hxy' : x ≠ y' := fun e => hxS (e ▸ hy')
    rcases hxR x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self _ _) y'
      (Finset.mem_insert_of_mem hy') hxy hxy' h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact absurd h1 hxy'
  · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 h
    obtain ⟨hq1, hq2, hq12⟩ := Finset.mem_offDiag.1 hq
    have hxy : x ≠ y := fun e => hxS (e ▸ hy)
    rcases hxR x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) q.1
      (Finset.mem_insert_of_mem hq1) q.2 (Finset.mem_insert_of_mem hq2) hxy hq12 hqe.symm with
      ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hxS (h1 ▸ hq1)
    · exact hxS (h1 ▸ hq2)

private noncomputable def E1088.kA (n : ℕ) : ℕ := (n - 2).choose 2 + 3 + (n - 4)

private noncomputable def E1088.QA (n D : ℕ) : ℝ := 2 ^ 27 * n ^ 2 * (((D + 2 : ℕ) : ℝ) ^ E1088.kA n) ^ 5

private noncomputable def E1088.TA {d : ℕ} (S' : Finset (ℝ^d)) (a b : ℝ^d) : Finset (ℝ^d) := Insert.insert b (Insert.insert a S')

private noncomputable def E1088.SmA {d : ℕ} (S' : Finset (ℝ^d)) (a b : ℝ^d) (ρ : ℝ) : Finset ℝ :=
  Insert.insert ρ (Insert.insert (Dist.dist a b) (S'.image (Dist.dist b) ∪ S'.image (Dist.dist a)))

private noncomputable def E1088.CoverA {d : ℕ} (S' C : Finset (ℝ^d)) (a b : ℝ^d) (ρ1 ρ2 : ℝ) (K' : ℝ) : Prop :=
  ∃ t : ℝ, 16 * K' * (((C.filter fun x => Dist.dist x a ∉ E1088.dists (E1088.TA S' a b) ∪ {ρ1, ρ2, t} ∧
    ∀ s ∈ S', Dist.dist x a ≠ Dist.dist x s).card : ℕ) : ℝ) ≤ C.card

private def E1088.StepACtx {d : ℕ} (n D h j : ℕ) (X S W S' : Finset (ℝ^d)) (σ : ℝ) (a b : ℝ^d) (ρ1 ρ2 : ℝ) : Prop :=
  (4 ≤ n) ∧
  (E1088.Ambient n D h X) ∧
  (E1088.Config X S W j σ) ∧
  (E1088.smin n D h ≤ σ) ∧
  (S' ⊆ S) ∧
  (S'.card = n - 4) ∧
  (b ∈ W) ∧
  (a ∈ W) ∧
  (a ≠ b) ∧
  (ρ1 ≠ ρ2) ∧
  (0 < ρ1) ∧
  (0 < ρ2) ∧
  (ρ1 ∉ E1088.Rb S b) ∧
  (ρ2 ∉ E1088.Rb S b) ∧
  (Dist.dist a b ≠ ρ1) ∧
  (Dist.dist a b ≠ ρ2) ∧
  (E1088.Rainbow (Insert.insert a (Insert.insert b S))) ∧
  (∀ s ∈ S', Dist.dist a s ≠ ρ1 ∧ Dist.dist a s ≠ ρ2)

private theorem E1088.StepACtx.hn {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    4 ≤ n := self.1

private theorem E1088.StepACtx.amb {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    E1088.Ambient n D h X := self.2.1

private theorem E1088.StepACtx.conf {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    E1088.Config X S W j σ := self.2.2.1

private theorem E1088.StepACtx.hσ {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    E1088.smin n D h ≤ σ := self.2.2.2.1

private theorem E1088.StepACtx.sub {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    S' ⊆ S := self.2.2.2.2.1

private theorem E1088.StepACtx.card {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    S'.card = n - 4 := self.2.2.2.2.2.1

private theorem E1088.StepACtx.hb {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    b ∈ W := self.2.2.2.2.2.2.1

private theorem E1088.StepACtx.ha {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    a ∈ W := self.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.hab {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    a ≠ b := self.2.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.hρ {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    ρ1 ≠ ρ2 := self.2.2.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.ρ1pos {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    0 < ρ1 := self.2.2.2.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.ρ2pos {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    0 < ρ2 := self.2.2.2.2.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.ρ1R {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    ρ1 ∉ E1088.Rb S b := self.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.ρ2R {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    ρ2 ∉ E1088.Rb S b := self.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.a1 {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    Dist.dist a b ≠ ρ1 := self.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.a2 {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    Dist.dist a b ≠ ρ2 := self.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.rb {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    E1088.Rainbow (Insert.insert a (Insert.insert b S)) := self.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem E1088.StepACtx.aS {d : ℕ} {n D h j : ℕ} {X S W S' : Finset (ℝ^d)} {σ : ℝ} {a b : ℝ^d} {ρ1 ρ2 : ℝ} (self : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    ∀ s ∈ S', Dist.dist a s ≠ ρ1 ∧ Dist.dist a s ≠ ρ2 := self.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem E1088.StepACtx.notS {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) {x : ℝ^d} (hx : x ∈ W) :
    x ∉ S := fun h => Finset.disjoint_left.1 cx.conf.disj hx h

private theorem E1088.StepACtx.card_T {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    (E1088.TA S' a b).card = n - 2 := by
  have haS : a ∉ S' := fun h => cx.notS cx.ha (cx.sub h)
  have hbS : b ∉ Insert.insert a S' := by
    simp only [Finset.mem_insert, not_or]; exact ⟨cx.hab.symm, fun h => cx.notS cx.hb (cx.sub h)⟩
  rw [E1088.TA, Finset.card_insert_of_notMem hbS, Finset.card_insert_of_notMem haS, cx.card]
  have := cx.hn; omega

private theorem E1088.StepACtx.rainbow_T {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) :
    E1088.Rainbow (E1088.TA S' a b) := by
  refine E1088.rainbow_subset ?_ cx.rb
  intro y hy
  simp only [E1088.TA, Finset.mem_insert] at hy ⊢
  rcases hy with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (cx.sub h))

private theorem E1088.StepACtx.T_sub {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) : E1088.TA S' a b ⊆ X := by
  intro y hy
  simp only [E1088.TA, Finset.mem_insert] at hy
  rcases hy with h | h | h
  · exact h ▸ cx.conf.subW cx.hb
  · exact h ▸ cx.conf.subW cx.ha
  · exact cx.conf.subX (cx.sub h)

private theorem E1088.dists_TA_subset {d : ℕ} (S' : Finset (ℝ^d)) (a b : ℝ^d) :
    E1088.dists (E1088.TA S' a b) ⊆ E1088.dists S' ∪ S'.image (Dist.dist a) ∪ (Insert.insert a S').image (Dist.dist b) := by
  intro v hv
  rcases Finset.mem_union.1 (E1088.dists_insert_subset _ b hv) with h | h
  · rcases Finset.mem_union.1 (E1088.dists_insert_subset _ a h) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  · exact Finset.mem_union_right _ h

private theorem E1088.dists_subset_of_subset {d : ℕ} {A B : Finset (ℝ^d)} (h : A ⊆ B) : E1088.dists A ⊆ E1088.dists B := by
  intro v hv
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.1 hq
  exact Finset.mem_image.2 ⟨q, Finset.mem_offDiag.2 ⟨h h1, h h2, h12⟩, rfl⟩

private theorem E1088.StepACtx.rho_notin {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) {ρ : ℝ}
    (hρR : ρ ∉ E1088.Rb S b) (hab : Dist.dist a b ≠ ρ) (has : ∀ s ∈ S', Dist.dist a s ≠ ρ) :
    ρ ∉ E1088.dists (E1088.TA S' a b) := by
  intro h
  rcases Finset.mem_union.1 (E1088.dists_TA_subset S' a b h) with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact hρR (Finset.mem_union_left _ (E1088.dists_subset_of_subset cx.sub h))
    · obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 h
      exact has s hs hse
  · obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 h
    rcases Finset.mem_insert.1 hz with ez | hz
    · rw [ez, dist_comm] at hze; exact hab hze
    · exact hρR (Finset.mem_union_right _ (Finset.mem_image.2 ⟨z, cx.sub hz, hze⟩))

private theorem E1088.StepACtx.SmA_pos {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ t ∈ E1088.SmA S' a b ρ, 0 < t := by
  intro t ht
  simp only [E1088.SmA, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact hρ
  · exact dist_pos.2 cx.hab
  · exact dist_pos.2 fun e => cx.notS cx.hb (e ▸ cx.sub hs)
  · exact dist_pos.2 fun e => cx.notS cx.ha (e ▸ cx.sub hs)

private theorem E1088.StepACtx.SmA_card {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) (ρ : ℝ) :
    (E1088.SmA S' a b ρ).card ≤ 2 * (n - 4) + 2 := by
  have e1 := Finset.card_insert_le ρ (Insert.insert (Dist.dist a b) (S'.image (Dist.dist b) ∪ S'.image (Dist.dist a)))
  have e2 := Finset.card_insert_le (Dist.dist a b) (S'.image (Dist.dist b) ∪ S'.image (Dist.dist a))
  have e3 := Finset.card_union_le (S'.image (Dist.dist b)) (S'.image (Dist.dist a))
  have e4 := Finset.card_image_le (s := S') (f := Dist.dist b)
  have e5 := Finset.card_image_le (s := S') (f := Dist.dist a)
  rw [cx.card] at e4 e5
  simp only [E1088.SmA]
  omega

private theorem E1088.StepACtx.step2 {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρT : ρ ∉ E1088.dists (E1088.TA S' a b)) (hab : Dist.dist a b ≠ ρ) {x : ℝ^d} (hx : x ∈ W)
    (hxb : Dist.dist x b = ρ) (hng : ¬ E1088.Rainbow (Insert.insert x (E1088.TA S' a b))) :
    Dist.dist x a ∈ E1088.dists (E1088.TA S' a b) ∪ {ρ} ∨ (∃ s ∈ S', Dist.dist x a = Dist.dist x s) ∨
      (∃ s ∈ S', Dist.dist x s ∈ E1088.SmA S' a b ρ) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hxS := cx.notS hx
  have hxb' : x ≠ b := fun e => by rw [e, dist_self] at hxb; linarith
  have hxa : x ≠ a := fun e => hab (by rw [← e]; exact hxb)
  have hxT : x ∉ E1088.TA S' a b := by
    simp only [E1088.TA, Finset.mem_insert, not_or]; exact ⟨hxb', hxa, fun h => hxS (cx.sub h)⟩
  obtain ⟨hinjS, houtS⟩ := E1088.config_point_facts cx.conf hx
  have hxaT : Dist.dist x a ∉ E1088.dists (E1088.TA S' a b) := fun h => h1 (Finset.mem_union_left _ h)
  have hxaρ : Dist.dist x a ≠ ρ := fun h => h1 (Finset.mem_union_right _ (Finset.mem_singleton.2 h))
  have hSm : ∀ s ∈ S', Dist.dist x s ≠ ρ ∧ Dist.dist x s ≠ Dist.dist a b ∧ (∀ s' ∈ S', Dist.dist x s ≠ Dist.dist b s') ∧
      ∀ s' ∈ S', Dist.dist x s ≠ Dist.dist a s' := by
    intro s hs
    have := h3 s hs
    simp only [E1088.SmA, Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at this
    obtain ⟨e1, e2, e3, e4⟩ := this
    exact ⟨e1, e2, fun s' hs' h => e3 s' hs' h.symm, fun s' hs' h => e4 s' hs' h.symm⟩
  refine hng (E1088.rainbow_insert_one _ x cx.rainbow_T hxT ?_ ?_)
  · intro y hy y' hy' hyy
    simp only [E1088.TA, Finset.mem_insert] at hy hy'
    rcases hy with ey | ey | hy <;> rcases hy' with ey' | ey' | hy'
    · exact ey.trans ey'.symm
    · rw [ey, ey', hxb] at hyy; exact absurd hyy.symm hxaρ
    · rw [ey, hxb] at hyy; exact absurd hyy.symm (hSm y' hy').1
    · rw [ey, ey', hxb] at hyy; exact absurd hyy hxaρ
    · exact ey.trans ey'.symm
    · rw [ey] at hyy; exact absurd hyy (h2 y' hy')
    · rw [ey', hxb] at hyy; exact absurd hyy (hSm y hy).1
    · rw [ey'] at hyy; exact absurd hyy.symm (h2 y hy)
    · exact hinjS y (cx.sub hy) y' (cx.sub hy') hyy
  · intro y hy hmem
    simp only [E1088.TA, Finset.mem_insert] at hy
    rcases hy with ey | ey | hy
    · rw [ey, hxb] at hmem; exact hρT hmem
    · rw [ey] at hmem; exact hxaT hmem
    · rcases Finset.mem_union.1 (E1088.dists_TA_subset S' a b hmem) with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact houtS y (cx.sub hy) (E1088.dists_subset_of_subset cx.sub h)
        · obtain ⟨s', hs', he⟩ := Finset.mem_image.1 h
          exact (hSm y hy).2.2.2 s' hs' he.symm
      · obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 h
        rcases Finset.mem_insert.1 hz with ez | hz
        · rw [ez, dist_comm] at hze; exact (hSm y hy).2.1 hze.symm
        · exact (hSm y hy).2.2.1 z hz hze.symm

private theorem E1088.StepACtx.notT {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hab : Dist.dist a b ≠ ρ) {x : ℝ^d} (hx : x ∈ W) (hxb : Dist.dist x b = ρ) : x ∉ E1088.TA S' a b := by
  have hxb' : x ≠ b := fun e => by rw [e, dist_self] at hxb; linarith
  have hxa : x ≠ a := fun e => hab (by rw [← e]; exact hxb)
  simp only [E1088.TA, Finset.mem_insert, not_or]
  exact ⟨hxb', hxa, fun h => cx.notS hx (cx.sub h)⟩

private theorem E1088.four_pow_mu_le (n D h : ℕ) (σ : ℝ) (hσ : E1088.smin n D h ≤ σ) :
    4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) ≤ σ := by
  have h1 := E1088.LRcost_mono (D + 2) (E1088.kG_le_kstar n)
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hL := E1088.one_le_LRcost (E1088.kstar n) (D + 2)
  have h2 : E1088.LRcost (E1088.kG n) (D + 2) * h ≤ E1088.LRcost (E1088.kstar n) (D + 2) * h :=
    mul_le_mul_of_nonneg_right h1 h0
  have h4 : (4 : ℝ) ^ (n - 2) ≤ 4 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4' : (0 : ℝ) ≤ 4 ^ (n - 2) := by positivity
  have h3 : 4 ^ (n - 2) * (E1088.LRcost (E1088.kstar n) (D + 2) * h) ≤ E1088.smin n D h := by
    unfold E1088.smin
    have : 0 ≤ E1088.LRcost (E1088.kstar n) (D + 2) * h := by positivity
    have e : 4 ^ (n - 2) * (E1088.LRcost (E1088.kstar n) (D + 2) * h) ≤
        4 ^ (n + 1) * (E1088.LRcost (E1088.kstar n) (D + 2) * h) := mul_le_mul_of_nonneg_right h4 this
    nlinarith
  have := mul_le_mul_of_nonneg_left h2 h4'
  linarith

private theorem E1088.StepACtx.S2 {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) (Pg Qg : Finset (ℝ^d))
    (hPg : ∀ x ∈ Pg, x ∈ W ∧ Dist.dist x b = ρ1 ∧ E1088.Rainbow (Insert.insert x (E1088.TA S' a b)))
    (hQg : ∀ w ∈ Qg, w ∈ W ∧ Dist.dist w b = ρ2 ∧ E1088.Rainbow (Insert.insert w (E1088.TA S' a b))) :
    ((((Qg ×ˢ Pg).filter fun q => Dist.dist q.1 a ≠ ρ1 ∧ Dist.dist q.2 a ≠ ρ2 ∧ Dist.dist q.1 a ≠ Dist.dist q.2 a).card
      : ℕ) : ℝ) ≤ (4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) + n ^ 2 * σ) * (Pg.card + Qg.card) := by
  classical
  set T := E1088.TA S' a b with hTdef
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans cx.hσ
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hTn : T.card + 2 = n := by rw [cx.card_T]; have := cx.hn; omega
  have hT1 : T.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  have hPQ : Disjoint Pg Qg := by
    rw [Finset.disjoint_left]; intro x hxP hxQ
    exact cx.hρ ((hPg x hxP).2.1.symm.trans (hQg x hxQ).2.1)
  have hLD := E1088.G1_pairs n D h X T Pg Qg cx.amb.free cx.amb.dim cx.amb.half cx.T_sub hTn hT1
    (fun x hx => cx.conf.subW (hPg x hx).1) (fun x hx => cx.conf.subW (hQg x hx).1) hPQ
    (fun x hx => ⟨cx.notT cx.ρ1pos cx.a1 (hPg x hx).1 (hPg x hx).2.1, (hPg x hx).2.2⟩)
    (fun x hx => ⟨cx.notT cx.ρ2pos cx.a2 (hQg x hx).1 (hQg x hx).2.1, (hQg x hx).2.2⟩)
  let R : ℝ^d → Finset ℝ := fun w => Insert.insert ρ2 (Insert.insert (Dist.dist w a) (S'.image (Dist.dist w)))
  set Cl1 := (Qg ×ˢ Pg).filter fun q => ∃ s ∈ S', Dist.dist q.2 s ∈ R q.1 with hCl1
  set Cl2 := (Qg ×ˢ Pg).filter fun q => ∃ s ∈ S', Dist.dist q.1 s ∈ ({ρ1, Dist.dist q.2 a} : Finset ℝ)
    with hCl2
  have hsub : ((Qg ×ˢ Pg).filter fun q => Dist.dist q.1 a ≠ ρ1 ∧ Dist.dist q.2 a ≠ ρ2 ∧
      Dist.dist q.1 a ≠ Dist.dist q.2 a) ⊆
      ((Qg ×ˢ Pg).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2)) ∪ Cl1 ∪ Cl2 := by
    intro q hq
    obtain ⟨hqp, hq1, hq2, hq3⟩ := Finset.mem_filter.1 hq
    obtain ⟨hw, hx⟩ := Finset.mem_product.1 hqp
    by_cases hd : Disjoint (E1088.labels T q.1) (E1088.labels T q.2)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hqp, hd⟩))
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨v, hvw, hvx⟩ := hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hvw
    obtain ⟨y', hy', he⟩ := Finset.mem_image.1 hvx
    have hwb := (hQg _ hw).2.1
    have hxb := (hPg _ hx).2.1
    have c1 : ∀ s ∈ S', Dist.dist q.2 s ∈ R q.1 → q ∈ ((Qg ×ˢ Pg).filter fun q =>
        Disjoint (E1088.labels T q.1) (E1088.labels T q.2)) ∪ Cl1 ∪ Cl2 := fun s hs hm =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqp, s, hs, hm⟩))
    have c2 : ∀ s ∈ S', Dist.dist q.1 s ∈ ({ρ1, Dist.dist q.2 a} : Finset ℝ) → q ∈ ((Qg ×ˢ Pg).filter
        fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2)) ∪ Cl1 ∪ Cl2 := fun s hs hm =>
      Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqp, s, hs, hm⟩)
    simp only [hTdef, E1088.TA, Finset.mem_insert] at hy hy'
    rcases hy with ey | ey | hy <;> rcases hy' with ey' | ey' | hy'
    · rw [ey, ey', hwb, hxb] at he; exact absurd he cx.hρ
    · rw [ey, ey', hwb] at he; exact absurd he hq2
    · rw [ey, hwb] at he; exact c1 y' hy' (by simp [R, he])
    · rw [ey, ey', hxb] at he; exact absurd he.symm hq1
    · rw [ey, ey'] at he; exact absurd he.symm hq3
    · rw [ey] at he; exact c1 y' hy' (by simp [R, he])
    · rw [ey', hxb] at he; exact c2 y hy (by simp [he])
    · rw [ey'] at he; exact c2 y hy (by simp [he])
    · exact c1 y' hy' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨y, hy, he.symm⟩)))
  have hCl1c : (Cl1.card : ℝ) ≤ Qg.card * ((n - 4 : ℕ) * ((n - 2 : ℕ) * σ)) := by
    have hcount : Cl1.card = ∑ w ∈ Qg, (Pg.filter fun x => ∃ s ∈ S', Dist.dist x s ∈ R w).card := by
      rw [hCl1, Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun w _ => by simp only [Finset.card_filter]
    have hper : ∀ w ∈ Qg, (((Pg.filter fun x => ∃ s ∈ S', Dist.dist x s ∈ R w).card : ℕ) : ℝ) ≤
        (n - 4 : ℕ) * ((n - 2 : ℕ) * σ) := by
      intro w hw
      obtain ⟨hwW, hwb, -⟩ := hQg w hw
      have hwa : w ≠ a := fun e => cx.a2 (by rw [← e]; exact hwb)
      have hpos : ∀ t ∈ R w, 0 < t := by
        intro t ht
        simp only [R, Finset.mem_insert, Finset.mem_image] at ht
        rcases ht with rfl | rfl | ⟨s, hs, rfl⟩
        · exact cx.ρ2pos
        · exact dist_pos.2 hwa
        · exact dist_pos.2 fun e => cx.notS hwW (e ▸ cx.sub hs)
      have hRc : (R w).card ≤ n - 2 := by
        have e1 := Finset.card_insert_le ρ2 (Insert.insert (Dist.dist w a) (S'.image (Dist.dist w)))
        have e2 := Finset.card_insert_le (Dist.dist w a) (S'.image (Dist.dist w))
        have e3 := Finset.card_image_le (s := S') (f := Dist.dist w)
        rw [cx.card] at e3
        have := cx.hn
        simp only [R]; omega
      have hs : (Pg.filter fun x => ∃ s ∈ S', Dist.dist x s ∈ R w) ⊆
          S'.biUnion fun s => W.filter fun x => Dist.dist x s ∈ R w := by
        intro x hx
        obtain ⟨hxP, s, hs, hm⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨(hPg x hxP).1, hm⟩⟩
      have h1 := E1088.removal_bound' cx.conf cx.sub (R w) hpos
      rw [cx.card] at h1
      have h2 : ((R w).card : ℝ) ≤ (n - 2 : ℕ) := by exact_mod_cast hRc
      have h3 : ((n - 4 : ℕ) : ℝ) * ((R w).card * σ) ≤ (n - 4 : ℕ) * ((n - 2 : ℕ) * σ) := by gcongr
      exact (by exact_mod_cast Finset.card_le_card hs : (_ : ℝ) ≤ _).trans (h1.trans h3)
    rw [hcount]; push_cast
    calc ∑ w ∈ Qg, (((Pg.filter fun x => ∃ s ∈ S', Dist.dist x s ∈ R w).card : ℕ) : ℝ)
        ≤ ∑ _w ∈ Qg, ((n - 4 : ℕ) * ((n - 2 : ℕ) * σ) : ℝ) := Finset.sum_le_sum hper
      _ = Qg.card * ((n - 4 : ℕ) * ((n - 2 : ℕ) * σ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hCl2c : (Cl2.card : ℝ) ≤ Pg.card * ((n - 4 : ℕ) * (2 * σ)) := by
    have hcount : Cl2.card = ∑ x ∈ Pg,
        (Qg.filter fun w => ∃ s ∈ S', Dist.dist w s ∈ ({ρ1, Dist.dist x a} : Finset ℝ)).card := by
      rw [hCl2, Finset.card_filter, Finset.sum_product_right]
      exact Finset.sum_congr rfl fun x _ => by simp only [Finset.card_filter]
    have hper : ∀ x ∈ Pg, (((Qg.filter fun w => ∃ s ∈ S',
        Dist.dist w s ∈ ({ρ1, Dist.dist x a} : Finset ℝ)).card : ℕ) : ℝ) ≤ (n - 4 : ℕ) * (2 * σ) := by
      intro x hx
      obtain ⟨hxW, hxb, -⟩ := hPg x hx
      have hxa : x ≠ a := fun e => cx.a1 (by rw [← e]; exact hxb)
      have hpos : ∀ t ∈ ({ρ1, Dist.dist x a} : Finset ℝ), 0 < t := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact cx.ρ1pos
        · exact dist_pos.2 hxa
      have hs : (Qg.filter fun w => ∃ s ∈ S', Dist.dist w s ∈ ({ρ1, Dist.dist x a} : Finset ℝ)) ⊆
          S'.biUnion fun s => W.filter fun w => Dist.dist w s ∈ ({ρ1, Dist.dist x a} : Finset ℝ) := by
        intro w hw
        obtain ⟨hwQ, s, hs, hm⟩ := Finset.mem_filter.1 hw
        exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨(hQg w hwQ).1, hm⟩⟩
      have h1 := E1088.removal_bound' cx.conf cx.sub ({ρ1, Dist.dist x a} : Finset ℝ) hpos
      rw [cx.card] at h1
      have h2 : (({ρ1, Dist.dist x a} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
      have h3 : ((n - 4 : ℕ) : ℝ) * ((({ρ1, Dist.dist x a} : Finset ℝ).card : ℝ) * σ) ≤
          (n - 4 : ℕ) * (2 * σ) := by gcongr
      exact (by exact_mod_cast Finset.card_le_card hs : (_ : ℝ) ≤ _).trans (h1.trans h3)
    rw [hcount]; push_cast
    calc ∑ x ∈ Pg, (((Qg.filter fun w => ∃ s ∈ S',
          Dist.dist w s ∈ ({ρ1, Dist.dist x a} : Finset ℝ)).card : ℕ) : ℝ)
        ≤ ∑ _x ∈ Pg, ((n - 4 : ℕ) * (2 * σ) : ℝ) := Finset.sum_le_sum hper
      _ = Pg.card * ((n - 4 : ℕ) * (2 * σ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have htot : ((((Qg ×ˢ Pg).filter fun q => Dist.dist q.1 a ≠ ρ1 ∧ Dist.dist q.2 a ≠ ρ2 ∧
      Dist.dist q.1 a ≠ Dist.dist q.2 a).card : ℕ) : ℝ) ≤
      (((Qg ×ˢ Pg).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2)).card : ℝ) +
        Cl1.card + Cl2.card := by
    have e1 := Finset.card_le_card hsub
    have e2 := Finset.card_union_le (((Qg ×ˢ Pg).filter fun q =>
      Disjoint (E1088.labels T q.1) (E1088.labels T q.2)) ∪ Cl1) Cl2
    have e3 := Finset.card_union_le ((Qg ×ˢ Pg).filter fun q =>
      Disjoint (E1088.labels T q.1) (E1088.labels T q.2)) Cl1
    have : ((Qg ×ˢ Pg).filter fun q => Dist.dist q.1 a ≠ ρ1 ∧ Dist.dist q.2 a ≠ ρ2 ∧
        Dist.dist q.1 a ≠ Dist.dist q.2 a).card ≤ ((Qg ×ˢ Pg).filter fun q =>
          Disjoint (E1088.labels T q.1) (E1088.labels T q.2)).card + Cl1.card + Cl2.card := by omega
    exact_mod_cast this
  have hn1 : ((n - 4 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ≤ n ^ 2 := by
    have : (n - 4) * (n - 2) ≤ n ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    exact_mod_cast this
  have hn2 : ((n - 4 : ℕ) : ℝ) * 2 ≤ n ^ 2 := by
    have : (n - 4) * 2 ≤ n ^ 2 := by
      rw [sq]
      have h2 : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by have := cx.hn; omega)
      omega
    exact_mod_cast this
  have hP0 : (0 : ℝ) ≤ Pg.card := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Qg.card := Nat.cast_nonneg _
  have e1 : (Qg.card : ℝ) * ((n - 4 : ℕ) * ((n - 2 : ℕ) * σ)) ≤ Qg.card * (n ^ 2 * σ) := by
    apply mul_le_mul_of_nonneg_left _ hQ0
    have := mul_le_mul_of_nonneg_right hn1 hσ0
    linarith [show ((n - 4 : ℕ) : ℝ) * ((n - 2 : ℕ) * σ) = (n - 4 : ℕ) * (n - 2 : ℕ) * σ by ring]
  have e2 : (Pg.card : ℝ) * ((n - 4 : ℕ) * (2 * σ)) ≤ Pg.card * (n ^ 2 * σ) := by
    apply mul_le_mul_of_nonneg_left _ hP0
    have := mul_le_mul_of_nonneg_right hn2 hσ0
    linarith [show ((n - 4 : ℕ) : ℝ) * (2 * σ) = (n - 4 : ℕ) * 2 * σ by ring]
  have e3 : (((Qg ×ˢ Pg).filter fun q => Disjoint (E1088.labels T q.1) (E1088.labels T q.2)).card : ℝ) ≤
      4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) * (Pg.card + Qg.card) := hLD
  nlinarith

private theorem E1088.StepACtx.bad_subset {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) {ρ ρo t : ℝ}
    (hρ0 : 0 < ρ) (hρT : ρ ∉ E1088.dists (E1088.TA S' a b)) (hab : Dist.dist a b ≠ ρ)
    (hV : ∀ v, v ∈ E1088.dists (E1088.TA S' a b) ∪ {ρ} ∪ {ρo, t} → v ∈ E1088.dists (E1088.TA S' a b) ∪ {ρ1, ρ2, t})
    (C : Finset (ℝ^d)) (hC : C = W.filter fun x => Dist.dist x b = ρ) : (by
  classical
  exact ((C.filter fun x => Dist.dist x a ∉ E1088.dists (E1088.TA S' a b) ∪ {ρ1, ρ2, t} ∧
        ∀ s ∈ S', Dist.dist x a ≠ Dist.dist x s) ⊆
      ((C.filter fun x => E1088.Rainbow (Insert.insert x (E1088.TA S' a b))).filter fun x =>
          Dist.dist x a ≠ ρo ∧ Dist.dist x a ≠ t) ∪
        (C.filter fun x => ∃ s ∈ S', Dist.dist x s ∈ E1088.SmA S' a b ρ))) := by
  classical
  intro x hx
  obtain ⟨hxC, hxV, hxs⟩ := Finset.mem_filter.1 hx
  have hxW : x ∈ W := by rw [hC] at hxC; exact (Finset.mem_filter.1 hxC).1
  have hxb : Dist.dist x b = ρ := by rw [hC] at hxC; exact (Finset.mem_filter.1 hxC).2
  by_cases hg : E1088.Rainbow (Insert.insert x (E1088.TA S' a b))
  · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxC, hg⟩, ?_, ?_⟩)
    · intro e; exact hxV (hV _ (Finset.mem_union_right _ (by simp [e])))
    · intro e; exact hxV (hV _ (Finset.mem_union_right _ (by simp [e])))
  · rcases cx.step2 hρ0 hρT hab hxW hxb hg with h1 | h1 | h1
    · exact absurd (hV _ (Finset.mem_union_left _ h1)) hxV
    · obtain ⟨s, hs, he⟩ := h1; exact absurd he (hxs s hs)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxC, h1⟩)

private theorem E1088.StepACtx.Sm_count {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) {ρ : ℝ} (hρ0 : 0 < ρ)
    (C : Finset (ℝ^d)) (hC : C ⊆ W) : (by
  classical
  exact ((((C.filter fun x => ∃ s ∈ S', Dist.dist x s ∈ E1088.SmA S' a b ρ).card : ℕ) : ℝ) ≤ 2 * n ^ 2 * σ)) := by
  classical
  have hσ0 : (0 : ℝ) ≤ σ := le_trans zero_le_one ((E1088.one_le_smin n D h).trans cx.hσ)
  have hs : (C.filter fun x => ∃ s ∈ S', Dist.dist x s ∈ E1088.SmA S' a b ρ) ⊆
      S'.biUnion fun s => W.filter fun x => Dist.dist x s ∈ E1088.SmA S' a b ρ := by
    intro x hx
    obtain ⟨hxC, s, hs, hm⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hC hxC, hm⟩⟩
  have h1 := E1088.removal_bound' cx.conf cx.sub (E1088.SmA S' a b ρ) (cx.SmA_pos hρ0)
  rw [cx.card] at h1
  have h2 : ((E1088.SmA S' a b ρ).card : ℝ) ≤ 2 * (n - 4 : ℕ) + 2 := by exact_mod_cast cx.SmA_card ρ
  have hn : ((n - 4 : ℕ) : ℝ) * (2 * (n - 4 : ℕ) + 2) ≤ 2 * n ^ 2 := by
    have h4 := cx.hn
    have hm : ((n - 4 : ℕ) : ℝ) + 4 = n := by
      have : n - 4 + 4 = n := by omega
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ ((n - 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [← hm]; nlinarith
  have h3 : ((n - 4 : ℕ) : ℝ) * ((E1088.SmA S' a b ρ).card * σ) ≤ 2 * n ^ 2 * σ := by
    calc ((n - 4 : ℕ) : ℝ) * ((E1088.SmA S' a b ρ).card * σ)
        ≤ (n - 4 : ℕ) * ((2 * (n - 4 : ℕ) + 2) * σ) := by gcongr
      _ = ((n - 4 : ℕ) * (2 * (n - 4 : ℕ) + 2)) * σ := by ring
      _ ≤ 2 * n ^ 2 * σ := mul_le_mul_of_nonneg_right hn hσ0
  exact (by exact_mod_cast Finset.card_le_card hs : (_ : ℝ) ≤ _).trans (h1.trans h3)

private theorem E1088.StepACtx.cover {d : ℕ} {n : ℕ} {D : ℕ} {h : ℕ} {j : ℕ} {X : Finset (ℝ^d)} {S : Finset (ℝ^d)} {W : Finset (ℝ^d)} {S' : Finset (ℝ^d)} {σ : ℝ} {a : ℝ^d} {b : ℝ^d} {ρ1 : ℝ} {ρ2 : ℝ} (cx : E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2) (C1 C2 : Finset (ℝ^d))
    (hC1 : C1 = W.filter fun x => Dist.dist x b = ρ1) (hC2 : C2 = W.filter fun x => Dist.dist x b = ρ2)
    (hQ1 : E1088.QA n D * σ ≤ C1.card) (hQ2 : E1088.QA n D * σ ≤ C2.card) : E1088.CoverA S' C1 a b ρ1 ρ2 (((D + 2 : ℕ) : ℝ) ^ E1088.kA n) ∨
      E1088.CoverA S' C2 a b ρ1 ρ2 (((D + 2 : ℕ) : ℝ) ^ E1088.kA n) := by
  classical
  set T := E1088.TA S' a b with hTdef
  set K' : ℝ := ((D + 2 : ℕ) : ℝ) ^ E1088.kA n with hK'
  have hK1 : 1 ≤ K' := one_le_pow₀ (by exact_mod_cast (show 1 ≤ D + 2 by omega))
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans cx.hσ
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast cx.hn
  have hn2 : (16 : ℝ) ≤ n ^ 2 := by nlinarith
  set θ : ℝ := 2 ^ 22 * n ^ 2 * K' ^ 4 * σ with hθ
  set κ : ℝ := 1 / (32 * K') with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ2 : κ ≤ 1 / 2 := by
    rw [hκ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hQ : E1088.QA n D = 2 ^ 27 * n ^ 2 * K' ^ 5 := rfl
  have hρ1T := cx.rho_notin cx.ρ1R cx.a1 (fun s hs => (cx.aS s hs).1)
  have hρ2T := cx.rho_notin cx.ρ2R cx.a2 (fun s hs => (cx.aS s hs).2)
  have hC1W : C1 ⊆ W := by rw [hC1]; exact Finset.filter_subset _ _
  have hC2W : C2 ⊆ W := by rw [hC2]; exact Finset.filter_subset _ _
  set Pg := C1.filter fun x => E1088.Rainbow (Insert.insert x T) with hPgdef
  set Qg := C2.filter fun x => E1088.Rainbow (Insert.insert x T) with hQgdef
  have hSm1 := cx.Sm_count cx.ρ1pos C1 hC1W
  have hSm2 := cx.Sm_count cx.ρ2pos C2 hC2W
  have hK4 : 1 ≤ K' ^ 4 := one_le_pow₀ hK1
  have hK5 : K' ≤ K' ^ 5 := by
    calc K' = K' * 1 := by ring
      _ ≤ K' * K' ^ 4 := by gcongr
      _ = K' ^ 5 := by ring
  have N1 : 16 * K' * (θ + 2 * n ^ 2 * σ) ≤ E1088.QA n D * σ := by
    rw [hQ, hθ]
    have : 32 * K' * n ^ 2 * σ ≤ 2 ^ 26 * n ^ 2 * K' ^ 5 * σ := by
      have : 0 ≤ n ^ 2 * σ := by positivity
      nlinarith
    nlinarith
  have N2 : ∀ (C : Finset (ℝ^d)) (u : ℝ), E1088.QA n D * σ ≤ C.card → u ≤ κ * C.card →
      16 * K' * (u + 2 * n ^ 2 * σ) ≤ C.card := by
    intro C u hC hu
    have hC0 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
    have e1 : 16 * K' * u ≤ C.card / 2 := by
      have := mul_le_mul_of_nonneg_left hu (show 0 ≤ 16 * K' by positivity)
      have e : 16 * K' * (κ * C.card) = C.card / 2 := by rw [hκ]; field_simp; ring
      linarith
    have e2 : 16 * K' * (2 * n ^ 2 * σ) ≤ C.card / 2 := by
      have : 32 * K' * n ^ 2 * σ ≤ 2 ^ 26 * n ^ 2 * K' ^ 5 * σ := by
        have : 0 ≤ n ^ 2 * σ := by positivity
        nlinarith
      rw [hQ] at hC
      nlinarith
    linarith
  have hV1 : ∀ t v, v ∈ E1088.dists T ∪ {ρ1} ∪ {ρ2, t} → v ∈ E1088.dists T ∪ {ρ1, ρ2, t} := by
    intro t v hv; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  have hV2 : ∀ t v, v ∈ E1088.dists T ∪ {ρ2} ∪ {ρ1, t} → v ∈ E1088.dists T ∪ {ρ1, ρ2, t} := by
    intro t v hv; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  have cov1 : ∀ t u, (((Pg.filter fun x => Dist.dist x a ≠ ρ2 ∧ Dist.dist x a ≠ t).card : ℕ) : ℝ) ≤ u →
      16 * K' * (u + 2 * n ^ 2 * σ) ≤ C1.card → E1088.CoverA S' C1 a b ρ1 ρ2 K' := by
    intro t u hu hfin
    refine ⟨t, le_trans ?_ hfin⟩
    have hs := cx.bad_subset cx.ρ1pos hρ1T cx.a1 (hV1 t) C1 hC1
    have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h2 : (((C1.filter fun x => Dist.dist x a ∉ E1088.dists (E1088.TA S' a b) ∪ {ρ1, ρ2, t} ∧
        ∀ s ∈ S', Dist.dist x a ≠ Dist.dist x s).card : ℕ) : ℝ) ≤ u + 2 * n ^ 2 * σ := by
      have : (((C1.filter fun x => Dist.dist x a ∉ E1088.dists (E1088.TA S' a b) ∪ {ρ1, ρ2, t} ∧
          ∀ s ∈ S', Dist.dist x a ≠ Dist.dist x s).card : ℕ) : ℝ) ≤
          (((Pg.filter fun x => Dist.dist x a ≠ ρ2 ∧ Dist.dist x a ≠ t).card : ℕ) : ℝ) +
          (((C1.filter fun x => ∃ s ∈ S', Dist.dist x s ∈ E1088.SmA S' a b ρ1).card : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have cov2 : ∀ t u, (((Qg.filter fun x => Dist.dist x a ≠ ρ1 ∧ Dist.dist x a ≠ t).card : ℕ) : ℝ) ≤ u →
      16 * K' * (u + 2 * n ^ 2 * σ) ≤ C2.card → E1088.CoverA S' C2 a b ρ1 ρ2 K' := by
    intro t u hu hfin
    refine ⟨t, le_trans ?_ hfin⟩
    have hs := cx.bad_subset cx.ρ2pos hρ2T cx.a2 (hV2 t) C2 hC2
    have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h2 : (((C2.filter fun x => Dist.dist x a ∉ E1088.dists (E1088.TA S' a b) ∪ {ρ1, ρ2, t} ∧
        ∀ s ∈ S', Dist.dist x a ≠ Dist.dist x s).card : ℕ) : ℝ) ≤ u + 2 * n ^ 2 * σ := by
      have : (((C2.filter fun x => Dist.dist x a ∉ E1088.dists (E1088.TA S' a b) ∪ {ρ1, ρ2, t} ∧
          ∀ s ∈ S', Dist.dist x a ≠ Dist.dist x s).card : ℕ) : ℝ) ≤
          (((Qg.filter fun x => Dist.dist x a ≠ ρ1 ∧ Dist.dist x a ≠ t).card : ℕ) : ℝ) +
          (((C2.filter fun x => ∃ s ∈ S', Dist.dist x s ∈ E1088.SmA S' a b ρ2).card : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  by_cases hP : (Pg.card : ℝ) < θ
  · left
    refine cov1 0 θ (le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hP.le)
      (N1.trans hQ1)
  by_cases hQs : (Qg.card : ℝ) < θ
  · right
    refine cov2 0 θ (le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hQs.le)
      (N1.trans hQ2)
  push Not at hP hQs
  have hS2 := cx.S2 Pg Qg
    (fun x hx => by
      obtain ⟨hxC, hg⟩ := Finset.mem_filter.1 hx
      rw [hC1] at hxC; exact ⟨(Finset.mem_filter.1 hxC).1, (Finset.mem_filter.1 hxC).2, hg⟩)
    (fun x hx => by
      obtain ⟨hxC, hg⟩ := Finset.mem_filter.1 hx
      rw [hC2] at hxC; exact ⟨(Finset.mem_filter.1 hxC).1, (Finset.mem_filter.1 hxC).2, hg⟩)
  have hμ := E1088.four_pow_mu_le n D h σ cx.hσ
  have hP0 : (0 : ℝ) ≤ Pg.card := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Qg.card := Nat.cast_nonneg _
  have hκ4θ : κ ^ 4 * θ = 4 * n ^ 2 * σ := by rw [hκ, hθ]; field_simp; ring
  have hN : ((((Qg ×ˢ Pg).filter fun q => Dist.dist q.1 a ≠ ρ1 ∧ Dist.dist q.2 a ≠ ρ2 ∧
      Dist.dist q.1 a ≠ Dist.dist q.2 a).card : ℕ) : ℝ) ≤ κ ^ 4 * Qg.card * Pg.card := by
    refine hS2.trans ?_
    have hσn : σ ≤ n ^ 2 * σ := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n ^ 2 by linarith) hσ0
      linarith
    have e1 : 4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) + n ^ 2 * σ ≤ 2 * n ^ 2 * σ := by
      linarith
    have e2 : 4 * n ^ 2 * σ * Pg.card ≤ κ ^ 4 * Qg.card * Pg.card := by
      rw [← hκ4θ]
      have : κ ^ 4 * θ ≤ κ ^ 4 * Qg.card := mul_le_mul_of_nonneg_left hQs (by positivity)
      exact mul_le_mul_of_nonneg_right this hP0
    have e3 : 4 * n ^ 2 * σ * Qg.card ≤ κ ^ 4 * Qg.card * Pg.card := by
      rw [← hκ4θ]
      have : κ ^ 4 * θ ≤ κ ^ 4 * Pg.card := mul_le_mul_of_nonneg_left hP (by positivity)
      have := mul_le_mul_of_nonneg_right this hQ0
      linarith [show κ ^ 4 * (Pg.card : ℝ) * Qg.card = κ ^ 4 * Qg.card * Pg.card by ring]
    have e4 : (4 ^ (n - 2) * (E1088.LRcost (E1088.kG n) (D + 2) * h) + n ^ 2 * σ) * (Pg.card + Qg.card) ≤
        2 * n ^ 2 * σ * (Pg.card + Qg.card) :=
      mul_le_mul_of_nonneg_right e1 (by positivity)
    linarith [show 2 * (n : ℝ) ^ 2 * σ * (Pg.card + Qg.card) =
      (4 * n ^ 2 * σ * Pg.card + 4 * n ^ 2 * σ * Qg.card) / 2 by ring]
  obtain ⟨t, ht | ht⟩ := E1088.two_dist Qg Pg (fun w => Dist.dist w a) (fun x => Dist.dist x a) ρ2 ρ1 κ hκ0 hκ2 hN
  · right
    refine cov2 t (κ * Qg.card) ht (N2 C2 _ hQ2 ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hκ0
  · left
    refine cov1 t (κ * Pg.card) ht (N2 C1 _ hQ1 ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hκ0

private noncomputable def E1088.AsetA {d : ℕ} (S W : Finset (ℝ^d)) (b : ℝ^d) (ρ1 ρ2 : ℝ) : Finset (ℝ^d) := by
  classical
  exact (W.erase b).filter fun a => Dist.dist a b ≠ ρ1 ∧ Dist.dist a b ≠ ρ2 ∧ E1088.Rainbow (Insert.insert a (Insert.insert b S))

private theorem E1088.mem_AsetA {d : ℕ} {S W : Finset (ℝ^d)} {b : ℝ^d} {ρ1 ρ2 : ℝ} {a : ℝ^d} : a ∈ E1088.AsetA S W b ρ1 ρ2 ↔ a ∈ W.erase b ∧ Dist.dist a b ≠ ρ1 ∧ Dist.dist a b ≠ ρ2 ∧
      E1088.Rainbow (Insert.insert a (Insert.insert b S)) := by
  classical
  unfold E1088.AsetA; exact Finset.mem_filter

private theorem E1088.stepA {d : ℕ} {n D h j : ℕ} (hn : 4 ≤ n) (hj1 : n - 4 ≤ j) {X S W : Finset (ℝ^d)} {σ : ℝ}
    (hX : E1088.Ambient n D h X) (hc : E1088.Config X S W j σ) (hσ : E1088.smin n D h ≤ σ) (hk : E1088.kA n ≤ E1088.kstar n)
    {b : ℝ^d} (hb : b ∈ W) {ρ1 ρ2 : ℝ} (hρ : ρ1 ≠ ρ2) (hρ1 : ρ1 ∈ E1088.Big S W b (E1088.QA n D * σ))
    (hρ2 : ρ2 ∈ E1088.Big S W b (E1088.QA n D * σ)) : (((E1088.AsetA S W b ρ1 ρ2).card : ℕ) : ℝ) ≤
      2 * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) + 2 * (n - 4 : ℕ) * σ := by
  classical
  obtain ⟨S', hS'S, hS'c⟩ := Finset.exists_subset_card_eq (show n - 4 ≤ S.card by rw [hc.card]; exact hj1)
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans hσ
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  set e := 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h with hedef
  have he0 : 0 ≤ e := E1088.e_nonneg n D h
  have heσ : e < σ := lt_of_lt_of_le (E1088.e_lt_smin n D h) hσ
  set K' : ℝ := ((D + 2 : ℕ) : ℝ) ^ E1088.kA n with hK'
  have hK1 : 1 ≤ K' := one_le_pow₀ (by exact_mod_cast (show 1 ≤ D + 2 by omega))
  have hQ1 : (1 : ℝ) ≤ E1088.QA n D := by
    unfold E1088.QA
    have : (1 : ℝ) ≤ n ^ 2 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have : (1 : ℝ) ≤ K' ^ 5 := one_le_pow₀ hK1
    rw [← hK']
    have : (1 : ℝ) ≤ 2 ^ 27 := by norm_num
    nlinarith [mul_le_mul this ‹(1 : ℝ) ≤ n ^ 2› zero_le_one (by positivity)]
  have bigfacts : ∀ ρ ∈ E1088.Big S W b (E1088.QA n D * σ), 0 < ρ ∧ ρ ∉ E1088.Rb S b ∧
      E1088.QA n D * σ ≤ ((W.filter fun x => Dist.dist x b = ρ).card : ℝ) := by
    intro ρ hρ
    obtain ⟨himg, hR, hcard⟩ := Finset.mem_filter.1 hρ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 himg
    exact ⟨dist_pos.2 (Finset.ne_of_mem_erase hx), hR, hcard⟩
  obtain ⟨hρ1p, hρ1R, hC1big⟩ := bigfacts ρ1 hρ1
  obtain ⟨hρ2p, hρ2R, hC2big⟩ := bigfacts ρ2 hρ2
  set A := E1088.AsetA S W b ρ1 ρ2 with hAdef
  set A0 := A.filter fun a => ∀ s ∈ S', Dist.dist a s ≠ ρ1 ∧ Dist.dist a s ≠ ρ2 with hA0def
  have hrem : ((A.filter fun a => ¬ ∀ s ∈ S', Dist.dist a s ≠ ρ1 ∧ Dist.dist a s ≠ ρ2).card : ℝ) ≤
      2 * (n - 4 : ℕ) * σ := by
    have hs : (A.filter fun a => ¬ ∀ s ∈ S', Dist.dist a s ≠ ρ1 ∧ Dist.dist a s ≠ ρ2) ⊆
        S'.biUnion fun s => W.filter fun x => Dist.dist x s ∈ ({ρ1, ρ2} : Finset ℝ) := by
      intro x hx
      obtain ⟨hxA, hn'⟩ := Finset.mem_filter.1 hx
      push Not at hn'
      obtain ⟨s, hs, hse⟩ := hn'
      have hxW : x ∈ W := (Finset.mem_erase.1 (E1088.mem_AsetA.1 hxA).1).2
      refine Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hxW, ?_⟩⟩
      by_cases h1 : Dist.dist x s = ρ1
      · simp [h1]
      · simp [hse h1]
    have h1 := E1088.removal_bound' hc hS'S ({ρ1, ρ2} : Finset ℝ) (by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl; exact hρ1p; exact hρ2p)
    rw [hS'c] at h1
    have h2 : (({ρ1, ρ2} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    have h3 : ((n - 4 : ℕ) : ℝ) * ((({ρ1, ρ2} : Finset ℝ).card : ℝ) * σ) ≤ 2 * (n - 4 : ℕ) * σ := by
      have : ((n - 4 : ℕ) : ℝ) * ((({ρ1, ρ2} : Finset ℝ).card : ℝ) * σ) ≤
          (n - 4 : ℕ) * (2 * σ) := by gcongr
      linarith [show ((n - 4 : ℕ) : ℝ) * (2 * σ) = 2 * (n - 4 : ℕ) * σ by ring]
    exact (by exact_mod_cast Finset.card_le_card hs : (_ : ℝ) ≤ _).trans (h1.trans h3)
  have hctx : ∀ a ∈ A0, E1088.StepACtx n D h j X S W S' σ a b ρ1 ρ2 := by
    intro a ha
    obtain ⟨haA, haS⟩ := Finset.mem_filter.1 ha
    obtain ⟨hae, ha1, ha2, harb⟩ := E1088.mem_AsetA.1 haA
    obtain ⟨hab, haW⟩ := Finset.mem_erase.1 hae
    exact ⟨hn, hX, hc, hσ, hS'S, hS'c, hb, haW, hab, hρ, hρ1p, hρ2p, hρ1R, hρ2R, ha1, ha2, harb, haS⟩
  set C1 := W.filter fun x => Dist.dist x b = ρ1 with hC1
  set C2 := W.filter fun x => Dist.dist x b = ρ2 with hC2
  have hcov : ∀ a ∈ A0, E1088.CoverA S' C1 a b ρ1 ρ2 K' ∨ E1088.CoverA S' C2 a b ρ1 ρ2 K' := fun a ha =>
    (hctx a ha).cover C1 C2 hC1 hC2 hC1big hC2big
  have hTcard : ∀ a ∈ A0, (E1088.dists (E1088.TA S' a b)).card ≤ (n - 2).choose 2 := by
    intro a ha
    have := E1088.card_dists_le (E1088.TA S' a b)
    rwa [(hctx a ha).card_T] at this
  have step5 : ∀ (C : Finset (ℝ^d)) (ρ : ℝ), C = W.filter (fun x => Dist.dist x b = ρ) →
      E1088.QA n D * σ ≤ C.card →
      ((A0.filter fun a => E1088.CoverA S' C a b ρ1 ρ2 K').card : ℝ) ≤ e := by
    intro C ρ hC hCbig
    have hCX : C ⊆ X := by rw [hC]; exact (Finset.filter_subset _ _).trans hc.subW
    set Aν := A0.filter fun a => E1088.CoverA S' C a b ρ1 ρ2 K' with hAν
    have hAνX : Aν ⊆ X := fun a ha =>
      hc.subW (Finset.mem_erase.1 (E1088.mem_AsetA.1 (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1).1).2
    choose! tt htt using fun a (ha : a ∈ Aν) => (Finset.mem_filter.1 ha).2
    refine E1088.gl_lr_or_sets n D h X hX.dim hX.half C Aν hCX hAνX ((n - 2).choose 2 + 3)
      (fun a => (E1088.dists (E1088.TA S' a b) ∪ {ρ1, ρ2, tt a}).image (· ^ 2)) ?_ S'
      (by rw [hS'c]; unfold E1088.kA at hk; omega) ?_ ?_
    · intro a ha
      refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
      have e1 := hTcard a (Finset.mem_filter.1 ha).1
      have e2 : ({ρ1, ρ2, tt a} : Finset ℝ).card ≤ 3 := Finset.card_le_three
      omega
    · intro a ha
      rw [hS'c]
      have hexp : (n - 2).choose 2 + 3 + (n - 4) = E1088.kA n := rfl
      rw [hexp, ← hK']
      refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card ?_)) (by positivity))
        (htt a ha)
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨hxC, hv, hps⟩ := hx
      exact ⟨hxC, fun h => hv (Finset.mem_image.2 ⟨_, h, by rw [dist_eq_norm]⟩),
        fun s hs h => hps s hs (by rw [← dist_eq_norm, ← dist_eq_norm, h])⟩
    · have : σ ≤ E1088.QA n D * σ := by nlinarith
      linarith
  have h1 := step5 C1 ρ1 hC1 hC1big
  have h2 := step5 C2 ρ2 hC2 hC2big
  have hA0sub : A0 ⊆ (A0.filter fun a => E1088.CoverA S' C1 a b ρ1 ρ2 K') ∪
      (A0.filter fun a => E1088.CoverA S' C2 a b ρ1 ρ2 K') := by
    intro a ha
    rcases hcov a ha with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, h⟩)
  have hA0 : (A0.card : ℝ) ≤ 2 * e := by
    have := (Finset.card_le_card hA0sub).trans (Finset.card_union_le _ _)
    have : (A0.card : ℝ) ≤ ((A0.filter fun a => E1088.CoverA S' C1 a b ρ1 ρ2 K').card : ℝ) +
        ((A0.filter fun a => E1088.CoverA S' C2 a b ρ1 ρ2 K').card : ℝ) := by exact_mod_cast this
    linarith
  have hsplit := Finset.card_filter_add_card_filter_not (s := A)
    (fun a => ∀ s ∈ S', Dist.dist a s ≠ ρ1 ∧ Dist.dist a s ≠ ρ2)
  have : (A.card : ℝ) = A0.card +
      ((A.filter fun a => ¬ ∀ s ∈ S', Dist.dist a s ≠ ρ1 ∧ Dist.dist a s ≠ ρ2).card : ℝ) := by
    rw [hA0def]; exact_mod_cast hsplit.symm
  rw [this]
  linarith

private theorem E1088.rplus_step {d : ℕ} (n : ℕ) (hn : 4 ≤ n) (D h : ℕ) (X : Finset (ℝ^d)) (hX : E1088.Ambient n D h X)
    (r : ℕ) (hr : n - 4 ≤ r) (Γ τ σ : ℝ) (hclaim : E1088.ClaimAt X (r + 1) Γ (E1088.smin n D h))
    (S W : Finset (ℝ^d)) (hc : E1088.Config X S W r σ) (hΓ : 0 ≤ Γ) (hσ : E1088.smin n D h ≤ σ)
    (hτ : τ = E1088.QA n D * σ) (hk : E1088.kA n ≤ E1088.kstar n) :
    (W.card : ℝ) ≤ (((D + 2) ^ (2 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) *
      (Γ * τ + r ^ 2 * σ + (2 * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) + 2 * (n - 4 : ℕ) * σ) + 1) := by
  have hD := hX.dim
  have hσpos : 0 < σ := lt_of_lt_of_le zero_lt_one ((E1088.one_le_smin n D h).trans hσ)
  have hQ1 : (1 : ℝ) ≤ E1088.QA n D := by
    unfold E1088.QA
    have h1 : (1 : ℝ) ≤ n ^ 2 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h2 : (1 : ℝ) ≤ (((D + 2 : ℕ) : ℝ) ^ E1088.kA n) ^ 5 :=
      one_le_pow₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ D + 2 by omega)))
    have h3 : (1 : ℝ) ≤ 2 ^ 27 * n ^ 2 := by nlinarith
    nlinarith
  have hτσ : σ ≤ τ := by rw [hτ]; nlinarith
  have he0 := E1088.e_nonneg n D h
  have hτ' := hτσ
  classical
  let J := Fin 2 ⊕ (S ⊕ (S ⊕ E1088.dists S))
  have hJ : Fintype.card J = 2 + 2 * r + (E1088.dists S).card := by
    simp only [J, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hc.card]; ring
  let lam : ℝ^d → Fin 2 → ℝ := fun b i =>
    if h : (i : ℕ) < (E1088.Big S W b τ).card then ((E1088.Big S W b τ).equivFin.symm ⟨i, h⟩ : ℝ) else 0
  let f : J → ℝ^d → ℝ := fun k b => match k with
    | Sum.inl i => if (i : ℕ) < (E1088.Big S W b τ).card then lam b i ^ 2 else -1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl s)) => Dist.dist b s ^ 2
    | Sum.inr (Sum.inr (Sum.inr δ)) => (δ : ℝ) ^ 2
  let g : J → ℝ^d → ℝ := fun k y => match k with
    | Sum.inr (Sum.inl s) => ‖y - s‖ ^ 2
    | _ => 0
  let F : ℝ^d → ℝ^d → ℝ := fun b y => ∏ k : J, (‖b - y‖ ^ 2 - f k b - g k y)
  have hlam_mem : ∀ b (i : Fin 2) (h : (i : ℕ) < (E1088.Big S W b τ).card), lam b i ∈ E1088.Big S W b τ := by
    intro b i h; simp only [lam, dif_pos h]; exact Finset.coe_mem _
  have hlam_surj : ∀ b ∈ W, (E1088.Big S W b τ).card ≤ 2 → ∀ l ∈ E1088.Big S W b τ, ∃ i : Fin 2,
      (i : ℕ) < (E1088.Big S W b τ).card ∧ lam b i = l := by
    intro b hb hB l hl
    set j := (E1088.Big S W b τ).equivFin ⟨l, hl⟩
    refine ⟨⟨j, lt_of_lt_of_le j.2 hB⟩, j.2, ?_⟩
    simp only [lam, dif_pos j.2]
    simp [j]
  have hBig_pos : ∀ b l, l ∈ E1088.Big S W b τ → 0 < l := by
    intro b l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
    exact dist_pos.2 (Finset.ne_of_mem_erase hx)
  have hWS : ∀ x ∈ W, x ∉ S := fun x hx hxS => Finset.disjoint_left.1 hc.disj hx hxS
  have hWX : ∀ x ∈ W, x ∈ X := fun x hx => hc.subW hx
  set Δ := ⌊Γ * τ + r ^ 2 * σ + (2 * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) + 2 * (n - 4 : ℕ) * σ)⌋₊ with hΔ
  have hrank : E1088.rankOn F W W ≤ (D + 2) ^ (2 + 2 * r + (E1088.dists S).card) := by
    unfold E1088.rankOn
    have h1 := E1088.rank_finset_prod_le (Finset.univ : Finset J) (fun k => Matrix.of fun (i : W) (j : W) =>
      ‖(i : ℝ^d) - j‖ ^ 2 - f k i - g k j)
    refine h1.trans ?_
    calc ∏ k ∈ (Finset.univ : Finset J), (Matrix.of fun (i : W) (j : W) =>
          ‖(i : ℝ^d) - j‖ ^ 2 - f k i - g k j).rank
        ≤ ∏ _k ∈ (Finset.univ : Finset J), (D + 2) := Finset.prod_le_prod' fun k _ =>
          E1088.rank_sqdist_le_affine X D hD (fun i : W => (i : ℝ^d)) (fun j : W => (j : ℝ^d))
            (fun i => hWX _ i.2) (fun j => hWX _ j.2) _ _
      _ = (D + 2) ^ (2 + 2 * r + (E1088.dists S).card) := by
          rw [Finset.prod_const, Finset.card_univ, hJ]
  have hdiag : ∀ b ∈ W, F b b ≠ 0 := by
    intro b hb
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub]
    rcases k with i | s | s | δ
    · simp only [f, g]
      split_ifs with h
      · have := hBig_pos b _ (hlam_mem b i h)
        intro h0; nlinarith
      · norm_num
    · simp only [f, g, neg_zero, zero_sub, neg_ne_zero]
      have : b ≠ (s : ℝ^d) := fun e => hWS b hb (e ▸ s.2)
      have := norm_pos_iff.2 (sub_ne_zero.2 this)
      positivity
    · simp only [f, g, sub_zero, neg_ne_zero]
      have : b ≠ (s : ℝ^d) := fun e => hWS b hb (e ▸ s.2)
      have := dist_pos.2 this; positivity
    · simp only [f, g, sub_zero, neg_ne_zero]
      have := E1088.pos_of_mem_dists δ.2; positivity
  have hsurv : ∀ b ∈ W, (Finset.card (W.filter fun x => x ≠ b ∧ F b x ≠ 0)) ≤ Δ := by
    intro b hb
    by_cases hB2 : (E1088.Big S W b τ).card ≤ 2
    · set Sv := W.filter fun x => x ≠ b ∧ F b x ≠ 0
      set Cls := (S ×ˢ S).biUnion fun q => W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2
      set W' := (W.erase b).filter fun x =>
        E1088.Rainbow (Insert.insert x (Insert.insert b S)) ∧ Dist.dist x b ∉ E1088.Big S W b τ
      have hsub : Sv ⊆ Cls ∪ W' := by
        intro x hx
        obtain ⟨hxW, hxb, hF⟩ := Finset.mem_filter.1 hx
        have hfac : ∀ k : J, ‖b - x‖ ^ 2 - f k b - g k x ≠ 0 := fun k =>
          Finset.prod_ne_zero_iff.1 hF k (Finset.mem_univ _)
        have hbx : ‖b - x‖ = Dist.dist x b := by rw [← dist_eq_norm, dist_comm]
        by_cases hcl : x ∈ Cls
        · exact Finset.mem_union_left _ hcl
        refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hxb, hxW⟩, ?_, ?_⟩)
        · refine E1088.rainbow_insert_insert S b x (hc.ext b hb) (hc.ext x hxW) ?_ ?_ ?_ ?_
          · intro s hs s' hs' h
            exact hcl (Finset.mem_biUnion.2 ⟨(s, s'), Finset.mem_product.2 ⟨hs, hs'⟩, Finset.mem_filter.2 ⟨hxW, h⟩⟩)
          · intro s hs h
            have := hfac (Sum.inr (Sum.inr (Sum.inl ⟨s, hs⟩)))
            simp only [f, g, sub_zero] at this
            rw [hbx] at this
            exact E1088.ne_of_sq_sub_ne this h
          · intro s hs h
            have := hfac (Sum.inr (Sum.inl ⟨s, hs⟩))
            simp only [f, g, sub_zero] at this
            rw [hbx, ← dist_eq_norm] at this
            exact E1088.ne_of_sq_sub_ne this h
          · intro s hs s' hs' hne h
            have := hfac (Sum.inr (Sum.inr (Sum.inr ⟨Dist.dist s s', E1088.mem_dists hs hs' hne⟩)))
            simp only [f, g, sub_zero] at this
            rw [hbx] at this
            exact E1088.ne_of_sq_sub_ne this h
        · intro hl
          obtain ⟨i, hi, hli⟩ := hlam_surj b hb hB2 _ hl
          have := hfac (Sum.inl i)
          simp only [f, g, sub_zero, if_pos hi] at this
          rw [hbx, hli] at this
          exact this (by ring)
      have hCls : ((Finset.card Cls) : ℝ) ≤ r ^ 2 * σ := by
        have h1 : (Finset.card Cls) ≤ ∑ q ∈ S ×ˢ S, (Finset.card (W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2)) :=
          Finset.card_biUnion_le
        have h2 : ∀ q ∈ S ×ˢ S, ((W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2).card : ℝ) ≤ σ := by
          intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
          have hpos : 0 < Dist.dist b q.2 := dist_pos.2 fun e => hWS b hb (e ▸ hq2)
          exact (hc.cap q.1 hq1 _ hpos).le
        calc ((Finset.card Cls) : ℝ) ≤ ∑ q ∈ S ×ˢ S, ((W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2).card : ℝ) := by
              exact_mod_cast h1
          _ ≤ ∑ _q ∈ S ×ˢ S, σ := Finset.sum_le_sum h2
          _ = r ^ 2 * σ := by rw [Finset.sum_const, Finset.card_product, hc.card, nsmul_eq_mul]; push_cast; ring
      have hconf' : E1088.Config X (Insert.insert b S) W' (r + 1) τ := by
        refine ⟨Finset.insert_subset (hWX b hb) hc.subX, hc.ext b hb, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (hWS b hb), hc.card]
        · exact (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans hc.subW)
        · rw [Finset.disjoint_left]
          intro x hx hxi
          obtain ⟨hxe, -⟩ := Finset.mem_filter.1 hx
          rcases Finset.mem_insert.1 hxi with rfl | hxS
          · exact (Finset.mem_erase.1 hxe).1 rfl
          · exact hWS x (Finset.mem_erase.1 hxe).2 hxS
        · intro x hx; exact (Finset.mem_filter.1 hx).2.1
        · intro s hs t ht
          have hsubW : W' ⊆ W := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
          rcases Finset.mem_insert.1 hs with rfl | hsS
          ·
            by_cases hne : (W'.filter fun x => Dist.dist x s = t).Nonempty
            · obtain ⟨x0, hx0⟩ := hne
              obtain ⟨hx0W', hx0t⟩ := Finset.mem_filter.1 hx0
              obtain ⟨hx0e, hrb, hnb⟩ := Finset.mem_filter.1 hx0W'
              have hx0W := (Finset.mem_erase.1 hx0e).2
              have hx0b := (Finset.mem_erase.1 hx0e).1
              have himg : t ∈ (W.erase s).image fun x => Dist.dist x s :=
                Finset.mem_image.2 ⟨x0, hx0e, hx0t⟩
              have hnotR : t ∉ E1088.Rb S s := by
                intro hR
                rcases Finset.mem_union.1 hR with hR | hR
                · obtain ⟨q, hq, hqt⟩ := Finset.mem_image.1 hR
                  obtain ⟨hq1, hq2, hq12⟩ := Finset.mem_offDiag.1 hq
                  have := hrb x0 (Finset.mem_insert_self _ _) s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    q.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq1)) q.2
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq2)) hx0b hq12 (by rw [hx0t, hqt])
                  rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
                  · exact hWS x0 hx0W (h1 ▸ hq1)
                  · exact hWS x0 hx0W (h1 ▸ hq2)
                · obtain ⟨q, hq, hqt⟩ := Finset.mem_image.1 hR
                  have hsq : s ≠ q := fun e => hWS s hb (e ▸ hq)
                  have := hrb x0 (Finset.mem_insert_self _ _) s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) q
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)) hx0b hsq (by rw [hx0t, hqt])
                  rcases this with ⟨h1, -⟩ | ⟨h1, h2⟩
                  · exact hx0b h1
                  · exact hWS x0 hx0W (h1 ▸ hq)
              have hlt : ((W.filter fun x => Dist.dist x s = t).card : ℝ) < τ := by
                by_contra hge
                push Not at hge
                exact hnb (by rw [hx0t]; exact Finset.mem_filter.2 ⟨himg, hnotR, hge⟩)
              calc ((W'.filter fun x => Dist.dist x s = t).card : ℝ)
                  ≤ ((W.filter fun x => Dist.dist x s = t).card : ℝ) := by
                    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubW)
                _ < τ := hlt
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              rw [hne, Finset.card_empty, Nat.cast_zero]; linarith
          · calc ((W'.filter fun x => Dist.dist x s = t).card : ℝ)
                ≤ ((W.filter fun x => Dist.dist x s = t).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubW)
              _ < σ := hc.cap s hsS t ht
              _ ≤ τ := hτσ
      have hW' : ((Finset.card W') : ℝ) ≤ Γ * τ := hclaim _ _ τ hconf' (hσ.trans hτσ)
      have : ((Finset.card Sv) : ℝ) ≤ Γ * τ + r ^ 2 * σ := by
        have h1 : (Finset.card Sv) ≤ (Finset.card Cls) + (Finset.card W') := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have : ((Finset.card Sv) : ℝ) ≤ (Finset.card Cls) + (Finset.card W') := by exact_mod_cast h1
        linarith
      have hA0 : (0 : ℝ) ≤ 2 * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) + 2 * (n - 4 : ℕ) * σ := by
        have : (0 : ℝ) ≤ (n - 4 : ℕ) := Nat.cast_nonneg _
        nlinarith
      exact Nat.le_floor (by linarith)
    · push Not at hB2
      set Sv := W.filter fun x => x ≠ b ∧ F b x ≠ 0
      set Cls := (S ×ˢ S).biUnion fun q => W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2
      have h0 : 0 < (E1088.Big S W b τ).card := by omega
      have h1 : 1 < (E1088.Big S W b τ).card := by omega
      have h0' : ((0 : Fin 2) : ℕ) < (E1088.Big S W b τ).card := by simpa using h0
      have h1' : ((1 : Fin 2) : ℕ) < (E1088.Big S W b τ).card := by simpa using h1
      have hρ1 := hlam_mem b 0 h0'
      have hρ2 := hlam_mem b 1 h1'
      have hρne : lam b 0 ≠ lam b 1 := by
        intro he
        simp only [lam, dif_pos h0', dif_pos h1'] at he
        have := (E1088.Big S W b τ).equivFin.symm.injective (Subtype.ext he)
        simp [Fin.ext_iff] at this
      have hsub : Sv ⊆ Cls ∪ E1088.AsetA S W b (lam b 0) (lam b 1) := by
        intro x hx
        obtain ⟨hxW, hxb, hF⟩ := Finset.mem_filter.1 hx
        have hfac : ∀ k : J, ‖b - x‖ ^ 2 - f k b - g k x ≠ 0 := fun k =>
          Finset.prod_ne_zero_iff.1 hF k (Finset.mem_univ _)
        have hbx : ‖b - x‖ = Dist.dist x b := by rw [← dist_eq_norm, dist_comm]
        by_cases hcl : x ∈ Cls
        · exact Finset.mem_union_left _ hcl
        refine Finset.mem_union_right _ (E1088.mem_AsetA.2 ⟨Finset.mem_erase.2 ⟨hxb, hxW⟩, ?_, ?_, ?_⟩)
        · have := hfac (Sum.inl 0)
          simp only [f, g, sub_zero] at this
          rw [if_pos h0', hbx] at this
          exact fun h => this (by rw [h]; ring)
        · have := hfac (Sum.inl 1)
          simp only [f, g, sub_zero] at this
          rw [if_pos h1', hbx] at this
          exact fun h => this (by rw [h]; ring)
        · refine E1088.rainbow_insert_insert S b x (hc.ext b hb) (hc.ext x hxW) ?_ ?_ ?_ ?_
          · intro s hs s' hs' h
            exact hcl (Finset.mem_biUnion.2 ⟨(s, s'), Finset.mem_product.2 ⟨hs, hs'⟩, Finset.mem_filter.2 ⟨hxW, h⟩⟩)
          · intro s hs h
            have := hfac (Sum.inr (Sum.inr (Sum.inl ⟨s, hs⟩)))
            simp only [f, g, sub_zero] at this
            rw [hbx] at this
            exact E1088.ne_of_sq_sub_ne this h
          · intro s hs h
            have := hfac (Sum.inr (Sum.inl ⟨s, hs⟩))
            simp only [f, g, sub_zero] at this
            rw [hbx, ← dist_eq_norm] at this
            exact E1088.ne_of_sq_sub_ne this h
          · intro s hs s' hs' hne h
            have := hfac (Sum.inr (Sum.inr (Sum.inr ⟨Dist.dist s s', E1088.mem_dists hs hs' hne⟩)))
            simp only [f, g, sub_zero] at this
            rw [hbx] at this
            exact E1088.ne_of_sq_sub_ne this h
      have hA := E1088.stepA hn hr hX hc hσ hk hb hρne (by rw [← hτ]; exact hρ1) (by rw [← hτ]; exact hρ2)
      have hCls : ((Finset.card Cls) : ℝ) ≤ r ^ 2 * σ := by
        have h1 : (Finset.card Cls) ≤ ∑ q ∈ S ×ˢ S, (Finset.card (W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2)) :=
          Finset.card_biUnion_le
        have h2 : ∀ q ∈ S ×ˢ S, ((W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2).card : ℝ) ≤ σ := by
          intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
          have hpos : 0 < Dist.dist b q.2 := dist_pos.2 fun e => hWS b hb (e ▸ hq2)
          exact (hc.cap q.1 hq1 _ hpos).le
        calc ((Finset.card Cls) : ℝ) ≤ ∑ q ∈ S ×ˢ S, ((W.filter fun x => Dist.dist x q.1 = Dist.dist b q.2).card : ℝ) := by
              exact_mod_cast h1
          _ ≤ ∑ _q ∈ S ×ˢ S, σ := Finset.sum_le_sum h2
          _ = r ^ 2 * σ := by rw [Finset.sum_const, Finset.card_product, hc.card, nsmul_eq_mul]; push_cast; ring
      have hSv : ((Finset.card Sv) : ℝ) ≤ (Finset.card Cls) + (((E1088.AsetA S W b (lam b 0) (lam b 1)).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hΓτ : 0 ≤ Γ * τ := mul_nonneg hΓ (by linarith)
      exact Nat.le_floor (by linarith)
  have hkill := E1088.kill_bound W F _ Δ hrank hdiag hsurv
  have hτpos : 0 < τ := lt_of_lt_of_le hσpos hτσ
  have hΔle : (Δ : ℝ) ≤ Γ * τ + r ^ 2 * σ +
      (2 * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) + 2 * (n - 4 : ℕ) * σ) := by
    refine Nat.floor_le ?_
    have : 0 ≤ Γ * τ := mul_nonneg hΓ hτpos.le
    have : (0 : ℝ) ≤ r ^ 2 * σ := by positivity
    have : (0 : ℝ) ≤ (n - 4 : ℕ) := Nat.cast_nonneg _
    nlinarith
  have : (W.card : ℝ) ≤ (((D + 2) ^ (2 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) * ((Δ : ℝ) + 1) := by
    exact_mod_cast hkill
  calc (W.card : ℝ) ≤ (((D + 2) ^ (2 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) * ((Δ : ℝ) + 1) := this
    _ ≤ _ := by gcongr

private theorem E1088.kA_le_kstar (n : ℕ) (hn : 4 ≤ n) : E1088.kA n ≤ E1088.kstar n := by
  unfold E1088.kA E1088.kstar
  have h1 := E1088.choose_two_le_sq' (n - 2)
  have h3 : (n - 2) * (n - 2) ≤ n * n := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h4 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
  rw [sq]
  generalize (n - 2).choose 2 = C1 at *
  generalize (n - 2) * (n - 2) = P at *
  generalize n * n = Z at *
  generalize 6 ^ n = Y at *
  omega

private theorem E1088.two_pow_le_E (E : ℝ) (hE : 2 ≤ E) (k : ℕ) : (2 : ℝ) ^ k ≤ E ^ k :=
  pow_le_pow_left₀ (by norm_num) hE k

private theorem E1088.nat_le_E_pow (E : ℝ) (hE : 2 ≤ E) (k : ℕ) : (k : ℝ) ≤ E ^ k := by
  have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  exact h1.le.trans (E1088.two_pow_le_E E hE k)

private noncomputable def E1088.cAdd (n : ℕ) : ℕ := 27 + 2 * n + 5 * E1088.kA n + 2 * n + 3 + 2 * (2 + 2 * n + n ^ 2)

private theorem E1088.claim_step_Rplus {d : ℕ} (n : ℕ) (hn : 4 ≤ n) (D h : ℕ) (X : Finset (ℝ^d))
    (hX : E1088.Ambient n D h X) (r : ℕ) (hr : n - 4 ≤ r) (hrn : r ≤ n) (c : ℕ)
    (hcl : E1088.ClaimAt X (r + 1) (((D + 2 : ℕ) : ℝ) ^ c) (E1088.smin n D h)) :
    E1088.ClaimAt X r (((D + 2 : ℕ) : ℝ) ^ (c + E1088.cAdd n)) (E1088.smin n D h) := by
  intro S W σ hc hσ
  set E : ℝ := ((D + 2 : ℕ) : ℝ) with hE
  have hE2 : 2 ≤ E := by rw [hE]; exact_mod_cast (show 2 ≤ D + 2 by omega)
  have hE1 : 1 ≤ E := by linarith
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans hσ
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hΓ0 : (0 : ℝ) ≤ E ^ c := by positivity
  have hW := E1088.rplus_step n hn D h X hX r hr (E ^ c) (E1088.QA n D * σ) σ hcl S W hc hΓ0 hσ rfl
    (E1088.kA_le_kstar n hn)
  have he : 2 * E1088.LRcost (E1088.kstar n) (D + 2) * h ≤ σ := (E1088.e_lt_smin n D h).le.trans hσ
  set q := 27 + 2 * n + 5 * E1088.kA n with hq
  have hQ : E1088.QA n D ≤ E ^ q := by
    unfold E1088.QA
    rw [← hE]
    have h1 : (2 : ℝ) ^ 27 ≤ E ^ 27 := E1088.two_pow_le_E E hE2 27
    have h2 : (n : ℝ) ^ 2 ≤ E ^ (2 * n) := by
      rw [pow_mul']
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (E1088.nat_le_E_pow E hE2 n) 2
    have h3 : (E ^ E1088.kA n) ^ 5 = E ^ (5 * E1088.kA n) := by rw [← pow_mul, mul_comm]
    rw [h3, hq, pow_add, pow_add]
    have : (0 : ℝ) ≤ n ^ 2 := by positivity
    have := mul_le_mul h1 h2 this (by positivity)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set N := c + q + 2 * n with hN
  have hEN : ∀ k, k ≤ N → E ^ k ≤ E ^ N := fun k hk => pow_le_pow_right₀ hE1 hk
  have b1 : E ^ c * (E1088.QA n D * σ) ≤ E ^ N * σ := by
    have : E ^ c * E1088.QA n D ≤ E ^ (c + q) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_left hQ hΓ0
    have h' : E ^ (c + q) ≤ E ^ N := hEN _ (by omega)
    have := mul_le_mul_of_nonneg_right (this.trans h') hσ0
    linarith [show E ^ c * (E1088.QA n D * σ) = E ^ c * E1088.QA n D * σ by ring]
  have b2 : (r : ℝ) ^ 2 * σ ≤ E ^ N * σ := by
    have : (r : ℝ) ^ 2 ≤ E ^ N := by
      have e1 : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have : (r : ℝ) ≤ n := by exact_mod_cast hrn
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      have e2 : (n : ℝ) ^ 2 ≤ E ^ (2 * n) := by
        rw [pow_mul']
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (E1088.nat_le_E_pow E hE2 n) 2
      exact e1.trans (e2.trans (hEN _ (by omega)))
    exact mul_le_mul_of_nonneg_right this hσ0
  have b3 : 2 * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) + 2 * (n - 4 : ℕ) * σ ≤ E ^ N * σ := by
    have e1 : (4 : ℝ) + 2 * (n - 4 : ℕ) ≤ E ^ N := by
      have : ((4 + 2 * (n - 4) : ℕ) : ℝ) ≤ E ^ (4 + 2 * (n - 4)) := E1088.nat_le_E_pow E hE2 _
      push_cast at this
      exact this.trans (hEN _ (by omega))
    have := mul_le_mul_of_nonneg_right e1 hσ0
    linarith [he]
  have b4 : (1 : ℝ) ≤ E ^ N * σ := by
    have : (1 : ℝ) ≤ E ^ N := one_le_pow₀ hE1
    nlinarith
  have hbr : E ^ c * (E1088.QA n D * σ) + r ^ 2 * σ +
      (2 * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) + 2 * (n - 4 : ℕ) * σ) + 1 ≤ E ^ (N + 3) * σ := by
    have : (4 : ℝ) * (E ^ N * σ) ≤ E ^ (N + 3) * σ := by
      have e : E ^ (N + 3) * σ = E ^ 3 * (E ^ N * σ) := by rw [pow_add]; ring
      rw [e]
      have h8 : (4 : ℝ) ≤ E ^ 3 := by
        have := E1088.two_pow_le_E E hE2 3; norm_num at this; linarith
      have h0 : 0 ≤ E ^ N * σ := by positivity
      exact mul_le_mul_of_nonneg_right h8 h0
    linarith
  have hM : ((((D + 2) ^ (2 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) : ℝ) ≤ E ^ (2 * (2 + 2 * n + n ^ 2)) := by
    have hds : (E1088.dists S).card ≤ n ^ 2 := by
      have := E1088.card_dists_le S
      rw [hc.card] at this
      have h2 := E1088.choose_two_le_sq' r
      have h3 : r * r ≤ n * n := Nat.mul_le_mul hrn hrn
      rw [sq]; omega
    have hcast : ((((D + 2) ^ (2 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) : ℝ) =
        E ^ ((2 + 2 * r + (E1088.dists S).card) * 2) := by rw [hE]; push_cast; ring
    rw [hcast]
    exact pow_le_pow_right₀ hE1 (by
      have : 2 + 2 * r + (E1088.dists S).card ≤ 2 + 2 * n + n ^ 2 := by omega
      calc (2 + 2 * r + (E1088.dists S).card) * 2 ≤ (2 + 2 * n + n ^ 2) * 2 := by omega
        _ = 2 * (2 + 2 * n + n ^ 2) := by ring)
  have hM0 : (0 : ℝ) ≤ ((((D + 2) ^ (2 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) : ℝ) := by positivity
  calc (W.card : ℝ) ≤ ((((D + 2) ^ (2 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) : ℝ) *
        (E ^ c * (E1088.QA n D * σ) + r ^ 2 * σ +
          (2 * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) + 2 * (n - 4 : ℕ) * σ) + 1) := hW
    _ ≤ E ^ (2 * (2 + 2 * n + n ^ 2)) * (E ^ (N + 3) * σ) := by
        have hQA0 : 0 ≤ E1088.QA n D := by unfold E1088.QA; positivity
        have he0 := E1088.e_nonneg n D h
        have hbr0 : 0 ≤ E ^ c * (E1088.QA n D * σ) + r ^ 2 * σ +
            (2 * (2 * E1088.LRcost (E1088.kstar n) (D + 2) * h) + 2 * (n - 4 : ℕ) * σ) + 1 := by
          have t1 : 0 ≤ E ^ c * (E1088.QA n D * σ) := mul_nonneg hΓ0 (mul_nonneg hQA0 hσ0)
          have t2 : (0 : ℝ) ≤ r ^ 2 * σ := mul_nonneg (sq_nonneg _) hσ0
          have t3 : (0 : ℝ) ≤ 2 * (n - 4 : ℕ) * σ := mul_nonneg (by positivity) hσ0
          linarith
        exact mul_le_mul hM hbr hbr0 (pow_nonneg (by linarith) _)
    _ = E ^ (c + E1088.cAdd n) * σ := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        simp only [E1088.cAdd, hN, hq]; ring

private theorem E1088.theorem_Rplus_low_proved (n : ℕ) (hn : 4 ≤ n) :
    ∃ c : ℕ, ∀ (d D h : ℕ) (X : Finset (ℝ^d)), E1088.Ambient n D h X → 1 ≤ D →
      ∀ j, n - 4 ≤ j → j ≤ n - 3 → E1088.ClaimAt X j (((D + 2 : ℕ) : ℝ) ^ c) (E1088.smin n D h) := by
  refine ⟨4 * n ^ 2 + 2 * E1088.cAdd n, fun d D h X hX hD j hj1 hj2 => ?_⟩
  have ha1 : (1 : ℝ) ≤ ((D + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ D + 2 by omega)
  have ha2 : (2 : ℝ) ≤ ((D + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ D + 2 by omega)
  have hs0 : 0 ≤ E1088.smin n D h := le_trans zero_le_one (E1088.one_le_smin n D h)
  have htop : E1088.ClaimAt X (n - 2) (((D + 2 : ℕ) : ℝ) ^ (4 * n ^ 2)) (E1088.smin n D h) := by
    refine (E1088.claim_top n hn d D h X hX).mono_Γ hs0 ?_
    have h1 : ((4 * (n - 2) ^ 2 : ℕ) : ℝ) < 2 ^ (4 * (n - 2) ^ 2) := by
      exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (4 * (n - 2) ^ 2) ≤ ((D + 2 : ℕ) : ℝ) ^ (4 * (n - 2) ^ 2) :=
      pow_le_pow_left₀ (by norm_num) ha2 _
    have h3 : ((D + 2 : ℕ) : ℝ) ^ (4 * (n - 2) ^ 2) ≤ ((D + 2 : ℕ) : ℝ) ^ (4 * n ^ 2) :=
      pow_le_pow_right₀ ha1 (by
        have : (n - 2) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
        omega)
    push_cast at h1
    linarith
  have h3 : E1088.ClaimAt X (n - 3) (((D + 2 : ℕ) : ℝ) ^ (4 * n ^ 2 + E1088.cAdd n)) (E1088.smin n D h) :=
    E1088.claim_step_Rplus n hn D h X hX (n - 3) (by omega) (by omega) _
      (by rw [show n - 3 + 1 = n - 2 by omega]; exact htop)
  have h4 : E1088.ClaimAt X (n - 4) (((D + 2 : ℕ) : ℝ) ^ (4 * n ^ 2 + E1088.cAdd n + E1088.cAdd n)) (E1088.smin n D h) :=
    E1088.claim_step_Rplus n hn D h X hX (n - 4) le_rfl (by omega) _
      (by rw [show n - 4 + 1 = n - 3 by omega]; exact h3)
  rcases (show j = n - 3 ∨ j = n - 4 by omega) with rfl | rfl
  · exact h3.mono_Γ hs0 (pow_le_pow_right₀ ha1 (by omega))
  · exact h4.mono_Γ hs0 (pow_le_pow_right₀ ha1 (by omega))

private theorem E1088.theorem_Rplus_proved (n : ℕ) (hn : 4 ≤ n) :
    ∃ c : ℕ, ∀ (d D h : ℕ) (X : Finset (ℝ^d)), E1088.Ambient n D h X → 1 ≤ D →
      ∀ j, n - 4 ≤ j → j ≤ n - 2 → E1088.ClaimAt X j (((D + 2 : ℕ) : ℝ) ^ c) (E1088.smin n D h) := by
  obtain ⟨c₀, hlow⟩ := E1088.theorem_Rplus_low_proved n hn
  refine ⟨c₀ + 4 * n ^ 2, fun d D h X hX hD j hj1 hj2 => ?_⟩
  have ha1 : (1 : ℝ) ≤ ((D + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ D + 2 by omega)
  have ha2 : (2 : ℝ) ≤ ((D + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ D + 2 by omega)
  have hs0 : 0 ≤ E1088.smin n D h := le_trans zero_le_one (E1088.one_le_smin n D h)
  rcases Nat.lt_or_ge j (n - 2) with hlt | hge
  · exact (hlow d D h X hX hD j hj1 (by omega)).mono_Γ hs0
      (pow_le_pow_right₀ ha1 (by omega))
  · have hj : j = n - 2 := by omega
    subst hj
    refine (E1088.claim_top n hn d D h X hX).mono_Γ hs0 ?_
    have h1 : ((4 * (n - 2) ^ 2 : ℕ) : ℝ) < 2 ^ (4 * (n - 2) ^ 2) := by
      exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (4 * (n - 2) ^ 2) ≤ ((D + 2 : ℕ) : ℝ) ^ (4 * (n - 2) ^ 2) :=
      pow_le_pow_left₀ (by norm_num) ha2 _
    have h3 : ((D + 2 : ℕ) : ℝ) ^ (4 * (n - 2) ^ 2) ≤ ((D + 2 : ℕ) : ℝ) ^ (c₀ + 4 * n ^ 2) :=
      pow_le_pow_right₀ ha1 (by
        have : (n - 2) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
        omega)
    push_cast at h1
    linarith

private theorem E1088.rainbow_pair {d : ℕ} (x o : ℝ^d) : E1088.Rainbow (Insert.insert x ({o} : Finset (ℝ^d))) := by
  intro a ha a' ha' c hc c' hc' hne hne' _
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha' hc hc'
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> simp_all

private theorem E1088.labels_singleton {d : ℕ} (o x : ℝ^d) : E1088.labels {o} x = {Dist.dist x o} := by
  simp [E1088.labels]

private theorem E1088.big_sphere {d : ℕ} (D h : ℕ) (X : Finset (ℝ^d)) (hfree : E1088.RainbowFree 3 X) (hD : E1088.affDim X ≤ D)
    (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h) (o : ℝ^d) (ho : o ∈ X) :
    ∃ r : ℝ, (((X.erase o).filter fun x => Dist.dist x o ≠ r).card : ℝ) ≤
      4 * (E1088.LRcost (E1088.kG 3) (D + 2) * h) := by
  classical
  set μ0 := E1088.LRcost (E1088.kG 3) (D + 2) * h with hμ0
  have hμ : 0 ≤ μ0 := mul_nonneg (E1088.one_le_LRcost' _ _) (Nat.cast_nonneg _)
  set Y := X.erase o with hY
  rcases Y.eq_empty_or_nonempty with hYe | hYne
  · exact ⟨0, by rw [hYe]; simp; positivity⟩
  have hYg : ∀ x ∈ Y, x ∉ ({o} : Finset (ℝ^d)) ∧ E1088.Rainbow (Insert.insert x ({o} : Finset (ℝ^d))) :=
    fun x hx => ⟨by simpa using (Finset.mem_erase.1 hx).1, E1088.rainbow_pair x o⟩
  have hG := E1088.G1_count 3 D h X {o} Y hfree hD hh (by simpa using ho) (by simp) (by simp)
    (Finset.erase_subset _ _) hYg
  simp only [E1088.labels_singleton, Finset.disjoint_singleton] at hG
  let m : ℝ^d → ℕ := fun x => (Y.filter fun w => Dist.dist w o = Dist.dist x o).card
  obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image Y m hYne
  refine ⟨Dist.dist x0 o, ?_⟩
  set LD := (Y ×ˢ Y).filter fun q => Dist.dist q.1 o ≠ Dist.dist q.2 o with hLD
  set SL := (Y ×ˢ Y).filter fun q => Dist.dist q.1 o = Dist.dist q.2 o with hSL
  have hsplit : LD.card + SL.card = Y.card * Y.card := by
    rw [hLD, hSL, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_product]
  have hSLc : SL.card ≤ Y.card * m x0 := by
    have hsub : SL ⊆ Y.biUnion fun x => ({x} : Finset (ℝ^d)) ×ˢ
        (Y.filter fun w => Dist.dist w o = Dist.dist x o) := by
      intro q hq
      obtain ⟨hqY, hqe⟩ := Finset.mem_filter.1 hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hqY
      exact Finset.mem_biUnion.2 ⟨q.1, h1, Finset.mem_product.2 ⟨Finset.mem_singleton_self _, Finset.mem_filter.2 ⟨h2, hqe.symm⟩⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ x ∈ Y, (({x} : Finset (ℝ^d)) ×ˢ (Y.filter fun w => Dist.dist w o = Dist.dist x o)).card
        = ∑ x ∈ Y, m x := Finset.sum_congr rfl fun x _ => by rw [Finset.card_product, Finset.card_singleton, one_mul]
      _ ≤ ∑ _x ∈ Y, m x0 := Finset.sum_le_sum hmax
      _ = Y.card * m x0 := by rw [Finset.sum_const, smul_eq_mul]
  have hfilt : ((Y.filter fun x => Dist.dist x o ≠ Dist.dist x0 o).card) + m x0 = Y.card := by
    have := Finset.card_filter_add_card_filter_not (s := Y) (fun x => Dist.dist x o ≠ Dist.dist x0 o)
    simp only [Classical.not_not] at this
    omega
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast Finset.card_pos.2 hYne
  have h1 : (Y.card : ℝ) * Y.card ≤ 4 * μ0 * Y.card + Y.card * m x0 := by
    have e1 : ((LD.card + SL.card : ℕ) : ℝ) = Y.card * Y.card := by exact_mod_cast hsplit
    have e2 : (SL.card : ℝ) ≤ Y.card * m x0 := by exact_mod_cast hSLc
    push_cast at e1
    norm_num at hG
    linarith
  have h2 : (Y.card : ℝ) ≤ 4 * μ0 + m x0 := by
    have : (Y.card : ℝ) * Y.card ≤ (4 * μ0 + m x0) * Y.card := by linarith
    exact le_of_mul_le_mul_right this hYpos
  have h3 : ((Y.filter fun x => Dist.dist x o ≠ Dist.dist x0 o).card : ℝ) + m x0 = Y.card := by
    exact_mod_cast hfilt
  linarith

private theorem E1088.card_le_n3 {d : ℕ} (D h : ℕ) (X : Finset (ℝ^d)) (hfree : E1088.RainbowFree 3 X) (hD : E1088.affDim X ≤ D)
    (hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ h) :
    (X.card : ℝ) ≤ 1 + (D + 1) * (1 + 4 * (E1088.LRcost (E1088.kG 3) (D + 2) * h)) := by
  classical
  set μ0 := E1088.LRcost (E1088.kG 3) (D + 2) * h with hμ0
  have hμ : 0 ≤ μ0 := mul_nonneg (E1088.one_le_LRcost' _ _) (Nat.cast_nonneg _)
  choose! rad hrad using fun o (ho : o ∈ X) => E1088.big_sphere D h X hfree hD hh o ho
  obtain ⟨t, htX, hspan, hind⟩ := exists_affineIndependent ℝ (ℝ^d) (X : Set (ℝ^d))
  have hfin : t.Finite := X.finite_toSet.subset htX
  haveI : Fintype t := hfin.fintype
  set O := hfin.toFinset with hO
  have hOt : (O : Set (ℝ^d)) = t := hfin.coe_toFinset
  have hOX : O ⊆ X := fun x hx => htX (hfin.mem_toFinset.1 hx)
  have hvs : vectorSpan ℝ t = vectorSpan ℝ (X : Set (ℝ^d)) := by
    rw [← direction_affineSpan, hspan, direction_affineSpan]
  have hdimO : E1088.affDim O = E1088.affDim X := by
    unfold E1088.affDim; rw [hOt, hvs]
  have hOcard : O.card ≤ E1088.affDim X + 1 := by
    have h1 := hind.card_le_finrank_succ
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hvs] at h1
    have h2 : O.card = Fintype.card t := hfin.card_toFinset
    rw [h2]; exact h1
  set Z := X.filter fun x => ∀ o ∈ O, x ≠ o ∧ Dist.dist x o = rad o with hZ
  have hcover : X ⊆ Z ∪ (O ∪ O.biUnion fun o => (X.erase o).filter fun x => Dist.dist x o ≠ rad o) := by
    intro x hx
    by_cases hz : x ∈ Z
    · exact Finset.mem_union_left _ hz
    refine Finset.mem_union_right _ ?_
    by_cases hxO : x ∈ O
    · exact Finset.mem_union_left _ hxO
    refine Finset.mem_union_right _ ?_
    have : ¬ ∀ o ∈ O, x ≠ o ∧ Dist.dist x o = rad o := fun h => hz (Finset.mem_filter.2 ⟨hx, h⟩)
    push Not at this
    obtain ⟨o, ho, hxo⟩ := this
    have hne : x ≠ o := fun e => hxO (e ▸ ho)
    exact Finset.mem_biUnion.2 ⟨o, ho, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hx⟩, hxo hne⟩⟩
  have hZ1 : Z.card ≤ 1 := by
    have hortho := E1088.ortho_of_equidistant Z O (fun o => rad o) fun z hz o ho => by
      rw [← dist_eq_norm]; exact ((Finset.mem_filter.1 hz).2 o ho).2
    have hadd := E1088.affDim_add_le_of_ortho Z O hortho
    have hU : E1088.affDim (Z ∪ O) ≤ E1088.affDim X := E1088.affDim_mono (Finset.union_subset (Finset.filter_subset _ _) hOX)
    have : E1088.affDim Z = 0 := by omega
    exact E1088.card_le_one_of_affDim_zero Z this
  have hbig : ∀ o ∈ O, (((X.erase o).filter fun x => Dist.dist x o ≠ rad o).card : ℝ) ≤ 4 * μ0 :=
    fun o ho => hrad o (hOX ho)
  have h1 := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h2 := Finset.card_biUnion_le (s := O) (t := fun o => (X.erase o).filter fun x => Dist.dist x o ≠ rad o)
  have h3 : ((O.biUnion fun o => (X.erase o).filter fun x => Dist.dist x o ≠ rad o).card : ℝ) ≤
      O.card * (4 * μ0) := by
    calc ((O.biUnion fun o => (X.erase o).filter fun x => Dist.dist x o ≠ rad o).card : ℝ)
        ≤ ∑ o ∈ O, (((X.erase o).filter fun x => Dist.dist x o ≠ rad o).card : ℝ) := by
          exact_mod_cast h2
      _ ≤ ∑ _o ∈ O, 4 * μ0 := Finset.sum_le_sum hbig
      _ = O.card * (4 * μ0) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hOD : (O.card : ℝ) ≤ D + 1 := by
    have : O.card ≤ D + 1 := by omega
    exact_mod_cast this
  have hX : (X.card : ℝ) ≤ Z.card + (O.card + O.card * (4 * μ0)) := by
    have : (X.card : ℝ) ≤ Z.card + (O.card + (O.biUnion fun o =>
        (X.erase o).filter fun x => Dist.dist x o ≠ rad o).card) := by exact_mod_cast h1
    linarith
  have hZr : (Z.card : ℝ) ≤ 1 := by exact_mod_cast hZ1
  have : (O.card : ℝ) * (1 + 4 * μ0) ≤ (D + 1) * (1 + 4 * μ0) :=
    mul_le_mul_of_nonneg_right hOD (by positivity)
  nlinarith

private theorem E1088.pow_le_pow_of_le {a : ℝ} (ha : 1 ≤ a) {p q : ℕ} (h : p ≤ q) : a ^ p ≤ a ^ q :=
  pow_le_pow_right₀ ha h

private theorem E1088.natsq_le_pow (a : ℝ) (ha : 2 ≤ a) (r : ℕ) : ((r ^ 2 : ℕ) : ℝ) ≤ a ^ (r ^ 2) := by
  have h1 : r ^ 2 < 2 ^ (r ^ 2) := Nat.lt_two_pow_self
  have h2 : ((r ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r ^ 2) := by exact_mod_cast h1.le
  exact h2.trans (pow_le_pow_left₀ (by norm_num) ha _)

private theorem E1088.claim_step (n : ℕ) (hn : 5 ≤ n) (c₁ : ℕ)
    (hE1 : ∀ (d D h r : ℕ), r ≤ n - 5 → ∀ (Γ' : ℝ), 1 ≤ Γ' →
      ∃ ratio : ℝ, 1 ≤ ratio ∧ ratio ≤ ((D + 2 : ℕ) : ℝ) ^ c₁ * Γ' ^ c₁ ∧
        ∀ (X : Finset (ℝ^d)), E1088.Ambient n D h X → ∀ (S W : Finset (ℝ^d)) (σ : ℝ),
          E1088.Config X S W r σ → E1088.smin n D h ≤ σ → E1088.HRholds S W σ Γ' →
          ∀ b ∈ W, (E1088.Big S W b (ratio * σ)).card < E1088.Kr n r)
    (r g : ℕ) (hr : r ≤ n - 5)
    (hclaim : ∀ (d D h : ℕ) (X : Finset (ℝ^d)), E1088.Ambient n D h X → 1 ≤ D →
      E1088.ClaimAt X (r + 1) (((D + 2 : ℕ) : ℝ) ^ g) (E1088.smin n D h)) :
    ∀ (d D h : ℕ) (X : Finset (ℝ^d)), E1088.Ambient n D h X → 1 ≤ D →
      E1088.ClaimAt X r (((D + 2 : ℕ) : ℝ) ^ (2 * (E1088.Kr n r - 1 + 2 * r + r.choose 2) +
        (g + c₁ + c₁ * (g + r ^ 2 + 1)) + r ^ 2 + 1)) (E1088.smin n D h) := by
  intro d D h X hX hD S W σ hc hσ
  have ha3' : (3 : ℝ) ≤ ((D + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ D + 2 by omega)
  set a : ℝ := ((D + 2 : ℕ) : ℝ) with ha
  have ha3 : 3 ≤ a := ha3'
  have ha1 : 1 ≤ a := by linarith
  have hσ1 : 1 ≤ σ := (E1088.one_le_smin n D h).trans hσ
  have hσpos : 0 < σ := by linarith
  set Γ := a ^ g with hΓ
  have hΓ1 : 1 ≤ Γ := one_le_pow₀ ha1
  have hcl := hclaim d D h X hX hD
  have hHR := E1088.lemma_HR X r Γ (E1088.smin n D h) σ hcl S W hc hσpos hσ
  set Γ' := Γ + (r : ℝ) ^ 2 with hΓ'
  have hΓ'1 : 1 ≤ Γ' := by have := sq_nonneg (r : ℝ); linarith
  obtain ⟨ratio, hrat1, hrat, hbig⟩ := hE1 d D h r hr Γ' hΓ'1
  have hbig' : ∀ b ∈ W, (E1088.Big S W b (ratio * σ)).card ≤ E1088.Kr n r - 1 := by
    intro b hb; have := hbig X hX S W σ hc hσ hHR b hb; omega
  have hkill := E1088.lemma_1_2 X D hX.dim r (E1088.Kr n r - 1) Γ (E1088.smin n D h) σ (ratio * σ) hcl S W hc
    (by linarith) hσpos hσ (by nlinarith) hbig'
  have hr2 : (r : ℝ) ^ 2 ≤ a ^ (r ^ 2) := by
    have := E1088.natsq_le_pow a (by linarith) r; push_cast at this; exact this
  have hΓ'le : Γ' ≤ a ^ (g + r ^ 2 + 1) := by
    have e1 : Γ ≤ a ^ (g + r ^ 2) := E1088.pow_le_pow_of_le ha1 (by omega)
    have e2 : a ^ (r ^ 2) ≤ a ^ (g + r ^ 2) := E1088.pow_le_pow_of_le ha1 (by omega)
    have e3 : a ^ (g + r ^ 2 + 1) = a ^ (g + r ^ 2) * a := pow_succ _ _
    have e4 : 1 ≤ a ^ (g + r ^ 2) := one_le_pow₀ ha1
    rw [e3]; nlinarith
  have hratle : ratio ≤ a ^ (c₁ + c₁ * (g + r ^ 2 + 1)) := by
    rw [pow_add, mul_comm c₁, pow_mul]
    exact hrat.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hΓ'le c₁) (by positivity))
  set E := g + c₁ + c₁ * (g + r ^ 2 + 1) with hE
  have hΓrat : Γ * ratio ≤ a ^ E := by
    rw [hE, Nat.add_assoc, pow_add]
    exact mul_le_mul_of_nonneg_left hratle (by positivity)
  have hsum : Γ * ratio + (r : ℝ) ^ 2 + 1 ≤ a ^ (E + r ^ 2 + 1) := by
    have e1 : a ^ E ≤ a ^ (E + r ^ 2) := E1088.pow_le_pow_of_le ha1 (by omega)
    have e2 : a ^ (r ^ 2) ≤ a ^ (E + r ^ 2) := E1088.pow_le_pow_of_le ha1 (by omega)
    have e3 : (1 : ℝ) ≤ a ^ (E + r ^ 2) := one_le_pow₀ ha1
    have e4 : a ^ (E + r ^ 2 + 1) = a ^ (E + r ^ 2) * a := pow_succ _ _
    rw [e4]; nlinarith
  have hdS : (E1088.dists S).card ≤ r.choose 2 := by
    have := E1088.card_dists_le S; rw [hc.card] at this; exact this
  have hP : ((((D + 2) ^ (E1088.Kr n r - 1 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) : ℝ) ≤
      a ^ (2 * (E1088.Kr n r - 1 + 2 * r + r.choose 2)) := by
    rw [ha]
    push_cast
    rw [← pow_mul, mul_comm (E1088.Kr n r - 1 + 2 * r + (E1088.dists S).card) 2]
    exact pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) D; linarith) (by omega)
  have hP0 : (0 : ℝ) ≤ ((((D + 2) ^ (E1088.Kr n r - 1 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  calc (W.card : ℝ)
      ≤ ((((D + 2) ^ (E1088.Kr n r - 1 + 2 * r + (E1088.dists S).card)) ^ 2 : ℕ) : ℝ) *
          (Γ * (ratio * σ) + (r : ℝ) ^ 2 * σ + 1) := hkill
    _ ≤ a ^ (2 * (E1088.Kr n r - 1 + 2 * r + r.choose 2)) * ((Γ * ratio + (r : ℝ) ^ 2 + 1) * σ) := by
        apply mul_le_mul hP _ (by positivity) (by positivity)
        nlinarith
    _ ≤ a ^ (2 * (E1088.Kr n r - 1 + 2 * r + r.choose 2)) * (a ^ (E + r ^ 2 + 1) * σ) := by
        gcongr
    _ = a ^ (2 * (E1088.Kr n r - 1 + 2 * r + r.choose 2) + E + r ^ 2 + 1) * σ := by
        rw [show 2 * (E1088.Kr n r - 1 + 2 * r + r.choose 2) + E + r ^ 2 + 1 =
          2 * (E1088.Kr n r - 1 + 2 * r + r.choose 2) + (E + r ^ 2 + 1) by ring, pow_add]; ring

private theorem E1088.all_claims (n : ℕ) (hn : 4 ≤ n) :
    ∃ c : ℕ, ∀ (d D h : ℕ) (X : Finset (ℝ^d)), E1088.Ambient n D h X → 1 ≤ D →
      E1088.ClaimAt X 0 (((D + 2 : ℕ) : ℝ) ^ c) (E1088.smin n D h) := by
  obtain ⟨c₀, htop⟩ := E1088.theorem_Rplus_proved n hn
  rcases Nat.eq_or_lt_of_le hn with rfl | hn5
  · exact ⟨c₀, fun d D h X hX hD => htop d D h X hX hD 0 (by norm_num) (by norm_num)⟩
  have hn5' : 5 ≤ n := hn5
  obtain ⟨c₁, hE1⟩ := E1088.theorem_E1_proved n hn5'
  have key : ∀ i, i ≤ n - 4 → ∃ c : ℕ, ∀ (d D h : ℕ) (X : Finset (ℝ^d)), E1088.Ambient n D h X →
      1 ≤ D → E1088.ClaimAt X (n - 4 - i) (((D + 2 : ℕ) : ℝ) ^ c) (E1088.smin n D h) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨c₀, fun d D h X hX hD => htop d D h X hX hD (n - 4 - 0) (by omega) (by omega)⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, hg⟩ := ih (by omega)
      have hr : n - 4 - (i + 1) ≤ n - 5 := by omega
      have hlev : n - 4 - (i + 1) + 1 = n - 4 - i := by omega
      refine ⟨_, E1088.claim_step n hn5' c₁ hE1 (n - 4 - (i + 1)) g hr ?_⟩
      intro d D h X hX hD
      rw [hlev]; exact hg d D h X hX hD
  obtain ⟨c, hc⟩ := key (n - 4) le_rfl
  refine ⟨c, fun d D h X hX hD => ?_⟩
  have := hc d D h X hX hD
  rwa [show n - 4 - (n - 4) = 0 by omega] at this

private theorem E1088.config_zero {d : ℕ} (X : Finset (ℝ^d)) (σ : ℝ) : E1088.Config X ∅ X 0 σ := by
  refine ⟨Finset.empty_subset _, ?_, rfl, subset_refl _, Finset.disjoint_empty_right _, ?_, by simp⟩
  · intro a ha; simp at ha
  · intro x _ a ha a' ha' _ _ _ _ hne _ _
    simp only [Finset.insert_empty, Finset.mem_singleton] at ha ha'
    exact absurd (ha.trans ha'.symm) hne

private theorem E1088.two_rpow_natpow (a : ℝ) (ha : 0 < a) (c : ℕ) : a ^ c = (2 : ℝ) ^ (c * Real.logb 2 a) := by
  rw [mul_comm (c : ℝ), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) ha,
    Real.rpow_natCast]

private theorem E1088.halving_step_ge4 (n : ℕ) (hn : 4 ≤ n) : E1088.HalvingStep n := by
  obtain ⟨c, hc⟩ := E1088.all_claims n hn
  obtain ⟨Ck, hCk0, hCk⟩ := E1088.LRcost_le (E1088.kstar n)
  refine ⟨c + 2 * n + 2 + 6 * Ck + 1, by positivity, fun d D B X hX hD hY => ?_⟩
  set Cst : ℝ := c + 2 * n + 2 + 6 * Ck + 1 with hCst
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · have := E1088.card_le_one_of_affDim_zero X (by have := hD; omega)
    have h1 : (X.card : ℝ) ≤ 1 := by exact_mod_cast this
    simp only [E1088.halvingExp, Nat.cast_zero, Real.sqrt_zero, MulZeroClass.zero_mul, MulZeroClass.mul_zero, Real.rpow_zero,
      one_mul]
    have := Nat.cast_nonneg (α := ℝ) B; linarith
  have hamb : E1088.Ambient n D B X :=
    ⟨hX, hD, fun Y hYX hYd => hY Y ((E1088.rainbowFree_iff n Y).2 fun A hA hAn =>
      (E1088.rainbowFree_iff n X).1 hX A (hA.trans hYX) hAn) hYd⟩
  have hbound := hc d D B X hamb hDpos ∅ X (E1088.smin n D B) (E1088.config_zero X _) le_rfl
  set L : ℝ := Real.sqrt D * Real.logb 2 (D + 2) with hL
  have hL1 : 1 ≤ L := E1088.sqrt_mul_logb_ge_one D hDpos
  have hsq1 : 1 ≤ Real.sqrt D := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hDpos)
  have hlog0 : 0 ≤ Real.logb 2 ((D : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) D; linarith)
  have hA : (((D + 2 : ℕ) : ℝ)) ^ c ≤ (2 : ℝ) ^ (c * L) := by
    rw [E1088.two_rpow_natpow _ (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [hL]; nlinarith
  have hB4 : (4 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ ((2 * n + 2) * L) := by
    rw [show (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (((2 * n + 2 : ℕ) : ℝ)) by
      rw [Real.rpow_natCast, show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; norm_num]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; nlinarith
  have hLr : E1088.Lr (D + 2) ≤ 6 * L := by
    unfold E1088.Lr
    push_cast
    have h1 : Real.sqrt ((D : ℝ) + 2 + 2) ≤ 3 * Real.sqrt D := by
      rw [show (3 : ℝ) * Real.sqrt D = Real.sqrt (9 * D) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      apply Real.sqrt_le_sqrt
      have : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
      linarith
    have h2 : Real.logb 2 ((D : ℝ) + 2 + 2) ≤ 2 * Real.logb 2 ((D : ℝ) + 2) := by
      rw [← Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      rw [show ((D : ℝ) + 2) ^ (2 : ℝ) = ((D : ℝ) + 2) ^ (2 : ℕ) by norm_cast]
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    have h3 : 0 ≤ Real.logb 2 ((D : ℝ) + 2 + 2) :=
      Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) D; linarith)
    calc Real.sqrt ((D : ℝ) + 2 + 2) * Real.logb 2 ((D : ℝ) + 2 + 2)
        ≤ (3 * Real.sqrt D) * (2 * Real.logb 2 ((D : ℝ) + 2)) :=
          mul_le_mul h1 h2 h3 (by positivity)
      _ = 6 * L := by rw [hL]; ring
  have hC : E1088.LRcost (E1088.kstar n) (D + 2) ≤ (2 : ℝ) ^ (6 * Ck * L) := by
    refine (hCk (D + 2)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    nlinarith
  have hB1 : (0 : ℝ) ≤ B + 1 := by positivity
  calc (X.card : ℝ) ≤ (((D + 2 : ℕ) : ℝ)) ^ c * E1088.smin n D B := hbound
    _ = (((D + 2 : ℕ) : ℝ)) ^ c * (4 ^ (n + 1) * E1088.LRcost (E1088.kstar n) (D + 2)) * (B + 1) := by
        unfold E1088.smin; ring
    _ ≤ (2 : ℝ) ^ (c * L) * ((2 : ℝ) ^ ((2 * n + 2) * L) * (2 : ℝ) ^ (6 * Ck * L)) * (B + 1) := by
        have hLR0 : 0 ≤ E1088.LRcost (E1088.kstar n) (D + 2) := le_trans zero_le_one (E1088.one_le_LRcost _ _)
        apply mul_le_mul_of_nonneg_right _ hB1
        exact mul_le_mul hA (mul_le_mul hB4 hC hLR0 (by positivity)) (by positivity)
          (by positivity)
    _ = (2 : ℝ) ^ ((c + 2 * n + 2 + 6 * Ck) * L) * (B + 1) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    _ ≤ (2 : ℝ) ^ E1088.halvingExp Cst D * (B + 1) := by
        gcongr
        · norm_num
        · rw [E1088.halvingExp, hCst, ← hL]; nlinarith

private theorem E1088.Lr_le (D : ℕ) (hDpos : 0 < D) :
    E1088.Lr (D + 2) ≤ 6 * (Real.sqrt D * Real.logb 2 (D + 2)) := by
  unfold E1088.Lr
  push_cast
  have h1 : Real.sqrt ((D : ℝ) + 2 + 2) ≤ 3 * Real.sqrt D := by
    rw [show (3 : ℝ) * Real.sqrt D = Real.sqrt (9 * D) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    apply Real.sqrt_le_sqrt
    have : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
    linarith
  have h2 : Real.logb 2 ((D : ℝ) + 2 + 2) ≤ 2 * Real.logb 2 ((D : ℝ) + 2) := by
    rw [← Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    rw [show ((D : ℝ) + 2) ^ (2 : ℝ) = ((D : ℝ) + 2) ^ (2 : ℕ) by norm_cast]
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have h3 : 0 ≤ Real.logb 2 ((D : ℝ) + 2 + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) D; linarith)
  calc Real.sqrt ((D : ℝ) + 2 + 2) * Real.logb 2 ((D : ℝ) + 2 + 2)
      ≤ (3 * Real.sqrt D) * (2 * Real.logb 2 ((D : ℝ) + 2)) :=
        mul_le_mul h1 h2 h3 (by positivity)
    _ = 6 * (Real.sqrt D * Real.logb 2 (D + 2)) := by ring

private theorem E1088.halving_step_three : E1088.HalvingStep 3 := by
  obtain ⟨Ck, hCk0, hCk⟩ := E1088.LRcost_le (E1088.kG 3)
  refine ⟨4 + 6 * Ck + 1, by positivity, fun d D B X hX hD hY => ?_⟩
  set Cst : ℝ := 4 + 6 * Ck + 1 with hCst
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · have := E1088.card_le_one_of_affDim_zero X (by have := hD; omega)
    have h1 : (X.card : ℝ) ≤ 1 := by exact_mod_cast this
    simp only [E1088.halvingExp, Nat.cast_zero, Real.sqrt_zero, MulZeroClass.zero_mul, MulZeroClass.mul_zero, Real.rpow_zero,
      one_mul]
    have := Nat.cast_nonneg (α := ℝ) B; linarith
  have hh : ∀ Y ⊆ X, E1088.affDim Y ≤ D / 2 → Y.card ≤ B := fun Y hYX hYd =>
    hY Y ((E1088.rainbowFree_iff 3 Y).2 fun A hA hAn => (E1088.rainbowFree_iff 3 X).1 hX A (hA.trans hYX) hAn)
      hYd
  have hb := E1088.card_le_n3 D B X hX hD hh
  set L : ℝ := Real.sqrt D * Real.logb 2 (D + 2) with hL
  have hL1 : 1 ≤ L := E1088.sqrt_mul_logb_ge_one D hDpos
  have hsq1 : 1 ≤ Real.sqrt D := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hDpos)
  have hlog0 : 0 ≤ Real.logb 2 ((D : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) D; linarith)
  set LR := E1088.LRcost (E1088.kG 3) (D + 2) with hLRdef
  have hLR1 : 1 ≤ LR := E1088.one_le_LRcost _ _
  have hLR : LR ≤ (2 : ℝ) ^ (6 * Ck * L) := by
    refine (hCk (D + 2)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have := E1088.Lr_le D hDpos; rw [← hL] at this; nlinarith
  have hD2 : ((D : ℝ) + 2) ≤ (2 : ℝ) ^ L := by
    calc ((D : ℝ) + 2) = (2 : ℝ) ^ (Real.logb 2 ((D : ℝ) + 2)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ ≤ (2 : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hL]; nlinarith)
  have h5 : (5 : ℝ) ≤ (2 : ℝ) ^ (3 * L) := by
    calc (5 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℕ) : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (3 * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hstep : (X.card : ℝ) ≤ ((D : ℝ) + 2) * (5 * LR * (B + 1)) := by
    have e1 : 1 + 4 * (LR * B) ≤ 5 * LR * (B + 1) := by nlinarith
    have e2 : (0 : ℝ) ≤ 1 + 4 * (LR * B) := by positivity
    have e3 : (1 : ℝ) ≤ 1 + 4 * (LR * B) := by nlinarith
    calc (X.card : ℝ) ≤ 1 + (D + 1) * (1 + 4 * (LR * B)) := hb
      _ ≤ ((D : ℝ) + 2) * (1 + 4 * (LR * B)) := by nlinarith
      _ ≤ ((D : ℝ) + 2) * (5 * LR * (B + 1)) := by gcongr
  calc (X.card : ℝ) ≤ ((D : ℝ) + 2) * (5 * LR * (B + 1)) := hstep
    _ ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ (3 * L) * (2 : ℝ) ^ (6 * Ck * L) * (B + 1)) := by
        apply mul_le_mul hD2 _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h5 hLR (by linarith) (by positivity)
    _ = (2 : ℝ) ^ ((4 + 6 * Ck) * L) * (B + 1) := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]; ring_nf
    _ ≤ (2 : ℝ) ^ E1088.halvingExp Cst D * (B + 1) := by
        gcongr
        · norm_num
        · rw [E1088.halvingExp, hCst, ← hL]; nlinarith

private theorem E1088.halving_step : ∀ n ≥ 3, E1088.HalvingStep n := by
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with rfl | h
  · exact E1088.halving_step_three
  · exact E1088.halving_step_ge4 n h

private theorem count_good_subsets {V : Type*} (U : Finset V) (t m : ℕ)
    (good : Finset V → Prop) [DecidablePred good]
    (h : ∀ Y ⊆ U, Y.card = m → ∃ A ⊆ Y, A.card = t ∧ good A) :
    U.card.choose m ≤ ((U.powersetCard t).filter good).card *
      (U.card - t).choose (m - t) := by
  classical
  let F := U.powersetCard m
  let G := (U.powersetCard t).filter good
  let r (Y A : Finset V) := A ⊆ Y
  have lower : ∀ Y ∈ F, 1 ≤ (G.bipartiteAbove r Y).card := by
    intro Y hY
    obtain ⟨hYU, hm⟩ := Finset.mem_powersetCard.mp hY
    obtain ⟨A, hAY, ht, hg⟩ := h Y hYU hm
    apply Finset.card_pos.mpr
    exact ⟨A, (Finset.mem_bipartiteAbove r).mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hAY.trans hYU,ht⟩,hg⟩,hAY⟩⟩
  have upper : ∀ A ∈ G, (F.bipartiteBelow r A).card ≤ (U.card-t).choose (m-t) := by
    intro A hA
    obtain ⟨hAU, hAt⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
    calc
      (F.bipartiteBelow r A).card ≤ ((U \ A).powersetCard (m-t)).card := by
        apply Finset.card_le_card_of_injOn (fun Y => Y \ A)
        · intro Y hY
          obtain ⟨hYF, hAY⟩ := (Finset.mem_bipartiteBelow r).mp hY
          obtain ⟨hYU, hYm⟩ := Finset.mem_powersetCard.mp hYF
          apply Finset.mem_powersetCard.mpr
          exact ⟨fun x hx => Finset.mem_sdiff.mpr
            ⟨hYU (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩,
            by rw [Finset.card_sdiff_of_subset hAY, hYm, hAt]⟩
        · intro Y hY Z hZ he
          obtain ⟨_, hAY⟩ := (Finset.mem_bipartiteBelow r).mp hY
          obtain ⟨_, hAZ⟩ := (Finset.mem_bipartiteBelow r).mp hZ
          simpa only [Finset.sdiff_union_of_subset hAY, Finset.sdiff_union_of_subset hAZ]
            using congrArg (fun T => T ∪ A) he
      _ = (U.card-t).choose (m-t) := by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hAU, hAt]
  simpa only [F, G, Finset.card_powersetCard, Nat.mul_one] using
    Finset.card_mul_le_card_mul r lower upper


private theorem least_threshold_attained (d n : ℕ) (hn : 3 ≤ n) :
    Erdos1088.f d n ∈ Erdos1088.cardSet d n := by
  obtain ⟨C,hC,hstep⟩ := E1088.halving_step n hn
  have hcard := E1088.card_le_of_rainbowFree n C hC hstep
  let m := max n ⌊(2:ℝ) ^ E1088.solvedExp C d⌋₊
  apply Nat.sInf_mem
  refine ⟨m, le_max_left _ _, fun Y hY => ?_⟩
  by_contra hbad
  have h := hcard d d Y hbad (E1088.affDim_le Y)
  have hfloor : Y.card + 1 ≤ ⌊(2:ℝ) ^ E1088.solvedExp C d⌋₊ := Nat.le_floor (by exact_mod_cast h)
  exact (Nat.not_succ_le_self Y.card) ((hfloor.trans (le_max_right _ _)).trans_eq hY.symm)

private theorem rainbow_threshold_and_count (n : ℕ) (hn : 3 ≤ n) :
    ((fun d : ℕ => Real.logb 2 (Erdos1088.f d n : ℝ)) =o[Filter.atTop] (fun d : ℕ => (d : ℝ))) ∧
    ∀ (d : ℕ) (U : Finset (EuclideanSpace ℝ (Fin d))),
      U.card.choose (Erdos1088.f d n) ≤
        (@Finset.filter _ Erdos1088.PairwiseDistancesDistinct (Classical.decPred _) (U.powersetCard n)).card *
        (U.card - n).choose (Erdos1088.f d n - n) := by
  classical
  refine ⟨E1088.erdos_1088_of_halving E1088.halving_step n hn, fun d U => ?_⟩
  have hthreshold := (least_threshold_attained d n hn).2
  exact count_good_subsets U n (Erdos1088.f d n) Erdos1088.PairwiseDistancesDistinct
    (fun Y _ hY => hthreshold Y hY)


theorem Opn.erdos_1088 :
    ∀ n ≥ 3,
      (fun d : ℕ ↦ Real.logb 2 (f d n : ℝ)) =o[atTop] (fun d : ℕ ↦ (d : ℝ)) := by
  exact fun n hn => (rainbow_threshold_and_count n hn).1
