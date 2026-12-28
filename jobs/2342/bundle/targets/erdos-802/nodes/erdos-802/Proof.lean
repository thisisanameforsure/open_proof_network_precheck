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
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphDegrees
import Defs.CombinatoricsSimpleGraphEdgeColouring

/-! Erdős problem 802: Is it true that any $K_r$-free graph on $n$ vertices with average degree $t$ contains an independent set on $$\gg_r \frac{\log t}{t}n$$ many vertices? — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/802.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Real
open scoped Classical
open scoped Classical
open scoped Classical
open scoped Classical
open scoped Classical

/- Proof of the logarithmic bound by OpenAI; all-degree extension by @AItoBit.
Pinned Left to Solve port by @marcusbuffett. The original references and copyright notices follow.
Contribution to Open Proof Network by Haowei Li, https://orcid.org/0000-0002-1268-6586,
math-volunteer-bc355864, with OpenAI Codex. Apache-2.0. -/
/-!
Port of OpenAI's public proof of the logarithmic independence bound, from
https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/A-Logarithmic-Independence-Bound-for-Clique-Free-Graphs-September-25-2026
The passage to all clique sizes and all average degrees is from @AItoBit at
https://github.com/AItoBit/formal-conjectures/tree/8cf6eb5d0204f9590118597b40185cc8d19db587/proofs/erdos802
Both sources are used under Apache-2.0. Adapted to the pinned target by @marcusbuffett.
-/


private noncomputable def CliqueLog.averageDegree {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

private lemma CliqueBound.Numerical.log_bounds {x : ℝ} (hx : 32 ≤ x) : 1 ≤ Real.log x ∧ 7 * Real.log x ≤ x := by
  have hx0 : 0 < x := by linarith
  have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlower := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ x by linarith)
  rw [h4] at hlower
  have hupper := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0 : ℝ) < 32))
  rw [Real.log_div hx0.ne' (by norm_num), h32] at hupper
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  constructor <;> linarith

private lemma CliqueBound.Numerical.pow_six_le_exp {x : ℝ} (hx : 32 ≤ x) : x ^ 6 ≤ Real.exp x := by
  have hx0 : 0 < x := by linarith
  have hlog := CliqueBound.Numerical.log_bounds hx
  calc
    _ = Real.exp (6 * Real.log x) := by
      have hp : Real.log (x ^ 6) = 6 * Real.log x := by simp only [Real.log_pow, Nat.cast_ofNat]
      rw [← hp, Real.exp_log (pow_pos hx0 6)]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

private lemma CliqueBound.Numerical.exp_neg_le_inv_pow_seven {x : ℝ} (hx : 32 ≤ x) :
    Real.exp (-x) ≤ 1 / x ^ 7 := by
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ Real.exp (-(7 * Real.log x)) := Real.exp_le_exp.2 (by linarith [(CliqueBound.Numerical.log_bounds hx).2])
    _ = _ := by
      have hp : Real.log (x ^ 7) = 7 * Real.log x := by simp only [Real.log_pow, Nat.cast_ofNat]
      rw [Real.exp_neg, ← hp, Real.exp_log (pow_pos hx0 7)]
      simp only [one_div]

private noncomputable def CliqueBound.Numerical.threshold (x : ℝ) : ℝ := 1 / (Real.exp x * x ^ 6)

private lemma CliqueBound.Numerical.threshold_pos {x : ℝ} (hx : 0 < x) : 0 < CliqueBound.Numerical.threshold x :=
  one_div_pos.2 (mul_pos (Real.exp_pos x) (pow_pos hx 6))

private lemma CliqueBound.Numerical.growth_factor_le {x : ℝ} (hx : 32 ≤ x) :
    1 + Real.exp x / CliqueBound.Numerical.threshold x ≤ Real.exp (4 * x) := by
  have hx0 : 0 ≤ x := by linarith
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp_iff.2 hx0
  have he2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hp3 : 1 ≤ Real.exp x ^ 3 := one_le_pow₀ he1
  have hid : Real.exp x / CliqueBound.Numerical.threshold x = Real.exp x * Real.exp x * x ^ 6 := by
    unfold CliqueBound.Numerical.threshold
    simp only [div_div_eq_mul_div, div_one]
    ring
  rw [hid, show 4 * x = (4 : ℕ) * x by norm_num, Real.exp_nat_mul]
  calc
    _ ≤ 1 + Real.exp x * Real.exp x * Real.exp x :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (CliqueBound.Numerical.pow_six_le_exp hx) (by positivity))
    _ = 1 + Real.exp x ^ 3 := by ring
    _ ≤ 2 * Real.exp x ^ 3 := by linarith
    _ ≤ Real.exp x * Real.exp x ^ 3 := mul_le_mul_of_nonneg_right he2 (by positivity)
    _ = _ := by ring

private lemma CliqueBound.Numerical.leakage_factor {x : ℝ} (hx : 0 < x) :
    x ^ 2 * CliqueBound.Numerical.threshold x * Real.exp x = 1 / x ^ 4 := by
  unfold CliqueBound.Numerical.threshold
  field_simp [hx.ne', (Real.exp_pos x).ne']

private lemma CliqueBound.Numerical.ceil_bounds {x : ℝ} (hx : 32 ≤ x) :
    0 < ⌈x⌉₊ ∧ x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have hl := Nat.le_ceil x
  have hu := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  refine ⟨?_, hl, by linarith⟩
  have : (0 : ℝ) < (⌈x⌉₊ : ℝ) := by linarith
  exact_mod_cast this

private noncomputable def CliqueBound.Numerical.lossRatio (x : ℝ) : ℝ := Real.log x / Real.sqrt x

private noncomputable def CliqueBound.Numerical.scale (X : ℝ) : ℕ → ℝ
  | 0 => X
  | n+1 => (CliqueBound.Numerical.scale X n)^2

private lemma CliqueBound.Numerical.scale_ge {X : ℝ} (hX : 1 ≤ X) (n : ℕ) : X ≤ CliqueBound.Numerical.scale X n := by
  induction n with
  | zero => simp [CliqueBound.Numerical.scale]
  | succ n ih =>
    have ht : 1 ≤ CliqueBound.Numerical.scale X n := hX.trans ih
    dsimp [CliqueBound.Numerical.scale]
    nlinarith

private lemma CliqueBound.Numerical.scale_ge_add {X : ℝ} (hX : 2 ≤ X) (n : ℕ) : X + n ≤ CliqueBound.Numerical.scale X n := by
  induction n with
  | zero => simp [CliqueBound.Numerical.scale]
  | succ n ih =>
    have ht : 2 ≤ CliqueBound.Numerical.scale X n := hX.trans (CliqueBound.Numerical.scale_ge (by linarith) n)
    simp only [CliqueBound.Numerical.scale, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma CliqueBound.Numerical.lossRatio_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ CliqueBound.Numerical.lossRatio x :=
  div_nonneg (Real.log_nonneg hx) (Real.sqrt_nonneg _)

private lemma CliqueBound.Numerical.lossRatio_square {x : ℝ} (hx : 16 ≤ x) : CliqueBound.Numerical.lossRatio (x^2) ≤ (1/2) * CliqueBound.Numerical.lossRatio x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq := Real.sq_sqrt hx0.le
  have hs0 := Real.sqrt_nonneg x
  have hs : 4 ≤ Real.sqrt x := by nlinarith
  unfold CliqueBound.Numerical.lossRatio
  rw [Real.log_pow, Real.sqrt_sq hx0.le]
  norm_num only [Nat.cast_ofNat]
  apply (div_le_iff₀ hx0).2
  rw [mul_assoc, div_mul_eq_mul_div]
  have hid : (Real.log x * x) / Real.sqrt x = Real.log x * Real.sqrt x := by
    apply (div_eq_iff (by linarith : Real.sqrt x ≠ 0)).2
    nlinarith
  have hid' : Real.log x / Real.sqrt x * x = Real.log x * Real.sqrt x := by
    calc
      _ = Real.log x * x / Real.sqrt x := by ring
      _ = _ := hid
  rw [hid']
  nlinarith [mul_le_mul_of_nonneg_left hs hl]

private lemma CliqueBound.Numerical.lossRatio_scale {X : ℝ} (hX : 16 ≤ X) (n : ℕ) :
    CliqueBound.Numerical.lossRatio (CliqueBound.Numerical.scale X n) ≤ (1/2 : ℝ)^n * CliqueBound.Numerical.lossRatio X := by
  induction n with
  | zero => simp [CliqueBound.Numerical.scale]
  | succ n ih =>
    have ht : 16 ≤ CliqueBound.Numerical.scale X n := hX.trans (CliqueBound.Numerical.scale_ge (by linarith) n)
    calc
      _ ≤ (1/2) * CliqueBound.Numerical.lossRatio (CliqueBound.Numerical.scale X n) := CliqueBound.Numerical.lossRatio_square ht
      _ ≤ (1/2) * ((1/2 : ℝ)^n * CliqueBound.Numerical.lossRatio X) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

private lemma CliqueBound.Numerical.inv_scale {X : ℝ} (hX : 2 ≤ X) (n : ℕ) :
    1 / CliqueBound.Numerical.scale X n ≤ (1/2 : ℝ)^n * (1/X) := by
  induction n with
  | zero => simp [CliqueBound.Numerical.scale]
  | succ n ih =>
    have ht : 2 ≤ CliqueBound.Numerical.scale X n := hX.trans (CliqueBound.Numerical.scale_ge (by linarith) n)
    have ht0 : 0 < CliqueBound.Numerical.scale X n := by linarith
    have he : 1 / (CliqueBound.Numerical.scale X n)^2 ≤ (1/2) * (1 / CliqueBound.Numerical.scale X n) := by
      apply (div_le_iff₀ (pow_pos ht0 2)).2
      field_simp
      nlinarith
    calc
      _ ≤ (1/2) * (1 / CliqueBound.Numerical.scale X n) := he
      _ ≤ (1/2) * ((1/2 : ℝ)^n * (1/X)) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

private lemma CliqueBound.Numerical.exists_iteration_threshold (a : ℝ) :
    ∃ X : ℝ, 32 ≤ X ∧ a * CliqueBound.Numerical.lossRatio X ≤ 1/4 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have ht : Filter.Tendsto (fun x : ℝ ↦ a * CliqueBound.Numerical.lossRatio x) Filter.atTop (nhds 0) := by
    simpa only [CliqueBound.Numerical.lossRatio, Real.sqrt_eq_rpow, MulZeroClass.mul_zero] using h.const_mul a
  have he : ∀ᶠ x : ℝ in Filter.atTop, a * CliqueBound.Numerical.lossRatio x < 1/4 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.1 he
  exact ⟨Max.max 32 X, le_max_left _ _, (hX (Max.max 32 X) (le_max_right _ _)).le⟩

private lemma CliqueBound.Numerical.recurrence_bound {B q ε t m s : ℝ}
    (hB : 1 ≤ B) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (_hε0 : 0 ≤ ε) (hε : ε ≤ q/4) (_ht : 0 ≤ t) (hm : 0 ≤ m)
    (hs : s ≤ q/2)
    (hstep : (1-ε)*t - s*m ≤ B*(2-2*q)*m) :
    t ≤ B*(2-q)*m := by
  have hB0 : 0 ≤ B := by linarith
  have hb : 0 ≤ B*(2-q) := mul_nonneg hB0 (by linarith)
  have hb2 : B*(2-q) ≤ 2*B := by nlinarith
  have hnum : B*(2-2*q)+s ≤ (1-ε)*(B*(2-q)) := by
    have he : ε * (B*(2-q)) ≤ (q/4)*(2*B) :=
      mul_le_mul hε hb2 hb (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 hB) hq0]
  have hpos : 0 < 1-ε := by linarith
  apply (mul_le_mul_iff_right₀ hpos).1
  have hh := mul_le_mul_of_nonneg_right hnum hm
  nlinarith only [hh,hstep]

private noncomputable def CliqueWeights.mass {V : Type u} (w : V → ℝ) (A : Finset V) : ℝ := ∑ v ∈ A, w v

private noncomputable def CliqueWeights.neighbors {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj v)

private lemma CliqueWeights.mem_neighbors {V : Type u} [Fintype V] (G : SimpleGraph V) (u v : V) :
    v ∈ CliqueWeights.neighbors G u ↔ G.Adj u v := by
  classical
  simp [CliqueWeights.neighbors]

private noncomputable def CliqueWeights.crossMass {V : Type u} (G : SimpleGraph V) (w : V → ℝ) (A B : Finset V) : ℝ := by
  classical
  exact ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then w u * w v else 0

private noncomputable def CliqueWeights.edgeMass {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  CliqueWeights.crossMass G w Finset.univ Finset.univ / 2

private noncomputable def CliqueWeights.neighborMass {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (u : V) : ℝ :=
  CliqueWeights.mass w (CliqueWeights.neighbors G u)

private noncomputable def CliqueWeights.commonMass {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (u v : V) : ℝ := by
  classical
  exact CliqueWeights.mass w (CliqueWeights.neighbors G u ∩ CliqueWeights.neighbors G v)

private noncomputable def CliqueWeights.triangleAt {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (u : V) : ℝ :=
  ∑ v ∈ CliqueWeights.neighbors G u, w v * CliqueWeights.commonMass G w u v

private noncomputable def CliqueWeights.triangleMass {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  (∑ u, w u * CliqueWeights.triangleAt G w u) / 6

private noncomputable def CliqueWeights.growth (x s : ℝ) : ℝ := s * (x + Max.max 0 (Real.log (1 / s)))

private noncomputable def CliqueWeights.CrossBound {V : Type u} (G : SimpleGraph V) (w : V → ℝ) (C : ℝ) : Prop :=
  ∀ (x : ℝ), 1 ≤ x → ∀ (A B : Finset V),
    CliqueWeights.mass w A ≤ Real.exp x → CliqueWeights.mass w B ≤ Real.exp x →
      CliqueWeights.crossMass G w A B ≤ C * CliqueWeights.growth x (CliqueWeights.mass w A)

private lemma CliqueWeights.mass_nonneg {V : Type u} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (A : Finset V) :
    0 ≤ CliqueWeights.mass w A := Finset.sum_nonneg fun v _ ↦ hw v

private lemma CliqueWeights.mass_mono {V : Type u} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {A B : Finset V} (hAB : A ⊆ B) :
    CliqueWeights.mass w A ≤ CliqueWeights.mass w B := Finset.sum_le_sum_of_subset_of_nonneg hAB (fun v _ _ ↦ hw v)

private lemma CliqueWeights.crossMass_symm {V : Type u} (G : SimpleGraph V) (w : V → ℝ) (A B : Finset V) :
    CliqueWeights.crossMass G w A B = CliqueWeights.crossMass G w B A := by
  classical
  unfold CliqueWeights.crossMass
  rw [Finset.sum_comm]
  simp_rw [G.adj_comm, mul_comm]

private lemma CliqueWeights.crossMass_nonneg {V : Type u} (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (A B : Finset V) : 0 ≤ CliqueWeights.crossMass G w A B := by
  classical
  exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
    split_ifs
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl

private lemma CliqueWeights.crossMass_le_product {V : Type u} (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (A B : Finset V) : CliqueWeights.crossMass G w A B ≤ CliqueWeights.mass w A * CliqueWeights.mass w B := by
  classical
  unfold CliqueWeights.crossMass CliqueWeights.mass
  rw [Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw u) (hw v)

private lemma CliqueWeights.crossMass_factor {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (A B : Finset V) :
    CliqueWeights.crossMass G w A B = ∑ u ∈ A, w u * CliqueWeights.mass w (B ∩ CliqueWeights.neighbors G u) := by
  classical
  unfold CliqueWeights.crossMass CliqueWeights.mass
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.filter_mem_eq_inter]
  simp only [Finset.sum_filter, CliqueWeights.mem_neighbors, Finset.mul_sum, mul_ite, MulZeroClass.mul_zero]

private lemma CliqueWeights.commonMass_comm {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (u v : V) :
    CliqueWeights.commonMass G w u v = CliqueWeights.commonMass G w v u := by
  classical
  simp [CliqueWeights.mem_neighbors, CliqueWeights.commonMass, Finset.inter_comm]

private lemma CliqueWeights.commonMass_nonneg {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u v : V) :
    0 ≤ CliqueWeights.commonMass G w u v := CliqueWeights.mass_nonneg hw _

private lemma CliqueWeights.neighborMass_nonneg {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u : V) :
    0 ≤ CliqueWeights.neighborMass G w u := CliqueWeights.mass_nonneg hw _

private lemma CliqueWeights.commonMass_le_neighborMass {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (u v : V) : CliqueWeights.commonMass G w u v ≤ CliqueWeights.neighborMass G w u := by
  classical
  exact CliqueWeights.mass_mono hw Finset.inter_subset_left

private lemma CliqueWeights.edgeMass_nonneg {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ CliqueWeights.edgeMass G w := div_nonneg (CliqueWeights.crossMass_nonneg G hw _ _) (by norm_num)

private lemma CliqueWeights.triangleAt_nonneg {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u : V) :
    0 ≤ CliqueWeights.triangleAt G w u :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (hw v) (CliqueWeights.commonMass_nonneg G hw u v)

private lemma CliqueWeights.triangleMass_nonneg {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ CliqueWeights.triangleMass G w := div_nonneg
      (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw u) (CliqueWeights.triangleAt_nonneg G hw u)) (by norm_num)

private lemma CliqueWeights.edgeMass_eq_sum {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    2 * CliqueWeights.edgeMass G w = ∑ u, w u * CliqueWeights.neighborMass G w u := by
  classical
  rw [CliqueWeights.edgeMass, CliqueWeights.crossMass_factor]
  simp only [Finset.univ_inter, CliqueWeights.neighborMass]
  ring

private lemma CliqueWeights.triangleMass_eq_sum {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    6 * CliqueWeights.triangleMass G w = ∑ u, w u * CliqueWeights.triangleAt G w u := by
  unfold CliqueWeights.triangleMass
  ring

private lemma CliqueWeights.triangleAt_le {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {L : ℝ} (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ L) (u : V) :
    CliqueWeights.triangleAt G w u ≤ L * CliqueWeights.neighborMass G w u := by
  calc
    _ ≤ ∑ v ∈ CliqueWeights.neighbors G u, w v * L := Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left ((CliqueWeights.commonMass_le_neighborMass G hw u v).trans (hL u)) (hw v)
    _ = _ := by rw [← Finset.sum_mul]; exact mul_comm _ _

private lemma CliqueWeights.triangleMass_le_of_neighborMass {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {L : ℝ} (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ L) :
    CliqueWeights.triangleMass G w ≤ L / 3 * CliqueWeights.edgeMass G w := by
  have h : 6 * CliqueWeights.triangleMass G w ≤ L * (2 * CliqueWeights.edgeMass G w) := by
    rw [CliqueWeights.triangleMass_eq_sum, CliqueWeights.edgeMass_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦ by
      have := mul_le_mul_of_nonneg_left (CliqueWeights.triangleAt_le G hw hL u) (hw u)
      nlinarith
  linarith

private lemma CliqueWeights.neighborMass_ge_of_commonMass {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {τ : ℝ} (hc : ∀ u v, G.Adj u v → τ ≤ CliqueWeights.commonMass G w u v)
    {u : V} (hu : (CliqueWeights.neighbors G u).Nonempty) : τ ≤ CliqueWeights.neighborMass G w u := by
  rcases hu with ⟨v, hv⟩
  exact (hc u v (CliqueWeights.mem_neighbors G u v |>.1 hv)).trans (CliqueWeights.commonMass_le_neighborMass G hw u v)

private lemma CliqueWeights.triangleAt_ge_of_commonMass {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {τ : ℝ} (hc : ∀ u v, G.Adj u v → τ ≤ CliqueWeights.commonMass G w u v)
    (u : V) : τ * CliqueWeights.neighborMass G w u ≤ CliqueWeights.triangleAt G w u := by
  calc
    _ = ∑ v ∈ CliqueWeights.neighbors G u, w v * τ := by rw [← Finset.sum_mul]; exact mul_comm _ _
    _ ≤ _ := Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
      (hc u v (CliqueWeights.mem_neighbors G u v |>.1 hv)) (hw v)

private lemma CliqueWeights.commonMass_eq_sum {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (u v : V) :
    CliqueWeights.commonMass G w u v = ∑ z ∈ CliqueWeights.neighbors G u, if G.Adj v z then w z else 0 := by
  classical
  unfold CliqueWeights.commonMass CliqueWeights.mass
  rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  simp only [CliqueWeights.mem_neighbors]

private lemma CliqueWeights.crossMass_all_right {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) :
    CliqueWeights.crossMass G w A Finset.univ = ∑ u ∈ A, w u * CliqueWeights.neighborMass G w u := by
  classical
  rw [CliqueWeights.crossMass_factor]
  simp [CliqueWeights.mem_neighbors, CliqueWeights.neighborMass]

private lemma CliqueWeights.crossMass_all_left {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) :
    CliqueWeights.crossMass G w Finset.univ A = ∑ u ∈ A, w u * CliqueWeights.neighborMass G w u := by
  rw [CliqueWeights.crossMass_symm, CliqueWeights.crossMass_all_right]

private lemma CliqueWeights.crossMass_neighbors {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (A : Finset V) (v : V) :
    CliqueWeights.crossMass G w A (CliqueWeights.neighbors G v) = ∑ u ∈ A, w u * CliqueWeights.commonMass G w u v := by
  rw [CliqueWeights.crossMass_factor]
  simp only [CliqueWeights.commonMass, Finset.inter_comm]

private noncomputable def CliqueWeights.edgeForm {V : Type u} [Fintype V] (G : SimpleGraph V) (a b : V → ℝ) : ℝ :=
  ∑ u, ∑ v, if G.Adj u v then a u * b v else 0

private lemma CliqueWeights.edgeForm_self {V : Type u} [Fintype V] (G : SimpleGraph V) (a : V → ℝ) : CliqueWeights.edgeForm G a a = 2 * CliqueWeights.edgeMass G a := by
  simp only [CliqueWeights.edgeForm,CliqueWeights.edgeMass,CliqueWeights.crossMass]
  ring

private lemma CliqueWeights.edgeForm_symm {V : Type u} [Fintype V] (G : SimpleGraph V) (a b : V → ℝ) : CliqueWeights.edgeForm G a b = CliqueWeights.edgeForm G b a := by
  unfold CliqueWeights.edgeForm
  rw [Finset.sum_comm]
  simp_rw [G.adj_comm,mul_comm]

private lemma CliqueWeights.edgeForm_add_left {V : Type u} [Fintype V] (G : SimpleGraph V) (a b c : V → ℝ) :
    CliqueWeights.edgeForm G (a+b) c = CliqueWeights.edgeForm G a c + CliqueWeights.edgeForm G b c := by
  unfold CliqueWeights.edgeForm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp [Pi.add_apply,add_mul]

private lemma CliqueWeights.edgeForm_add_right {V : Type u} [Fintype V] (G : SimpleGraph V) (a b c : V → ℝ) :
    CliqueWeights.edgeForm G a (b+c) = CliqueWeights.edgeForm G a b + CliqueWeights.edgeForm G a c := by
  rw [CliqueWeights.edgeForm_symm,CliqueWeights.edgeForm_add_left,CliqueWeights.edgeForm_symm _ b,CliqueWeights.edgeForm_symm _ c]

private lemma CliqueWeights.edgeForm_neighbor {V : Type u} [Fintype V] (G : SimpleGraph V) (a b : V → ℝ) :
    CliqueWeights.edgeForm G a b = ∑ u, a u * CliqueWeights.neighborMass G b u := by
  simp only [CliqueWeights.edgeForm,CliqueWeights.neighborMass,CliqueWeights.mass,CliqueWeights.neighbors,Finset.sum_filter,Finset.mul_sum,mul_ite,MulZeroClass.mul_zero]

private lemma CliqueWeights.edgeMass_add {V : Type u} [Fintype V] (G : SimpleGraph V) (a b : V → ℝ) :
    CliqueWeights.edgeMass G (a+b) = CliqueWeights.edgeMass G a + CliqueWeights.edgeMass G b + CliqueWeights.edgeForm G a b := by
  have h := CliqueWeights.edgeForm_self G (a+b)
  rw [CliqueWeights.edgeForm_add_left,CliqueWeights.edgeForm_add_right,CliqueWeights.edgeForm_add_right,CliqueWeights.edgeForm_self,CliqueWeights.edgeForm_self,
    CliqueWeights.edgeForm_symm G b a] at h
  linarith

private lemma CliqueWeights.edgeForm_mono {V : Type u} [Fintype V] (G : SimpleGraph V) {a b c d : V → ℝ}
    (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v) (hac : ∀ v, a v ≤ c v) (hbd : ∀ v, b v ≤ d v) :
    CliqueWeights.edgeForm G a b ≤ CliqueWeights.edgeForm G c d := by
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  split_ifs
  · exact mul_le_mul (hac u) (hbd v) (hb v) ((ha u).trans (hac u))
  · rfl

private lemma CliqueWeights.edgeMass_mono_weight {V : Type u} [Fintype V] (G : SimpleGraph V) {w q : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hwq : ∀ v, w v ≤ q v) : CliqueWeights.edgeMass G w ≤ CliqueWeights.edgeMass G q := by
  have h := CliqueWeights.edgeForm_mono G hw hw hwq hwq
  rw [CliqueWeights.edgeForm_self,CliqueWeights.edgeForm_self] at h
  linarith

private noncomputable def CliqueWeights.spike {V : Type u} [DecidableEq V] (v : V) (t : ℝ) : V → ℝ := fun u ↦ if u = v then t else 0

private lemma CliqueWeights.edgeForm_spike {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (v : V) (t : ℝ) :
    CliqueWeights.edgeForm G (CliqueWeights.spike v t) w = t * CliqueWeights.neighborMass G w v := by
  rw [CliqueWeights.edgeForm_neighbor]
  simp [CliqueWeights.spike,ite_mul]

private lemma CliqueWeights.edgeMass_spike {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) (t : ℝ) :
    CliqueWeights.edgeMass G (CliqueWeights.spike v t) = 0 := by
  have h := CliqueWeights.edgeForm_self G (CliqueWeights.spike v t)
  rw [CliqueWeights.edgeForm_spike] at h
  have hn : CliqueWeights.neighborMass G (CliqueWeights.spike v t) v = 0 := by
    simp [CliqueWeights.neighborMass,CliqueWeights.mass,CliqueWeights.neighbors,CliqueWeights.spike]
  rw [hn] at h
  linarith

private lemma CliqueWeights.update_eq_add_spike {V : Type u} [DecidableEq V] (w : V → ℝ) (v : V) (t : ℝ) :
    Function.update w v t = w + CliqueWeights.spike v (t-w v) := by
  funext u
  by_cases h : u = v <;> simp [Function.update,CliqueWeights.spike,h]

private lemma CliqueWeights.edgeMass_update {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (v : V) (t : ℝ) :
    CliqueWeights.edgeMass G (Function.update w v t) = CliqueWeights.edgeMass G w + (t-w v)*CliqueWeights.neighborMass G w v := by
  rw [CliqueWeights.update_eq_add_spike,CliqueWeights.edgeMass_add,CliqueWeights.edgeMass_spike,CliqueWeights.edgeForm_symm,CliqueWeights.edgeForm_spike]
  ring

private noncomputable def CliqueWeights.vertexPotential (t : ℝ) : ℝ := t * (1-Real.log t)

private noncomputable def CliqueWeights.potential {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  ∑ v, CliqueWeights.vertexPotential (w v) - CliqueWeights.edgeMass G w

private noncomputable def CliqueWeights.IsOptimizer {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ q : V → ℝ, (∀ v, 0 ≤ q v) → CliqueWeights.potential G q ≤ CliqueWeights.potential G w

private lemma CliqueWeights.continuous_vertexPotential : Continuous CliqueWeights.vertexPotential := by
  have h := continuous_id.sub Real.continuous_mul_log
  convert h using 1
  ext x
  simp [CliqueWeights.vertexPotential]
  ring

private lemma CliqueWeights.continuous_edgeMass {V : Type u} [Fintype V] (G : SimpleGraph V) : Continuous (CliqueWeights.edgeMass G) := by
  classical
  unfold CliqueWeights.edgeMass CliqueWeights.crossMass
  apply Continuous.div_const
  apply continuous_finsetSum
  intro u _
  apply continuous_finsetSum
  intro v _
  split_ifs <;> fun_prop

private lemma CliqueWeights.continuous_potential {V : Type u} [Fintype V] (G : SimpleGraph V) : Continuous (CliqueWeights.potential G) := by
  unfold CliqueWeights.potential
  apply Continuous.sub _ (CliqueWeights.continuous_edgeMass G)
  exact continuous_finsetSum _ fun v _ ↦ CliqueWeights.continuous_vertexPotential.comp (continuous_apply v)

private lemma CliqueWeights.vertexPotential_le_one {t : ℝ} (ht : 0 ≤ t) : CliqueWeights.vertexPotential t ≤ 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · norm_num [CliqueWeights.vertexPotential]
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht) ht.le
  rw [mul_sub,mul_inv_cancel₀ ht.ne'] at h
  unfold CliqueWeights.vertexPotential
  nlinarith

private lemma CliqueWeights.potential_clamp {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    CliqueWeights.potential G w ≤ CliqueWeights.potential G (fun v ↦ Min.min (w v) 1) := by
  have hv (v : V) : CliqueWeights.vertexPotential (w v) ≤ CliqueWeights.vertexPotential (Min.min (w v) 1) := by
    by_cases h : w v ≤ 1
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      simpa [CliqueWeights.vertexPotential] using CliqueWeights.vertexPotential_le_one (hw v)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ hv v)
  have he := CliqueWeights.edgeMass_mono_weight G (fun v ↦ le_min (hw v) zero_le_one) (fun v ↦ min_le_left (w v) 1)
  unfold CliqueWeights.potential
  linarith

private lemma CliqueWeights.exists_optimizer {V : Type u} [Fintype V] (G : SimpleGraph V) : ∃ w : V → ℝ, CliqueWeights.IsOptimizer G w := by
  let S : Set (V → ℝ) := Set.Icc 0 1
  have hS : IsCompact S := CompactIccSpace.isCompact_Icc
  have hne : S.Nonempty := ⟨0,by simp [S]⟩
  obtain ⟨w,hw,hmax⟩ := hS.exists_isMaxOn hne (CliqueWeights.continuous_potential G).continuousOn
  refine ⟨w,hw.1,?_⟩
  intro q hq
  apply (CliqueWeights.potential_clamp G hq).trans
  apply hmax
  exact ⟨fun v ↦ le_min (hq v) zero_le_one,fun v ↦ min_le_right (q v) 1⟩

private lemma CliqueWeights.potential_update {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (v : V) (t : ℝ) :
    CliqueWeights.potential G (Function.update w v t) - CliqueWeights.potential G w =
      CliqueWeights.vertexPotential t - CliqueWeights.vertexPotential (w v) - (t-w v)*CliqueWeights.neighborMass G w v := by
  have hs : (∑ u, CliqueWeights.vertexPotential (Function.update w v t u)) =
      ∑ u, CliqueWeights.vertexPotential (w u) + (CliqueWeights.vertexPotential t - CliqueWeights.vertexPotential (w v)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp only [Function.update_self]
    have h : (∑ u ∈ Finset.univ.erase v, CliqueWeights.vertexPotential (Function.update w v t u)) =
        ∑ u ∈ Finset.univ.erase v, CliqueWeights.vertexPotential (w u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Function.update_of_ne (by simpa using (Finset.mem_erase.1 hu).1)]
    rw [h]
    ring
  unfold CliqueWeights.potential
  rw [hs,CliqueWeights.edgeMass_update]
  ring

private lemma CliqueWeights.optimizer_stationary {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : CliqueWeights.IsOptimizer G w) (v : V) :
    0 < w v ∧ Real.log (1/w v) = CliqueWeights.neighborMass G w v ∧ w v ≤ 1 := by
  classical
  let N := CliqueWeights.neighborMass G w v
  let a := Real.exp (-N)
  have ha : 0 < a := Real.exp_pos _
  have hN : 0 ≤ N := CliqueWeights.neighborMass_nonneg G hw.1 v
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hloga : Real.log a = -N := Real.log_exp _
  have hmax := hw.2 (Function.update w v a) (fun u ↦ by
    by_cases h : u = v
    · subst u; simpa using ha.le
    · simpa [h] using hw.1 u)
  have heq := CliqueWeights.potential_update G w v a
  have hbound : a ≤ w v * (1-Real.log (w v)-N) := by
    rw [CliqueWeights.vertexPotential,CliqueWeights.vertexPotential,hloga] at heq
    dsimp [N] at *
    nlinarith only [hmax,heq]
  have hwv : 0 < w v := by
    have h0 := hw.1 v
    by_contra hn
    have hz : w v = 0 := le_antisymm (le_of_not_gt hn) h0
    simp only [hz,MulZeroClass.zero_mul] at hbound
    linarith
  have hwa : w v = a := by
    by_contra hn
    have hdiv : a / w v ≠ 1 := by
      intro he
      exact hn ((div_eq_one_iff_eq hwv.ne').1 he).symm
    have hl := Real.log_lt_sub_one_of_pos (div_pos ha hwv) hdiv
    rw [Real.log_div ha.ne' hwv.ne',hloga] at hl
    have hh := mul_lt_mul_of_pos_left hl hwv
    have hid : w v * (a / w v - 1) = a-w v := by field_simp
    rw [hid] at hh
    nlinarith
  refine ⟨hwv,?_,hwa ▸ ha1⟩
  rw [one_div,Real.log_inv,hwa,hloga]
  simp [N]

private lemma CliqueWeights.optimizer_divergence {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : CliqueWeights.IsOptimizer G w)
    (q : V → ℝ) (hq : ∀ v, 0 ≤ q v) :
    0 ≤ CliqueWeights.potential G w - CliqueWeights.potential G q ∧
      CliqueWeights.potential G w - CliqueWeights.potential G q =
        (∑ v, (q v * Real.log (q v / w v) - q v + w v)) + CliqueWeights.edgeMass G (q-w) := by
  refine ⟨sub_nonneg.2 (hw.2 q hq),?_⟩
  have hsum (v : V) : CliqueWeights.vertexPotential (w v) - CliqueWeights.vertexPotential (q v) +
      (q v-w v)*CliqueWeights.neighborMass G w v = q v*Real.log (q v/w v) - q v + w v := by
    obtain ⟨hwv,hstat,_⟩ := CliqueWeights.optimizer_stationary hw v
    rw [one_div,Real.log_inv] at hstat
    rcases (hq v).eq_or_lt with hz | hqv
    · simp [← hz,CliqueWeights.vertexPotential,hstat.symm]
      ring
    · rw [Real.log_div hqv.ne' hwv.ne']
      unfold CliqueWeights.vertexPotential
      rw [← hstat]
      ring
  have he := CliqueWeights.edgeMass_add G (q-w) w
  have hqw : q-w+w = q := sub_add_cancel _ _
  rw [hqw,CliqueWeights.edgeForm_neighbor] at he
  simp only [Pi.sub_apply] at he
  have hs := congrArg (fun f : V → ℝ ↦ ∑ v, f v) (funext hsum)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hs
  unfold CliqueWeights.potential
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith

private lemma CliqueWeights.sum_log_le_log_sum {V : Type u} [Fintype V] {p x : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    (hs : ∑ v, p v = 1) (hx : ∀ v, 0 < x v) :
    (∑ v, p v * Real.log (x v)) ≤ Real.log (∑ v, p v * x v) := by
  simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := p) (p := x) (fun v _ ↦ hp v) hs (fun v _ ↦ hx v)

private lemma CliqueWeights.card_neighbors {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) : (CliqueWeights.neighbors G v).card = G.degree v := by
  classical
  have he : CliqueWeights.neighbors G v = G.neighborFinset v := by ext u; simp [CliqueWeights.mem_neighbors]
  rw [he, G.card_neighborFinset_eq_degree]

private lemma CliqueWeights.sum_neighborMass {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    (∑ v, CliqueWeights.neighborMass G w v) = ∑ v, (G.degree v : ℝ) * w v := by
  classical
  simp only [CliqueWeights.neighborMass, CliqueWeights.mass, CliqueWeights.neighbors, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [G.adj_comm]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← CliqueWeights.card_neighbors G v]
  rfl

private lemma CliqueWeights.optimizer_total_weight {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : CliqueWeights.IsOptimizer G w)
    [Nonempty V] {Δ : ℝ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    (Fintype.card V : ℝ) / Δ ≤ ∑ v, w v := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hwpos (v : V) : 0 < w v := (CliqueWeights.optimizer_stationary hw v).1
  have hW : 0 < ∑ v, w v := Finset.sum_pos (fun v _ ↦ hwpos v) Finset.univ_nonempty
  have hp : (∑ _v : V, (Fintype.card V : ℝ)⁻¹) = 1 := by
    simp [hn.ne']
  have hj := CliqueWeights.sum_log_le_log_sum (fun _v ↦ (inv_pos.2 hn).le) hp hwpos
  simp only [← Finset.mul_sum] at hj
  have he : (∑ v, Real.log (w v)) = -∑ v, CliqueWeights.neighborMass G w v := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have hv := (CliqueWeights.optimizer_stationary hw v).2.1
    rw [one_div, Real.log_inv] at hv
    linarith
  rw [he, CliqueWeights.sum_neighborMass] at hj
  have hd := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ mul_le_mul_of_nonneg_right (hdeg v) (hw.1 v)
  rw [← Finset.mul_sum] at hd
  have hJ : Real.log ((Fintype.card V : ℝ) / (∑ v, w v)) ≤
      Δ * (∑ v, w v) / (Fintype.card V : ℝ) := by
    rw [Real.log_div hn.ne' hW.ne']
    rw [Real.log_mul (inv_ne_zero hn.ne') hW.ne', Real.log_inv] at hj
    have hm := mul_le_mul_of_nonneg_left hd (inv_pos.2 hn).le
    simp only [div_eq_mul_inv] at *
    nlinarith
  have hΔpos : 0 < Δ := by linarith
  have hl : 1 < Real.log Δ := (Real.lt_log_iff_exp_lt hΔpos).2
    (Real.exp_one_lt_three.trans_le hΔ)
  by_contra h
  have hlt : (∑ v, w v) < (Fintype.card V : ℝ) / Δ := lt_of_not_ge h
  have hmul : Δ * (∑ v, w v) < Fintype.card V := by
    nlinarith [(lt_div_iff₀ hΔpos).1 hlt]
  have hlog := Real.log_lt_log hΔpos ((lt_div_iff₀ hW).2 hmul)
  have hfrac : Δ * (∑ v, w v) / (Fintype.card V : ℝ) < 1 :=
    (div_lt_one hn).2 hmul
  linarith

private lemma CliqueWeights.optimizer_edge_bound {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : CliqueWeights.IsOptimizer G w)
    [Nonempty V] {Δ : ℝ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    2 * CliqueWeights.edgeMass G w ≤ Real.log Δ * (∑ v, w v) := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hwpos (v : V) : 0 < w v := (CliqueWeights.optimizer_stationary hw v).1
  have hW : 0 < ∑ v, w v := Finset.sum_pos (fun v _ ↦ hwpos v) Finset.univ_nonempty
  have hp : (∑ v, w v / (∑ u, w u)) = 1 := by rw [← Finset.sum_div, div_self hW.ne']
  have hj := CliqueWeights.sum_log_le_log_sum (fun v ↦ (div_pos (hwpos v) hW).le) hp
    (fun v ↦ one_div_pos.2 (hwpos v))
  have hright : (∑ v, w v / (∑ u, w u) * (1 / w v)) =
      (Fintype.card V : ℝ) / (∑ v, w v) := by
    calc
      _ = ∑ _v : V, 1 / (∑ u, w u) := by
        apply Finset.sum_congr rfl
        intro v _
        field_simp [(hwpos v).ne']
      _ = _ := by simp [div_eq_mul_inv]
  have hleft : (∑ v, w v / (∑ u, w u) * Real.log (1 / w v)) =
      2 * CliqueWeights.edgeMass G w / (∑ v, w v) := by
    rw [← CliqueWeights.edgeForm_self, CliqueWeights.edgeForm_neighbor, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [(CliqueWeights.optimizer_stationary hw v).2.1]
    ring
  rw [hleft, hright] at hj
  have htotal := CliqueWeights.optimizer_total_weight hw hΔ hdeg
  have hΔpos : 0 < Δ := by linarith
  have hm : (Fintype.card V : ℝ) / (∑ v, w v) ≤ Δ := by
    apply (div_le_iff₀ hW).2
    nlinarith [(div_le_iff₀ hΔpos).1 htotal]
  have hh := hj.trans (Real.log_le_log (div_pos hn hW) hm)
  exact (div_le_iff₀ hW).1 hh

private noncomputable abbrev CliqueBound.Lottery.Law (α : Type u) := List (ℝ × α)

private noncomputable def CliqueBound.Lottery.expect {α : Type u} (L : CliqueBound.Lottery.Law α) (f : α → ℝ) : ℝ := (L.map fun z ↦ z.1 * f z.2).sum

private noncomputable def CliqueBound.Lottery.Positive {α : Type u} (L : CliqueBound.Lottery.Law α) : Prop := ∀ z ∈ L, 0 ≤ z.1

private noncomputable def CliqueBound.Lottery.total {α : Type u} (L : CliqueBound.Lottery.Law α) : ℝ := CliqueBound.Lottery.expect L (fun _ ↦ 1)

private noncomputable def CliqueBound.Lottery.IsProb {α : Type u} (L : CliqueBound.Lottery.Law α) : Prop := CliqueBound.Lottery.Positive L ∧ CliqueBound.Lottery.total L = 1

private lemma CliqueBound.Lottery.expect_nil {α : Type u} (f : α → ℝ) : CliqueBound.Lottery.expect [] f = 0 := rfl

private lemma CliqueBound.Lottery.expect_cons {α : Type u} (p : ℝ) (a : α) (L : CliqueBound.Lottery.Law α) (f : α → ℝ) :
    CliqueBound.Lottery.expect ((p,a)::L) f = p*f a + CliqueBound.Lottery.expect L f := rfl

private lemma CliqueBound.Lottery.expect_singleton {α : Type u} (p : ℝ) (a : α) (f : α → ℝ) : CliqueBound.Lottery.expect [(p,a)] f = p*f a := by
  simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect]

private lemma CliqueBound.Lottery.expect_append {α : Type u} (L K : CliqueBound.Lottery.Law α) (f : α → ℝ) : CliqueBound.Lottery.expect (L++K) f = CliqueBound.Lottery.expect L f + CliqueBound.Lottery.expect K f := by
  simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueBound.Lottery.expect]

private lemma CliqueBound.Lottery.expect_add {α : Type u} (L : CliqueBound.Lottery.Law α) (f g : α → ℝ) :
    CliqueBound.Lottery.expect L (fun a ↦ f a + g a) = CliqueBound.Lottery.expect L f + CliqueBound.Lottery.expect L g := by
  induction L with
  | nil => simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton]
  | cons z L ih =>
    rcases z with ⟨p,a⟩
    simp only [CliqueBound.Lottery.expect_cons,ih]
    ring

private lemma CliqueBound.Lottery.expect_mul {α : Type u} (L : CliqueBound.Lottery.Law α) (a : ℝ) (f : α → ℝ) :
    CliqueBound.Lottery.expect L (fun z ↦ a*f z) = a * CliqueBound.Lottery.expect L f := by
  induction L with
  | nil => simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton]
  | cons z L ih =>
    rcases z with ⟨p,a⟩
    simp only [CliqueBound.Lottery.expect_cons,ih]
    ring

private lemma CliqueBound.Lottery.expect_const {α : Type u} (L : CliqueBound.Lottery.Law α) (a : ℝ) : CliqueBound.Lottery.expect L (fun _ ↦ a) = a * CliqueBound.Lottery.total L := by
  simpa only [mul_one,CliqueBound.Lottery.total] using CliqueBound.Lottery.expect_mul L a (fun _ ↦ 1)

private lemma CliqueBound.Lottery.expect_mono {α : Type u} {L : CliqueBound.Lottery.Law α} (hL : CliqueBound.Lottery.Positive L) {f g : α → ℝ}
    (h : ∀ z ∈ L, f z.2 ≤ g z.2) : CliqueBound.Lottery.expect L f ≤ CliqueBound.Lottery.expect L g := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h z (by simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton])) (hL z (by simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton])))
      (ih (fun t ht ↦ hL t (by simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, ht])) (fun t ht ↦ h t (by simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, ht])))

private lemma CliqueBound.Lottery.expect_sum {α : Type u} {I : Type*} (L : CliqueBound.Lottery.Law α) (s : Finset I) (f : I → α → ℝ) :
    CliqueBound.Lottery.expect L (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, CliqueBound.Lottery.expect L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueBound.Lottery.expect_const]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,CliqueBound.Lottery.expect_add,ih]

private noncomputable def CliqueBound.Lottery.transform {α : Type u} {β : Type u} (p : ℝ) (f : α → β) (L : CliqueBound.Lottery.Law α) : CliqueBound.Lottery.Law β := L.map (fun z ↦ (p*z.1,f z.2))

private lemma CliqueBound.Lottery.expect_transform {α : Type u} {β : Type u} (p : ℝ) (f : α → β) (L : CliqueBound.Lottery.Law α) (g : β → ℝ) :
    CliqueBound.Lottery.expect (CliqueBound.Lottery.transform p f L) g = p * CliqueBound.Lottery.expect L (g ∘ f) := by
  induction L with
  | nil => simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueBound.Lottery.transform]
  | cons z L ih =>
    rcases z with ⟨q,a⟩
    simp only [CliqueBound.Lottery.transform,List.map_cons,CliqueBound.Lottery.expect_cons,Function.comp_apply] at *
    rw [ih]
    ring

private lemma CliqueBound.Lottery.total_transform {α : Type u} {β : Type u} (p : ℝ) (f : α → β) (L : CliqueBound.Lottery.Law α) :
    CliqueBound.Lottery.total (CliqueBound.Lottery.transform p f L) = p * CliqueBound.Lottery.total L := CliqueBound.Lottery.expect_transform _ _ _ _

private lemma CliqueBound.Lottery.positive_transform {α : Type u} {β : Type u} {p : ℝ} (hp : 0 ≤ p) (f : α → β) {L : CliqueBound.Lottery.Law α} (hL : CliqueBound.Lottery.Positive L) :
    CliqueBound.Lottery.Positive (CliqueBound.Lottery.transform p f L) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hz
  exact mul_nonneg hp (hL y hy)

private lemma CliqueBound.Lottery.positive_append {α : Type u} {L K : CliqueBound.Lottery.Law α} (hL : CliqueBound.Lottery.Positive L) (hK : CliqueBound.Lottery.Positive K) : CliqueBound.Lottery.Positive (L++K) := by
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · exact hL z hz
  · exact hK z hz

private noncomputable def CliqueWeights.restrict {V : Type u} (A : Finset V) (w : V → ℝ) : V → ℝ := fun v ↦ if v ∈ A then w v else 0

private lemma CliqueWeights.edgeMass_smul {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (a : ℝ) :
    CliqueWeights.edgeMass G (fun v ↦ a*w v) = a^2 * CliqueWeights.edgeMass G w := by
  have h : CliqueWeights.edgeForm G (fun v ↦ a*w v) (fun v ↦ a*w v) = a^2*CliqueWeights.edgeForm G w w := by
    unfold CliqueWeights.edgeForm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> ring
  rw [CliqueWeights.edgeForm_self,CliqueWeights.edgeForm_self] at h
  linarith

private lemma CliqueWeights.edgeMass_restrict {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) :
    CliqueWeights.edgeMass G (CliqueWeights.restrict A w) = CliqueWeights.crossMass G w A A / 2 := by
  classical
  unfold CliqueWeights.edgeMass CliqueWeights.crossMass CliqueWeights.restrict
  congr 1
  calc
    _ = ∑ u, ∑ v, if u ∈ A ∧ v ∈ A then (if G.Adj u v then w u*w v else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu,hv]
    _ = _ := by
      simp only [ite_and]
      simp_rw [Finset.sum_ite_irrel]
      simp only [Finset.sum_const_zero]
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.sum_filter]
      simp

private lemma CliqueWeights.crossMass_restrict {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) :
    CliqueWeights.crossMass G w A A = ∑ v ∈ A, w v * CliqueWeights.mass w (A ∩ CliqueWeights.neighbors G v) := CliqueWeights.crossMass_factor G w A A

private lemma CliqueWeights.edgeMass_restrict_le {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (A : Finset V) {t : ℝ} (hA : ∀ v ∈ A, CliqueWeights.mass w (A ∩ CliqueWeights.neighbors G v) ≤ t) :
    CliqueWeights.edgeMass G (CliqueWeights.restrict A w) ≤ t * CliqueWeights.mass w A / 2 := by
  rw [CliqueWeights.edgeMass_restrict,CliqueWeights.crossMass_restrict]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ v ∈ A, w v*t := Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hA v hv) (hw v)
    _ = _ := by rw [← Finset.sum_mul]; exact mul_comm _ _

private noncomputable def CliqueWeights.BoundedOn {V : Type u} (L : CliqueBound.Lottery.Law (V → ℝ)) (A : Finset V) (b : ℝ) : Prop :=
  ∀ z ∈ L, (∀ v, 0 ≤ z.2 v ∧ z.2 v ≤ b) ∧ (∀ v, v ∉ A → z.2 v = 0)

private noncomputable def CliqueWeights.expectedEdges {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (L : CliqueBound.Lottery.Law (V → ℝ)) : ℝ :=
  CliqueBound.Lottery.expect L (fun m ↦ CliqueWeights.edgeMass G (fun v ↦ w v*m v))

private lemma CliqueWeights.expectedEdges_transform {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (L : CliqueBound.Lottery.Law (V → ℝ)) (p k : ℝ) :
    CliqueWeights.expectedEdges G w (CliqueBound.Lottery.transform p (fun m v ↦ k*m v) L) = p*k^2*CliqueWeights.expectedEdges G w L := by
  unfold CliqueWeights.expectedEdges
  rw [CliqueBound.Lottery.expect_transform]
  have he (m : V → ℝ) : CliqueWeights.edgeMass G (fun v ↦ w v*(k*m v)) = k^2*CliqueWeights.edgeMass G (fun v ↦ w v*m v) := by
    convert CliqueWeights.edgeMass_smul G (fun v ↦ w v*m v) k using 2
    ext v
    ring
  change p * CliqueBound.Lottery.expect L (fun m ↦ CliqueWeights.edgeMass G (fun v ↦ w v*(k*m v))) = _
  simp_rw [he]
  rw [CliqueBound.Lottery.expect_mul]
  ring

private lemma CliqueWeights.mean_transform {V : Type u} (L : CliqueBound.Lottery.Law (V → ℝ)) (p k : ℝ) (v : V) :
    CliqueBound.Lottery.expect (CliqueBound.Lottery.transform p (fun m v ↦ k*m v) L) (fun m ↦ m v) = p*k*CliqueBound.Lottery.expect L (fun m ↦ m v) := by
  rw [CliqueBound.Lottery.expect_transform]
  change p * CliqueBound.Lottery.expect L (fun m ↦ k*m v) = _
  rw [CliqueBound.Lottery.expect_mul]
  ring

private lemma CliqueWeights.bounded_transform {V : Type u} {L : CliqueBound.Lottery.Law (V → ℝ)} {A : Finset V} {b B k : ℝ}
    (hL : CliqueWeights.BoundedOn L A b) (hk : 0 ≤ k) (hkb : k*b ≤ B) (p : ℝ) :
    CliqueWeights.BoundedOn (CliqueBound.Lottery.transform p (fun m v ↦ k*m v) L) A B := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hz
  obtain ⟨hby,hsy⟩ := hL y hy
  exact ⟨fun v ↦ ⟨mul_nonneg hk (hby v).1,(mul_le_mul_of_nonneg_left (hby v).2 hk).trans hkb⟩,
    fun v hv ↦ by simp [hsy v hv]⟩

private lemma CliqueWeights.bounded_append {V : Type u} {L K : CliqueBound.Lottery.Law (V → ℝ)} {A B S : Finset V} {b : ℝ}
    (hL : CliqueWeights.BoundedOn L A b) (hK : CliqueWeights.BoundedOn K B b) (hA : A ⊆ S) (hB : B ⊆ S) :
    CliqueWeights.BoundedOn (L++K) S b := by
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · exact ⟨(hL z hz).1,fun v hv ↦ (hL z hz).2 v (fun h ↦ hv (hA h))⟩
  · exact ⟨(hK z hz).1,fun v hv ↦ (hK z hz).2 v (fun h ↦ hv (hB h))⟩

private lemma CliqueWeights.normalize_subprob {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) {L : CliqueBound.Lottery.Law (V → ℝ)}
    (hL : CliqueBound.Lottery.Positive L) (hsum : CliqueBound.Lottery.total L ≤ 1) {A : Finset V} {b : ℝ} (hb : 0 ≤ b)
    (hbL : CliqueWeights.BoundedOn L A b) :
    ∃ K : CliqueBound.Lottery.Law (V → ℝ), CliqueBound.Lottery.IsProb K ∧ CliqueWeights.BoundedOn K A b ∧
      (∀ v, CliqueBound.Lottery.expect K (fun m ↦ m v) = CliqueBound.Lottery.expect L (fun m ↦ m v)) ∧
      CliqueWeights.expectedEdges G w K = CliqueWeights.expectedEdges G w L := by
  let K : CliqueBound.Lottery.Law (V → ℝ) := (1-CliqueBound.Lottery.total L,0)::L
  refine ⟨K,⟨?_,?_⟩,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact sub_nonneg.2 hsum
    · exact hL z hz
  · simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, K,CliqueBound.Lottery.total,CliqueBound.Lottery.expect_cons]
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨fun _ ↦ ⟨le_rfl,hb⟩,fun _ _ ↦ rfl⟩
    · exact hbL z hz
  · intro v
    simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, K]
  · simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, K,CliqueWeights.expectedEdges,CliqueWeights.edgeMass,CliqueWeights.crossMass]

private noncomputable def CliqueWeights.closedNeighbors {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Insert.insert v (CliqueWeights.neighbors G v)

private lemma CliqueWeights.mem_closedNeighbors {V : Type u} [Fintype V] (G : SimpleGraph V) (u v : V) :
    u ∈ CliqueWeights.closedNeighbors G v ↔ u = v ∨ G.Adj v u := by
  classical
  simp [CliqueWeights.mem_neighbors, CliqueWeights.closedNeighbors]

private lemma CliqueWeights.mass_closedNeighbors {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (v : V) :
    CliqueWeights.mass w (CliqueWeights.closedNeighbors G v) = w v + CliqueWeights.neighborMass G w v := by
  classical
  exact Finset.sum_insert (by simp [CliqueWeights.mem_closedNeighbors, CliqueWeights.mem_neighbors])

private lemma CliqueWeights.edgeMass_closedNeighbors {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (v : V) :
    CliqueWeights.edgeMass G (CliqueWeights.restrict (CliqueWeights.closedNeighbors G v) w) =
      w v * CliqueWeights.neighborMass G w v + CliqueWeights.triangleAt G w v / 2 := by
  classical
  have hv : v ∉ CliqueWeights.neighbors G v := by simp [CliqueWeights.mem_closedNeighbors, CliqueWeights.mem_neighbors]
  have hs : (∑ u ∈ CliqueWeights.neighbors G v, if G.Adj v u then w v * w u else 0) =
      w v * CliqueWeights.neighborMass G w v := by
    rw [CliqueWeights.neighborMass, CliqueWeights.mass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    simp [CliqueWeights.mem_closedNeighbors, CliqueWeights.mem_neighbors, (CliqueWeights.mem_neighbors G v u).1 hu]
  have hs' : (∑ u ∈ CliqueWeights.neighbors G v, if G.Adj u v then w u * w v else 0) =
      w v * CliqueWeights.neighborMass G w v := by
    simp_rw [G.adj_comm, mul_comm]
    exact hs
  have ht : CliqueWeights.crossMass G w (CliqueWeights.neighbors G v) (CliqueWeights.neighbors G v) = CliqueWeights.triangleAt G w v := by
    simpa [CliqueWeights.mem_closedNeighbors, CliqueWeights.mem_neighbors, CliqueWeights.triangleAt, CliqueWeights.commonMass, Finset.inter_comm] using CliqueWeights.crossMass_neighbors G w (CliqueWeights.neighbors G v) v
  rw [CliqueWeights.edgeMass_restrict]
  have he : CliqueWeights.crossMass G w (CliqueWeights.closedNeighbors G v) (CliqueWeights.closedNeighbors G v) =
      2 * (w v * CliqueWeights.neighborMass G w v) + CliqueWeights.triangleAt G w v := by
    simp only [CliqueWeights.closedNeighbors, CliqueWeights.crossMass, Finset.sum_insert hv, G.irrefl, ite_false, zero_add,
      Finset.sum_add_distrib]
    rw [hs,hs']
    change _ + (_ + CliqueWeights.crossMass G w (CliqueWeights.neighbors G v) (CliqueWeights.neighbors G v)) = _
    rw [ht]
    ring
  rw [he]
  ring

private lemma CliqueWeights.optimizer_deletion_cost {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (hw : CliqueWeights.IsOptimizer G w) (A : Finset V) :
    CliqueWeights.potential G w - CliqueWeights.potential G (CliqueWeights.restrict Aᶜ w) =
      CliqueWeights.mass w A + CliqueWeights.edgeMass G (CliqueWeights.restrict A w) := by
  classical
  have hq : ∀ v, 0 ≤ CliqueWeights.restrict Aᶜ w v := by
    intro v
    simp only [CliqueWeights.restrict]
    split_ifs
    · exact hw.1 v
    · rfl
  rw [(CliqueWeights.optimizer_divergence hw _ hq).2]
  have hsum : (∑ v, (CliqueWeights.restrict Aᶜ w v * Real.log (CliqueWeights.restrict Aᶜ w v / w v) -
      CliqueWeights.restrict Aᶜ w v + w v)) = CliqueWeights.mass w A := by
    calc
      _ = ∑ v, if v ∈ A then w v else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ∈ A
        · simp [CliqueWeights.restrict,hv]
        · simp [CliqueWeights.restrict,hv, (CliqueWeights.optimizer_stationary hw v).1.ne']
      _ = CliqueWeights.mass w A := by simp [CliqueWeights.mass]
  have hdiff : CliqueWeights.restrict Aᶜ w - w = (-1 : ℝ) • CliqueWeights.restrict A w := by
    ext v
    by_cases hv : v ∈ A <;> simp [CliqueWeights.restrict,hv]
  rw [hsum, hdiff]
  have he := CliqueWeights.edgeMass_smul G (CliqueWeights.restrict A w) (-1)
  simpa only [Pi.smul_def,smul_eq_mul,neg_one_sq,one_mul] using congrArg (CliqueWeights.mass w A + ·) he

private lemma CliqueWeights.potential_induce {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) :
    CliqueWeights.potential (G.induce (A : Set V)) (fun v ↦ w v) = CliqueWeights.potential G (CliqueWeights.restrict A w) := by
  classical
  have he : CliqueWeights.edgeMass (G.induce (A : Set V)) (fun v ↦ w v) = CliqueWeights.edgeMass G (CliqueWeights.restrict A w) := by
    rw [CliqueWeights.edgeMass_restrict,CliqueWeights.edgeMass,CliqueWeights.crossMass]
    congr 1
    simp only [SimpleGraph.induce_adj]
    rw [← Finset.sum_subtype A (by simp)
      (fun u ↦ ∑ v : (A : Set V), if G.Adj u v then w u * w v else 0)]
    unfold CliqueWeights.crossMass
    apply Finset.sum_congr rfl
    intro u hu
    exact (Finset.sum_subtype A (by simp)
      (fun v ↦ if G.Adj u v then w u * w v else 0)).symm
  rw [CliqueWeights.potential, CliqueWeights.potential, he]
  congr 1
  rw [← Finset.sum_subtype A (by simp) (fun v ↦ CliqueWeights.vertexPotential (w v))]
  have hvertex (v : V) : CliqueWeights.vertexPotential (CliqueWeights.restrict A w v) =
      if v ∈ A then CliqueWeights.vertexPotential (w v) else 0 := by
    by_cases hv : v ∈ A <;> simp [CliqueWeights.restrict,hv,CliqueWeights.vertexPotential]
  simp_rw [hvertex]
  simp

private noncomputable def CliqueBound.FiniteEntropy.IsProb {I : Type u} [Fintype I] (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

private noncomputable def CliqueBound.FiniteEntropy.entropy {I : Type u} [Fintype I] (w p : I → ℝ) : ℝ := ∑ i, p i * Real.log (w i / p i)

private noncomputable def CliqueBound.FiniteEntropy.divergence {I : Type u} [Fintype I] (p q : I → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

private noncomputable def CliqueBound.FiniteEntropy.tv {I : Type u} [Fintype I] (p q : I → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

private lemma CliqueBound.FiniteEntropy.relTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) : 0 ≤ p * Real.log (p / q) - p + q := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp, hq]
  have hq' := hs hp
  have h := Real.log_le_sub_one_of_pos (div_pos hq' hp)
  have hl : Real.log (q / p) = -Real.log (p / q) := by
    rw [Real.log_div hq'.ne' hp.ne', Real.log_div hp.ne' hq'.ne']
    ring
  rw [hl] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have hc : p * (q / p - 1) = q - p := by field_simp
  rw [hc] at hm
  linarith

private lemma CliqueBound.FiniteEntropy.sqrt_sub_sq_le_relTerm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ p * Real.log (p / q) - p + q := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp, Real.sq_sqrt hq]
  have hq' := hs hp
  have hsp := Real.sqrt_pos.2 hp
  have hsq := Real.sqrt_pos.2 hq'
  have h := Real.log_le_sub_one_of_pos (div_pos hsq hsp)
  have hl : Real.log (Real.sqrt q / Real.sqrt p) = -(Real.log (p / q)) / 2 := by
    rw [Real.log_div hsq.ne' hsp.ne', Real.log_sqrt hq, Real.log_sqrt hp.le,
      Real.log_div hp.ne' hq'.ne']
    ring
  rw [hl] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * p by positivity)
  have hc : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    calc
      _ = (Real.sqrt p) ^ 2 * (Real.sqrt q / Real.sqrt p) := by rw [Real.sq_sqrt hp.le]
      _ = Real.sqrt p * Real.sqrt q := by field_simp
  have hp2 := Real.sq_sqrt hp.le
  have hq2 := Real.sq_sqrt hq
  nlinarith

private lemma CliqueBound.FiniteEntropy.divergence_nonneg {I : Type u} [Fintype I] {p q : I → ℝ} (hp : CliqueBound.FiniteEntropy.IsProb p) (hq : CliqueBound.FiniteEntropy.IsProb q)
    (hs : ∀ i, 0 < p i → 0 < q i) : 0 ≤ CliqueBound.FiniteEntropy.divergence p q := by
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ CliqueBound.FiniteEntropy.relTerm_nonneg (hp.1 i) (hq.1 i) (hs i)
  simpa [CliqueBound.FiniteEntropy.divergence, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2] using h

private lemma CliqueBound.FiniteEntropy.hellinger_le_divergence {I : Type u} [Fintype I] {p q : I → ℝ} (hp : CliqueBound.FiniteEntropy.IsProb p) (hq : CliqueBound.FiniteEntropy.IsProb q)
    (hs : ∀ i, 0 < p i → 0 < q i) :
    (∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2) ≤ CliqueBound.FiniteEntropy.divergence p q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    CliqueBound.FiniteEntropy.sqrt_sub_sq_le_relTerm (hp.1 i) (hq.1 i) (hs i)
  simpa [CliqueBound.FiniteEntropy.divergence, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2] using h

private lemma CliqueBound.FiniteEntropy.tv_nonneg {I : Type u} [Fintype I] (p q : I → ℝ) : 0 ≤ CliqueBound.FiniteEntropy.tv p q := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

private lemma CliqueBound.FiniteEntropy.tv_sq_le_hellinger {I : Type u} [Fintype I] {p q : I → ℝ} (hp : CliqueBound.FiniteEntropy.IsProb p) (hq : CliqueBound.FiniteEntropy.IsProb q) :
    CliqueBound.FiniteEntropy.tv p q ^ 2 ≤ ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := by
  let f := fun i ↦ |Real.sqrt (p i) - Real.sqrt (q i)|
  let g := fun i ↦ Real.sqrt (p i) + Real.sqrt (q i)
  have hfactor (i : I) : |p i - q i| = f i * g i := by
    have he : p i - q i =
        (Real.sqrt (p i) - Real.sqrt (q i)) *
          (Real.sqrt (p i) + Real.sqrt (q i)) := by
      nlinarith [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)]
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (p i) + Real.sqrt (q i))]
  have hsum : (∑ i, f i ^ 2) + (∑ i, g i ^ 2) = 4 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = (∑ i, (2 * p i + 2 * q i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [f, g]
        rw [sq_abs]
        nlinarith [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)]
      _ = 4 := by norm_num [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]
  have hf0 : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg4 : ∑ i, g i ^ 2 ≤ 4 := by linarith
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hle := mul_le_mul_of_nonneg_left hg4 hf0
  have he : (∑ i, f i ^ 2) = ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := by
    simp [f]
  rw [CliqueBound.FiniteEntropy.tv, show (∑ i, |p i - q i|) = ∑ i, f i * g i from Finset.sum_congr rfl (fun i _ ↦ hfactor i)]
  rw [← he]
  nlinarith

private lemma CliqueBound.FiniteEntropy.entropy_eq_sum {I : Type u} [Fintype I] {w p : I → ℝ} (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i) :
    CliqueBound.FiniteEntropy.entropy w p = ∑ i, (p i * Real.log (w i) - p i * Real.log (p i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  · rw [Real.log_div (hw i).ne' hi.ne', mul_sub]

private lemma CliqueBound.FiniteEntropy.divergence_eq_sum {I : Type u} [Fintype I] {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ i, 0 < p i → 0 < q i) :
    CliqueBound.FiniteEntropy.divergence p q = ∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  · rw [Real.log_div hi.ne' (hs i hi).ne', mul_sub]

private lemma CliqueBound.FiniteEntropy.entropy_ge_neg_log_of_density {I : Type u} [Fintype I] {w p : I → ℝ} (_hw : ∀ i, 0 < w i)
    (hp : CliqueBound.FiniteEntropy.IsProb p) {b : ℝ} (hb : 0 < b) (hden : ∀ i, p i ≤ b * w i) :
    -Real.log b ≤ CliqueBound.FiniteEntropy.entropy w p := by
  have hi (i : I) : p i * (-Real.log b) ≤ p i * Real.log (w i / p i) := by
    rcases (hp.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    apply mul_le_mul_of_nonneg_left _ hi.le
    rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.2 hb)
    apply (le_div_iff₀ hi).2
    calc
      b⁻¹ * p i = p i / b := by ring
      _ ≤ w i := (div_le_iff₀ hb).2 (by simpa [mul_comm] using hden i)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hi i
  simpa [← Finset.sum_mul, hp.2, CliqueBound.FiniteEntropy.entropy] using h

private lemma CliqueBound.FiniteEntropy.tv_comm {I : Type u} [Fintype I] (p q : I → ℝ) : CliqueBound.FiniteEntropy.tv p q = CliqueBound.FiniteEntropy.tv q p := by
  simp only [CliqueBound.FiniteEntropy.tv, abs_sub_comm]

private lemma CliqueBound.FiniteEntropy.tv_triangle {I : Type u} [Fintype I] (p q r : I → ℝ) : CliqueBound.FiniteEntropy.tv p r ≤ CliqueBound.FiniteEntropy.tv p q + CliqueBound.FiniteEntropy.tv q r := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ abs_sub_le (p i) (q i) (r i)
  simpa only [Finset.sum_add_distrib, CliqueBound.FiniteEntropy.tv, ← add_div] using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)

private lemma CliqueBound.FiniteEntropy.weighted_sq_le {I : Type u} [Fintype I] {a f : I → ℝ} (ha : CliqueBound.FiniteEntropy.IsProb a) :
    (∑ i, a i * f i) ^ 2 ≤ ∑ i, a i * (f i) ^ 2 := by
  let m := ∑ i, a i * f i
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    mul_nonneg (ha.1 i) (sq_nonneg (f i - m))
  have he : (∑ i, a i * (f i - m) ^ 2) = (∑ i, a i * (f i) ^ 2) - m ^ 2 := by
    calc
      _ = ∑ i, (a i * (f i) ^ 2 - 2 * (a i * f i) * m + a i * m ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ha.2]
        dsimp [m]
        ring
  rw [he] at h
  dsimp [m] at h
  linarith

private lemma CliqueBound.FiniteEntropy.mix_isProb {I : Type u} [Fintype I] {J : Type v} [Fintype J] {a : J → ℝ} {p : J → I → ℝ} (ha : CliqueBound.FiniteEntropy.IsProb a)
    (hp : ∀ j, CliqueBound.FiniteEntropy.IsProb (p j)) : CliqueBound.FiniteEntropy.IsProb (fun i ↦ ∑ j, a j * p j i) := by
  refine ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha.1 j) ((hp j).1 i), ?_⟩
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun j ↦ (hp j).2, mul_one]
  exact ha.2

private lemma CliqueBound.FiniteEntropy.mix_support {I : Type u} {J : Type v} [Fintype J] {a : J → ℝ} {p : J → I → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hp : ∀ j i, 0 ≤ p j i) {j : J} (hj : 0 < a j) {i : I} (hi : 0 < p j i) :
    0 < ∑ k, a k * p k i := by
  classical
  exact (mul_pos hj hi).trans_le (Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (ha k) (hp k i)) (Finset.mem_univ j))

private lemma CliqueBound.FiniteEntropy.entropy_mix_gap {I : Type u} [Fintype I] {J : Type v} [Fintype J] {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {a : J → ℝ} {p : J → I → ℝ} (ha : CliqueBound.FiniteEntropy.IsProb a) (hp : ∀ j, CliqueBound.FiniteEntropy.IsProb (p j)) :
    CliqueBound.FiniteEntropy.entropy w (fun i ↦ ∑ j, a j * p j i) - ∑ j, a j * CliqueBound.FiniteEntropy.entropy w (p j) =
      ∑ j, a j * CliqueBound.FiniteEntropy.divergence (p j) (fun i ↦ ∑ k, a k * p k i) := by
  let b := fun i ↦ ∑ j, a j * p j i
  have hb := CliqueBound.FiniteEntropy.mix_isProb ha hp
  have hd (j : J) : a j * CliqueBound.FiniteEntropy.divergence (p j) b =
      a j * (∑ i, (p j i * Real.log (p j i) - p j i * Real.log (b i))) := by
    rcases (ha.1 j).eq_or_lt with hj | hj
    · simp [← hj]
    · rw [CliqueBound.FiniteEntropy.divergence_eq_sum (hp j).1
        (fun i hi ↦ CliqueBound.FiniteEntropy.mix_support ha.1 (fun k ↦ (hp k).1) hj hi)]
  change CliqueBound.FiniteEntropy.entropy w b - ∑ j, a j * CliqueBound.FiniteEntropy.entropy w (p j) = ∑ j, a j * CliqueBound.FiniteEntropy.divergence (p j) b
  rw [CliqueBound.FiniteEntropy.entropy_eq_sum hw hb.1]
  simp_rw [CliqueBound.FiniteEntropy.entropy_eq_sum hw (hp _).1, hd, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have he (f : I → ℝ) : (∑ i, b i * f i) = ∑ j, ∑ i, a j * (p j i * f i) := by
    dsimp [b]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [he, he]
  ring

private lemma CliqueBound.FiniteEntropy.average_tv_sq_le_average_divergence {I : Type u} [Fintype I] {J : Type v} [Fintype J] {a : J → ℝ} (ha : CliqueBound.FiniteEntropy.IsProb a)
    {p q : J → I → ℝ} (hp : ∀ j, CliqueBound.FiniteEntropy.IsProb (p j)) (hq : ∀ j, CliqueBound.FiniteEntropy.IsProb (q j))
    (hs : ∀ j, 0 < a j → ∀ i, 0 < p j i → 0 < q j i) :
    (∑ j, a j * CliqueBound.FiniteEntropy.tv (p j) (q j)) ^ 2 ≤ ∑ j, a j * CliqueBound.FiniteEntropy.divergence (p j) (q j) := by
  apply (CliqueBound.FiniteEntropy.weighted_sq_le ha).trans
  apply Finset.sum_le_sum
  intro j _
  rcases (ha.1 j).eq_or_lt with hj | hj
  · simp [← hj]
  apply mul_le_mul_of_nonneg_left _ hj.le
  exact (CliqueBound.FiniteEntropy.tv_sq_le_hellinger (hp j) (hq j)).trans
    (CliqueBound.FiniteEntropy.hellinger_le_divergence (hp j) (hq j) (hs j hj))

private lemma CliqueBound.FiniteEntropy.mul_log_div {p w : ℝ} (hp : 0 ≤ p) (hw : 0 < w) :
    p * Real.log (w / p) = p * Real.log w - p * Real.log p := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp]
  · rw [Real.log_div hw.ne' hp.ne', mul_sub]

private lemma CliqueBound.FiniteEntropy.partial_entropy_le {I : Type u} (s : Finset I) {w p : I → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hp : ∀ i ∈ s, 0 ≤ p i)
    {m : ℝ} (hm : 0 < m) (hwm : ∑ i ∈ s, w i ≤ m) :
    (∑ i ∈ s, p i * Real.log (w i / p i)) ≤
      (∑ i ∈ s, p i) * Real.log (m / (∑ i ∈ s, p i)) := by
  let t := ∑ i ∈ s, p i
  have ht : 0 ≤ t := Finset.sum_nonneg hp
  rcases ht.eq_or_lt with ht | ht
  · have hz : ∀ i ∈ s, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).1 ht.symm
    simp only [show (∑ i ∈ s, p i) = 0 from ht.symm, MulZeroClass.zero_mul]
    apply le_of_eq
    exact Finset.sum_eq_zero (fun i hi ↦ by rw [hz i hi, MulZeroClass.zero_mul])
  have hi (i : I) (his : i ∈ s) :
      p i * Real.log (w i / p i) ≤ p i * Real.log (m / t) - p i + t * w i / m := by
    rcases (hp i his).eq_or_lt with hpi | hpi
    · simp only [← hpi, MulZeroClass.zero_mul, sub_self, zero_add]
      exact (div_pos (mul_pos ht (hw i his)) hm).le
    have hq : 0 < t * w i / m := div_pos (mul_pos ht (hw i his)) hm
    have hr := CliqueBound.FiniteEntropy.relTerm_nonneg hpi.le hq.le (fun _ ↦ hq)
    have hl : Real.log (p i / (t * w i / m)) =
        Real.log (m / t) - Real.log (w i / p i) := by
      rw [Real.log_div hpi.ne' hq.ne',
        Real.log_div (mul_pos ht (hw i his)).ne' hm.ne',
        Real.log_mul ht.ne' (hw i his).ne',
        Real.log_div hm.ne' ht.ne', Real.log_div (hw i his).ne' hpi.ne']
      ring
    rw [hl] at hr
    nlinarith
  have h := Finset.sum_le_sum hi
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum] at h
  have hq : t * (∑ i ∈ s, w i) / m ≤ t := by
    apply (div_le_iff₀ hm).2
    exact mul_le_mul_of_nonneg_left hwm ht.le
  change (∑ i ∈ s, p i * Real.log (w i / p i)) ≤ t * Real.log (m / t)
  change (∑ i ∈ s, p i * Real.log (w i / p i)) ≤
    t * Real.log (m / t) - t + t * (∑ i ∈ s, w i) / m at h
  linarith

private lemma CliqueBound.FiniteEntropy.prob_sum_on {I : Type u} [Fintype I] {p : I → ℝ} (hp : CliqueBound.FiniteEntropy.IsProb p) (D : Finset I)
    (hs : ∀ i, i ∉ D → p i = 0) : ∑ i ∈ D, p i = 1 := by
  rw [← hp.2]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hs i hi)

private lemma CliqueBound.FiniteEntropy.entropy_sum_on {I : Type u} [Fintype I] {w p : I → ℝ} (D : Finset I)
    (hs : ∀ i, i ∉ D → p i = 0) : CliqueBound.FiniteEntropy.entropy w p = ∑ i ∈ D, p i * Real.log (w i / p i) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [hs i hi, MulZeroClass.zero_mul]

private lemma CliqueBound.FiniteEntropy.entropy_supported_le_log {I : Type u} [Fintype I] (D : Finset I) {w p : I → ℝ}
    (hw : ∀ i ∈ D, 0 < w i) (hp : CliqueBound.FiniteEntropy.IsProb p)
    (hs : ∀ i, i ∉ D → p i = 0) {m : ℝ} (hm : 0 < m) (hwm : ∑ i ∈ D, w i ≤ m) :
    CliqueBound.FiniteEntropy.entropy w p ≤ Real.log m := by
  have h := CliqueBound.FiniteEntropy.partial_entropy_le D hw (fun i _ ↦ hp.1 i) hm hwm
  simpa only [CliqueBound.FiniteEntropy.prob_sum_on hp D hs, div_one, one_mul, ← CliqueBound.FiniteEntropy.entropy_sum_on D hs] using h

private lemma CliqueBound.FiniteEntropy.entropy_supported_concentration {I : Type u} [Fintype I] (D s : Finset I) (hsD : s ⊆ D) {w p : I → ℝ}
    (hw : ∀ i ∈ D, 0 < w i) (hp : CliqueBound.FiniteEntropy.IsProb p) (hs : ∀ i, i ∉ D → p i = 0)
    {m M : ℝ} (hm : 1 ≤ m) (hM : 0 < M)
    (hwsmall : ∑ i ∈ s, w i ≤ m) (hwall : ∑ i ∈ D, w i ≤ M) :
    CliqueBound.FiniteEntropy.entropy w p ≤ Real.log 2 + Real.log m + (1 - ∑ i ∈ s, p i) * Real.log M := by
  classical
  let t := ∑ i ∈ s, p i
  let d := ∑ i ∈ D \ s, p i
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ hp.1 i
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ ↦ hp.1 i
  have htd : d + t = 1 := by
    dsimp [t, d]
    rw [Finset.sum_sdiff hsD, CliqueBound.FiniteEntropy.prob_sum_on hp D hs]
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hwc : (∑ i ∈ D \ s, w i) ≤ M := by
    apply le_trans _ hwall
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i hi _ ↦ (hw i hi).le)
  have ha := CliqueBound.FiniteEntropy.partial_entropy_le s (fun i hi ↦ hw i (hsD hi)) (fun i _ ↦ hp.1 i) hm0 hwsmall
  have hc := CliqueBound.FiniteEntropy.partial_entropy_le (D \ s) (fun i hi ↦ hw i (Finset.mem_sdiff.1 hi).1)
    (fun i _ ↦ hp.1 i) hM hwc
  have he : CliqueBound.FiniteEntropy.entropy w p ≤ d * Real.log (M / d) + t * Real.log (m / t) := by
    rw [CliqueBound.FiniteEntropy.entropy_sum_on D hs, ← Finset.sum_sdiff hsD]
    exact add_le_add hc ha
  rw [CliqueBound.FiniteEntropy.mul_log_div hd hM, CliqueBound.FiniteEntropy.mul_log_div ht hm0] at he
  have hbin : -t * Real.log t - d * Real.log d ≤ Real.log 2 := by
    have hb := Real.binEntropy_le_log_two (p := t)
    have hd' : d = 1 - t := by linarith
    rw [hd']
    simpa [Real.binEntropy, Real.log_inv] using hb
  have hl := Real.log_nonneg hm
  have ht1 : t ≤ 1 := by linarith
  have hmterm : t * Real.log m ≤ Real.log m := by nlinarith
  change CliqueBound.FiniteEntropy.entropy w p ≤ Real.log 2 + Real.log m + (1 - t) * Real.log M
  have hd' : 1 - t = d := by linarith
  rw [hd']
  linarith

private lemma CliqueBound.FiniteEntropy.entropy_tail_term {p w x a : ℝ} (hp : 0 ≤ p) (hw : 0 < w)
    (hx : 0 < x) (hd : p ≤ x * w) :
    (a + Real.log x) * (if p < w * Real.exp (-a) then p else 0) ≤
      p * (Real.log (w / p) + Real.log x) := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp]
  have hlog := Real.log_le_log hp hd
  rw [Real.log_mul hx.ne' hw.ne'] at hlog
  have hlower : 0 ≤ Real.log (w / p) + Real.log x := by
    rw [Real.log_div hw.ne' hp.ne']
    linarith
  split_ifs with hsmall
  · have h := Real.log_lt_log hp hsmall
    rw [Real.log_mul hw.ne' (Real.exp_ne_zero _), Real.log_exp] at h
    have ha : a ≤ Real.log (w / p) := by
      rw [Real.log_div hw.ne' hp.ne']
      linarith
    nlinarith
  · simpa using mul_nonneg hp.le hlower

private lemma CliqueBound.FiniteEntropy.entropy_tail {I : Type u} [Fintype I] {p w : I → ℝ} (hp : CliqueBound.FiniteEntropy.IsProb p) (hw : ∀ i, 0 < w i)
    {x a : ℝ} (hx : 0 < x) (hd : ∀ i, p i ≤ x * w i) :
    (a + Real.log x) * (∑ i, if p i < w i * Real.exp (-a) then p i else 0) ≤
      CliqueBound.FiniteEntropy.entropy w p + Real.log x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    CliqueBound.FiniteEntropy.entropy_tail_term (a := a) (hp.1 i) (hw i) hx (hd i)
  simpa only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul,
    CliqueBound.FiniteEntropy.entropy] using h

private noncomputable abbrev CliqueWeights.EdgeState {V : Type u} (G : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2}

private noncomputable def CliqueWeights.edgeStateFintype {V : Type u} [Fintype V] (G : SimpleGraph V) : Fintype (CliqueWeights.EdgeState G) :=
  Subtype.fintype _

private noncomputable def CliqueWeights.edgeStateDecEq {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) :=
  Classical.decEq _

private noncomputable def CliqueWeights.EdgeState.src {V : Type u} {G : SimpleGraph V} (e : CliqueWeights.EdgeState G) : V := e.val.1

private noncomputable def CliqueWeights.EdgeState.dst {V : Type u} {G : SimpleGraph V} (e : CliqueWeights.EdgeState G) : V := e.val.2

private lemma CliqueWeights.EdgeState.adj {V : Type u} {G : SimpleGraph V} (e : CliqueWeights.EdgeState G) : G.Adj e.src e.dst := e.property

private noncomputable def CliqueWeights.EdgeState.rev {V : Type u} {G : SimpleGraph V} (e : CliqueWeights.EdgeState G) : CliqueWeights.EdgeState G := ⟨(e.dst, e.src), e.adj.symm⟩

private lemma CliqueWeights.EdgeState.src_rev {V : Type u} {G : SimpleGraph V} (e : CliqueWeights.EdgeState G) : e.rev.src = e.dst := rfl

private lemma CliqueWeights.EdgeState.dst_rev {V : Type u} {G : SimpleGraph V} (e : CliqueWeights.EdgeState G) : e.rev.dst = e.src := rfl

private lemma CliqueWeights.EdgeState.rev_rev {V : Type u} {G : SimpleGraph V} (e : CliqueWeights.EdgeState G) : e.rev.rev = e := by cases e; rfl

private noncomputable def CliqueWeights.EdgeState.revEquiv {V : Type u} {G : SimpleGraph V} : CliqueWeights.EdgeState G ≃ CliqueWeights.EdgeState G where
  toFun := CliqueWeights.EdgeState.rev
  invFun := CliqueWeights.EdgeState.rev
  left_inv := CliqueWeights.EdgeState.rev_rev
  right_inv := CliqueWeights.EdgeState.rev_rev

private lemma CliqueWeights.EdgeState.sum_eq {V : Type u} [Fintype V] {G : SimpleGraph V} (f : V → V → ℝ) :
    (∑ e : CliqueWeights.EdgeState G, f e.src e.dst) = ∑ u, ∑ v ∈ CliqueWeights.neighbors G u, f u v := by
  classical
  change (∑ e : {e : V × V // G.Adj e.1 e.2}, f e.val.1 e.val.2) = _
  rw [← Finset.sum_subtype (Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2)
    (by simp [CliqueWeights.mem_neighbors]) (fun e : V × V ↦ f e.1 e.2)]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, CliqueWeights.neighbors]

private lemma CliqueWeights.EdgeState.sum_fiber {V : Type u} [Fintype V] {G : SimpleGraph V} (u : V) (f : V → ℝ) :
    (∑ e : CliqueWeights.EdgeState G, if e.src = u then f e.dst else 0) = ∑ v ∈ CliqueWeights.neighbors G u, f v := by
  classical
  rw [CliqueWeights.EdgeState.sum_eq (fun a b ↦ if a = u then f b else 0)]
  simp [CliqueWeights.mem_neighbors]

private lemma CliqueWeights.EdgeState.sum_fiber' {V : Type u} [Fintype V] {G : SimpleGraph V} (u : V) (f : V → ℝ) :
    (∑ e : CliqueWeights.EdgeState G, if u = e.src then f e.dst else 0) = ∑ v ∈ CliqueWeights.neighbors G u, f v := by
  classical
  simpa only [eq_comm] using CliqueWeights.EdgeState.sum_fiber u f

private lemma CliqueWeights.growth_nonneg {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) : 0 ≤ CliqueWeights.growth x s :=
  mul_nonneg hs (add_nonneg hx (le_max_left _ _))

private lemma CliqueWeights.growth_zero (x : ℝ) : CliqueWeights.growth x 0 = 0 := by simp [CliqueWeights.growth]

private lemma CliqueWeights.growth_small {x s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    CliqueWeights.growth x s = s * (x - Real.log s) := by
  have hl : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1
  simp [CliqueWeights.growth, Real.log_inv, max_eq_right (neg_nonneg.2 hl), sub_eq_add_neg]

private lemma CliqueWeights.growth_large {x s : ℝ} (hs : 1 ≤ s) : CliqueWeights.growth x s = s * x := by
  have hl : 0 ≤ Real.log s := Real.log_nonneg hs
  simp [CliqueWeights.growth, Real.log_inv, max_eq_left (neg_nonpos.2 hl)]

private lemma CliqueWeights.growth_mono {x : ℝ} (hx : 1 ≤ x) : MonotoneOn (CliqueWeights.growth x) (Set.Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  rcases ha.eq_or_lt with ha | ha
  · rw [← ha, CliqueWeights.growth_zero]
    exact CliqueWeights.growth_nonneg (by linarith) hb
  have hb0 : 0 < b := ha.trans_le hab
  by_cases hb1 : b ≤ 1
  · rw [CliqueWeights.growth_small ha (hab.trans hb1), CliqueWeights.growth_small hb0 hb1]
    have hrel := CliqueBound.FiniteEntropy.relTerm_nonneg ha.le hb0.le (fun _ ↦ hb0)
    rw [Real.log_div ha.ne' hb0.ne'] at hrel
    have hlog : Real.log b ≤ 0 := Real.log_nonpos hb0.le hb1
    have hmul := mul_nonneg (sub_nonneg.2 hab) (show 0 ≤ x - 1 - Real.log b by linarith)
    nlinarith
  by_cases ha1 : 1 ≤ a
  · rw [CliqueWeights.growth_large ha1, CliqueWeights.growth_large (le_of_not_ge hb1)]
    exact mul_le_mul_of_nonneg_right hab (by linarith)
  · rw [CliqueWeights.growth_small ha (le_of_not_ge ha1), CliqueWeights.growth_large (le_of_not_ge hb1)]
    have hrel := CliqueBound.FiniteEntropy.relTerm_nonneg ha.le (by norm_num : (0:ℝ) ≤ 1)
      (fun _ ↦ by norm_num)
    simp only [div_one] at hrel
    have hamul := mul_nonneg (sub_nonneg.2 (le_of_not_ge ha1)) (show 0 ≤ x - 1 by linarith)
    have hbmul := mul_nonneg (sub_nonneg.2 (le_of_not_ge hb1)) (show 0 ≤ x by linarith)
    nlinarith

private lemma CliqueWeights.growth_le_twice {x s : ℝ} (hx : 1 ≤ x) (hs : 0 ≤ s) :
    CliqueWeights.growth x s ≤ 2 * x * (s + Real.exp (-x)) := by
  have hx0 : 0 ≤ x := by linarith
  have hexp := Real.exp_pos (-x)
  have hi (b : ℝ) (hb : Real.exp (-x) ≤ b) : CliqueWeights.growth x b ≤ 2 * x * b := by
    have hb0 := hexp.trans_le hb
    have hl : -Real.log b ≤ x := by
      have := Real.log_le_log hexp hb
      rw [Real.log_exp] at this
      linarith
    have hmax : Max.max 0 (-Real.log b) ≤ x := max_le hx0 hl
    simp only [CliqueWeights.growth, one_div, Real.log_inv]
    nlinarith [mul_le_mul_of_nonneg_left hmax hb0.le]
  by_cases h : Real.exp (-x) ≤ s
  · have h' := hi s h
    nlinarith [mul_nonneg hx0 hexp.le]
  · have h' := (CliqueWeights.growth_mono hx hs hexp.le (le_of_not_ge h)).trans (hi _ le_rfl)
    nlinarith [mul_nonneg hx0 hs]

private lemma CliqueWeights.mass_union_le {V : Type u} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (A B : Finset V) :
    CliqueWeights.mass w (A ∪ B) ≤ CliqueWeights.mass w A + CliqueWeights.mass w B := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have hn := CliqueWeights.mass_nonneg hw (A ∩ B)
  change 0 ≤ ∑ u ∈ A ∩ B, w u at hn
  change (∑ u ∈ A ∪ B, w u) ≤ (∑ u ∈ A, w u) + ∑ u ∈ B, w u
  linarith

private lemma CliqueWeights.neighborhood_packing {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (A : Finset V) {s η b B : ℝ} (hs : 0 < s) (hη : 0 < η) (hb : 0 ≤ b)
    (hB : 2 ≤ B) (hbig : 2/η*b ≤ B) (_hAs : CliqueWeights.mass w A ≤ s)
    (hlocal : ∀ (R : Finset V), R ⊆ A → ∀ v ∈ R,
      η*s < CliqueWeights.mass w (R ∩ CliqueWeights.neighbors G v) →
      ∃ L : CliqueBound.Lottery.Law (V → ℝ), CliqueBound.Lottery.IsProb L ∧ CliqueWeights.BoundedOn L (R ∩ CliqueWeights.neighbors G v) b ∧
        (∀ u, CliqueBound.Lottery.expect L (fun m ↦ m u) = if u ∈ R ∩ CliqueWeights.neighbors G v then 1 else 0) ∧
        CliqueWeights.expectedEdges G w L ≤ η * (CliqueWeights.mass w (R ∩ CliqueWeights.neighbors G v))^2) :
    ∃ L : CliqueBound.Lottery.Law (V → ℝ), CliqueBound.Lottery.Positive L ∧ CliqueBound.Lottery.total L ≤ 1/2+CliqueWeights.mass w A/(2*s) ∧
      CliqueWeights.BoundedOn L A B ∧
      (∀ u, CliqueBound.Lottery.expect L (fun m ↦ m u) = if u ∈ A then 1 else 0) ∧
      CliqueWeights.expectedEdges G w L ≤ 2*η*s*CliqueWeights.mass w A := by
  classical
  have hw0 := fun v ↦ (hw v).le
  suffices hpack : ∀ R : Finset V, R ⊆ A →
      ∃ L : CliqueBound.Lottery.Law (V → ℝ), CliqueBound.Lottery.Positive L ∧ CliqueBound.Lottery.total L ≤ 1/2+CliqueWeights.mass w R/(2*s) ∧
        CliqueWeights.BoundedOn L R B ∧
        (∀ u, CliqueBound.Lottery.expect L (fun m ↦ m u) = if u ∈ R then 1 else 0) ∧
        CliqueWeights.expectedEdges G w L ≤ 2*η*s*CliqueWeights.mass w R by exact hpack A Finset.Subset.rfl
  intro R
  refine Finset.strongInductionOn R ?_
  intro R ih hRA
  by_cases hsmall : ∀ v ∈ R, CliqueWeights.mass w (R ∩ CliqueWeights.neighbors G v) ≤ η*s
  · let m : V → ℝ := CliqueWeights.restrict R (fun _ ↦ 2)
    let L : CliqueBound.Lottery.Law (V → ℝ) := [(1/2,m)]
    refine ⟨L,?_,?_,?_,?_,?_⟩
    · intro z hz
      have hz' : z = (1/2,m) := by simpa [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, L] using hz
      rw [hz']; norm_num
    · have hr := div_nonneg (CliqueWeights.mass_nonneg hw0 R) (by positivity : 0 ≤ 2*s)
      simp only [L,CliqueBound.Lottery.total,CliqueBound.Lottery.expect_singleton,mul_one]
      linarith
    · intro z hz
      have hz' : z = (1/2,m) := by simpa [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, L] using hz
      rw [hz']
      refine ⟨?_,?_⟩
      · intro v
        dsimp [m,CliqueWeights.restrict]
        split_ifs <;> constructor <;> linarith
      · intro v hv
        simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, m,CliqueWeights.restrict,hv]
    · intro v
      simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, L,m,CliqueWeights.restrict]
    · have he := CliqueWeights.edgeMass_restrict_le G hw0 R hsmall
      have heq : (fun v ↦ w v*m v) = fun v ↦ 2*CliqueWeights.restrict R w v := by
        funext v
        by_cases hv : v ∈ R <;> simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, m,CliqueWeights.restrict,hv,mul_comm]
      simp only [L,CliqueWeights.expectedEdges,CliqueBound.Lottery.expect_singleton,heq,CliqueWeights.edgeMass_smul]
      have hn := mul_nonneg (mul_nonneg hη.le hs.le) (CliqueWeights.mass_nonneg hw0 R)
      nlinarith
  · push Not at hsmall
    obtain ⟨v,hv,hvlarge⟩ := hsmall
    let D := R ∩ CliqueWeights.neighbors G v
    have hDR : D ⊆ R := Finset.inter_subset_left
    have hDpos : 0 < CliqueWeights.mass w D := (mul_pos hη hs).trans hvlarge
    have hDne : D.Nonempty := by
      by_contra hn
      have he : D = ∅ := Finset.not_nonempty_iff_eq_empty.1 hn
      simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, he,CliqueWeights.mass] at hDpos
    obtain ⟨L,hLp,hLb,hLm,hLe⟩ := hlocal R hRA v hv hvlarge
    obtain ⟨K,hKp,hKt,hKb,hKm,hKe⟩ := ih (R \ D) (Finset.sdiff_ssubset hDR hDne) (Finset.sdiff_subset.trans hRA)
    let p := CliqueWeights.mass w D / (2*s)
    have hp : 0 < p := div_pos hDpos (by positivity)
    have hpη : η/2 < p := by
      apply (lt_div_iff₀ (by positivity : 0 < 2*s)).2
      nlinarith only [hvlarge]
    have hik : (1/p)*b ≤ B := by
      have hi : 1/p ≤ 2/η := by
        apply (div_le_div_iff₀ hp hη).2
        linarith
      exact (mul_le_mul_of_nonneg_right hi hb).trans hbig
    let J := CliqueBound.Lottery.transform p (fun m u ↦ (1/p)*m u) L
    have hJp : CliqueBound.Lottery.Positive J := CliqueBound.Lottery.positive_transform hp.le _ hLp.1
    have hJb : CliqueWeights.BoundedOn J D B := CliqueWeights.bounded_transform hLb (one_div_nonneg.2 hp.le) hik p
    have hpart : CliqueWeights.mass w (R \ D) + CliqueWeights.mass w D = CliqueWeights.mass w R := by
      exact Finset.sum_sdiff hDR
    have hJt : CliqueBound.Lottery.total J = p := by
      rw [CliqueBound.Lottery.total_transform,hLp.2,mul_one]
    have hJm (u : V) : CliqueBound.Lottery.expect J (fun m ↦ m u) = if u ∈ D then 1 else 0 := by
      rw [CliqueWeights.mean_transform,hLm,mul_one_div_cancel hp.ne',one_mul]
    have hJe : CliqueWeights.expectedEdges G w J ≤ 2*η*s*CliqueWeights.mass w D := by
      rw [CliqueWeights.expectedEdges_transform]
      have he := mul_le_mul_of_nonneg_left hLe (by positivity : 0 ≤ p*(1/p)^2)
      have hid : p*(1/p)^2*(η*(CliqueWeights.mass w D)^2) = 2*η*s*CliqueWeights.mass w D := by
        dsimp [p]
        field_simp
      exact he.trans_eq hid
    refine ⟨J++K,CliqueBound.Lottery.positive_append hJp hKp,?_,CliqueWeights.bounded_append hJb hKb hDR Finset.sdiff_subset,?_,?_⟩
    · change CliqueBound.Lottery.expect (J++K) (fun _ ↦ 1) ≤ _
      rw [CliqueBound.Lottery.expect_append]
      change CliqueBound.Lottery.total J + CliqueBound.Lottery.total K ≤ _
      rw [hJt]
      dsimp [p]
      have hparts : CliqueWeights.mass w D/(2*s) + CliqueWeights.mass w (R \ D)/(2*s) = CliqueWeights.mass w R/(2*s) := by
        rw [← add_div]
        congr 1
        linarith only [hpart]
      linarith only [hKt,hparts]
    · intro u
      rw [CliqueBound.Lottery.expect_append,hJm,hKm]
      by_cases hu : u ∈ D
      · have huR := hDR hu
        simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, hu,huR]
      · by_cases huR : u ∈ R <;> simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, hu,huR]
    · change CliqueBound.Lottery.expect (J++K) _ ≤ _
      rw [CliqueBound.Lottery.expect_append]
      change CliqueWeights.expectedEdges G w J + CliqueWeights.expectedEdges G w K ≤ _
      calc
        _ ≤ 2*η*s*CliqueWeights.mass w D + 2*η*s*CliqueWeights.mass w (R \ D) := add_le_add hJe hKe
        _ = _ := by rw [← mul_add,add_comm (CliqueWeights.mass w D),hpart]

private noncomputable def CliqueWeights.multiplierBound (k : ℕ) (ε : ℝ) : ℝ := 2^((k+2)*k) / ε^k

private lemma CliqueWeights.multiplierBound_pos (k : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < CliqueWeights.multiplierBound k ε := by
  unfold CliqueWeights.multiplierBound
  positivity

private lemma CliqueWeights.multiplierBound_ge_one (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ CliqueWeights.multiplierBound k ε := by
  unfold CliqueWeights.multiplierBound
  apply (le_div_iff₀ (pow_pos hε k)).2
  simpa using (pow_le_one₀ hε.le hε1 : ε^k ≤ 1).trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

private lemma CliqueWeights.multiplierBound_step (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    CliqueWeights.multiplierBound (k+1) ε = (8/ε)*CliqueWeights.multiplierBound k (ε/4) := by
  have hn : (k+1+2)*(k+1) = 3+2*k+(k+2)*k := by ring
  have hp : (2:ℝ)^((k+1+2)*(k+1)) = 8*4^k*2^((k+2)*k) := by
    rw [hn,pow_add,pow_add,pow_mul]
    norm_num
  unfold CliqueWeights.multiplierBound
  rw [hp,pow_succ,div_pow]
  field_simp

private lemma CliqueWeights.sparse_multipliers_on {V : Type u} [Fintype V] (k : ℕ) (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 < w v) (A : Finset V) (hfree : G.CliqueFreeOn (↑A) (k+2))
    {ε : ℝ} (hε : 0 < ε) (hεhalf : ε ≤ 1/2) :
    ∃ L : CliqueBound.Lottery.Law (V → ℝ), CliqueBound.Lottery.IsProb L ∧ CliqueWeights.BoundedOn L A (CliqueWeights.multiplierBound k ε) ∧
      (∀ v, CliqueBound.Lottery.expect L (fun m ↦ m v) = if v ∈ A then 1 else 0) ∧
      CliqueWeights.expectedEdges G w L ≤ ε * (CliqueWeights.mass w A)^2 := by
  classical
  induction k generalizing A ε with
  | zero =>
    let m : V → ℝ := CliqueWeights.restrict A (fun _ ↦ 1)
    let L : CliqueBound.Lottery.Law (V → ℝ) := [(1,m)]
    have he : CliqueWeights.edgeMass G (CliqueWeights.restrict A w) = 0 := by
      rw [CliqueWeights.edgeMass_restrict]
      have hc : CliqueWeights.crossMass G w A A = 0 := by
        unfold CliqueWeights.crossMass
        apply Finset.sum_eq_zero
        intro u hu
        apply Finset.sum_eq_zero
        intro v hv
        have hnot : ¬ G.Adj u v := by
          intro hadj
          exact ((SimpleGraph.cliqueFreeOn_two G).1 hfree) hu hv hadj.ne hadj
        simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, hnot]
      rw [hc,zero_div]
    refine ⟨L,⟨?_,?_⟩,?_,?_,?_⟩
    · intro z hz
      have hz' : z = (1,m) := by simpa [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, L] using hz
      rw [hz']; norm_num
    · simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, L,CliqueBound.Lottery.total]
    · intro z hz
      have hz' : z = (1,m) := by simpa [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, L] using hz
      rw [hz']
      constructor
      · intro v
        simp only [m,CliqueWeights.restrict,CliqueWeights.multiplierBound,Nat.mul_zero,pow_zero,div_one]
        split_ifs <;> norm_num
      · intro v hv
        simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, m,CliqueWeights.restrict,hv]
    · intro v
      simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, L,m,CliqueWeights.restrict]
    · have heq : (fun v ↦ w v*m v) = CliqueWeights.restrict A w := by
        funext v
        by_cases hv : v ∈ A <;> simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, m,CliqueWeights.restrict,hv]
      simp only [L,CliqueWeights.expectedEdges,CliqueBound.Lottery.expect_singleton,heq,he,MulZeroClass.mul_zero]
      positivity
  | succ k ih =>
    by_cases hA : A = ∅
    · subst A
      refine ⟨[(1,0)],⟨?_,by simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, CliqueBound.Lottery.total]⟩,?_,?_,?_⟩
      · intro z hz
        have hz' : z = (1,0) := by simpa [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors] using hz
        rw [hz']; norm_num
      · intro z hz
        have hz' : z = (1,0) := by simpa [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors] using hz
        rw [hz']
        exact ⟨fun _ ↦ ⟨le_rfl,(CliqueWeights.multiplierBound_pos (k+1) hε).le⟩,fun _ _ ↦ rfl⟩
      · intro v; simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors]
      · simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mem_neighbors, CliqueWeights.expectedEdges,CliqueWeights.edgeMass,CliqueWeights.crossMass,CliqueWeights.mass]
    have hmass : 0 < CliqueWeights.mass w A := by
      exact Finset.sum_pos (fun v _ ↦ hw v) (Finset.nonempty_iff_ne_empty.2 hA)
    let η := ε/4
    let b := CliqueWeights.multiplierBound k η
    have hη : 0 < η := by dsimp [η]; positivity
    have hηhalf : η ≤ 1/2 := by dsimp [η]; linarith
    have hb := (CliqueWeights.multiplierBound_pos k hη).le
    have hbig : 2/η*b = CliqueWeights.multiplierBound (k+1) ε := by
      rw [CliqueWeights.multiplierBound_step k hε]
      dsimp [η,b]
      congr 1
      ring
    have hB : 2 ≤ CliqueWeights.multiplierBound (k+1) ε := by
      rw [← hbig]
      have hb1 : 1 ≤ b := CliqueWeights.multiplierBound_ge_one k hη (by linarith)
      have hi : 2 ≤ 2/η := (le_div_iff₀ hη).2 (by linarith)
      nlinarith
    obtain ⟨L,hLp,hLt,hLb,hLm,hLe⟩ := CliqueWeights.neighborhood_packing G hw A hmass hη hb hB hbig.le le_rfl
      (by
        intro R hRA v hv hlarge
        apply ih (R ∩ CliqueWeights.neighbors G v)
        · apply SimpleGraph.CliqueFreeOn.subset G _ (SimpleGraph.CliqueFreeOn.of_succ G hfree (hRA hv))
          intro u hu
          exact ⟨hRA (Finset.mem_inter.1 hu).1,(CliqueWeights.mem_neighbors G v u).1 (Finset.mem_inter.1 hu).2⟩
        · exact hη
        · exact hηhalf)
    have ht : CliqueBound.Lottery.total L ≤ 1 := by
      have he : 1/2+CliqueWeights.mass w A/(2*CliqueWeights.mass w A) = 1 := by
        field_simp [hmass.ne']
        norm_num
      exact hLt.trans_eq he
    obtain ⟨K,hKp,hKb,hKm,hKe⟩ := CliqueWeights.normalize_subprob G w hLp ht (CliqueWeights.multiplierBound_pos (k+1) hε).le hLb
    refine ⟨K,hKp,hKb,fun v ↦ (hKm v).trans (hLm v),?_⟩
    rw [hKe]
    have hε0 := mul_nonneg hε.le (sq_nonneg (CliqueWeights.mass w A))
    dsimp [η] at hLe
    nlinarith

private lemma CliqueWeights.edgeForm_smul_left {V : Type u} [Fintype V] (G : SimpleGraph V) (a b : V → ℝ) (t : ℝ) :
    CliqueWeights.edgeForm G (fun v ↦ t*a v) b = t*CliqueWeights.edgeForm G a b := by
  unfold CliqueWeights.edgeForm
  simp only [Finset.mul_sum,mul_ite,MulZeroClass.mul_zero]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring

private lemma CliqueWeights.edgeForm_smul_right {V : Type u} [Fintype V] (G : SimpleGraph V) (a b : V → ℝ) (t : ℝ) :
    CliqueWeights.edgeForm G a (fun v ↦ t*b v) = t*CliqueWeights.edgeForm G a b := by
  rw [CliqueWeights.edgeForm_symm,CliqueWeights.edgeForm_smul_left,CliqueWeights.edgeForm_symm G b a]

private lemma CliqueWeights.edgeMass_lin_sub {V : Type u} [Fintype V] (G : SimpleGraph V) (a b : V → ℝ) (k : ℝ) :
    CliqueWeights.edgeMass G (fun v ↦ k*a v-b v) =
      k^2*CliqueWeights.edgeMass G a + CliqueWeights.edgeMass G b - k*CliqueWeights.edgeForm G a b := by
  have he : (fun v ↦ k*a v-b v) = (fun v ↦ k*a v)+(fun v ↦ (-1)*b v) := by
    ext v; simp; ring
  rw [he,CliqueWeights.edgeMass_add,CliqueWeights.edgeMass_smul,CliqueWeights.edgeMass_smul,CliqueWeights.edgeForm_smul_left,CliqueWeights.edgeForm_smul_right]
  ring

private lemma CliqueWeights.edgeForm_restrict {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (S D : Finset V) :
    CliqueWeights.edgeForm G (CliqueWeights.restrict S w) (CliqueWeights.restrict D w) = CliqueWeights.crossMass G w S D := by
  classical
  unfold CliqueWeights.edgeForm CliqueWeights.crossMass CliqueWeights.restrict
  calc
    _ = ∑ u, if u ∈ S then ∑ v, if v ∈ D then (if G.Adj u v then w u*w v else 0) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u ∈ S
      · simp only [hu,ite_true]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ∈ D <;> simp [hv]
      · simp [hu]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.sum_filter]
      simp

private lemma CliqueWeights.expected_weight {V : Type u} [Fintype V] (w : V → ℝ) (L : CliqueBound.Lottery.Law (V → ℝ)) (S : Finset V)
    (hmean : ∀ v, CliqueBound.Lottery.expect L (fun m ↦ m v) = if v ∈ S then 1 else 0) :
    CliqueBound.Lottery.expect L (fun m ↦ ∑ v, w v*m v) = CliqueWeights.mass w S := by
  classical
  rw [CliqueBound.Lottery.expect_sum]
  simp_rw [CliqueBound.Lottery.expect_mul,hmean,mul_ite,mul_one,MulZeroClass.mul_zero]
  rw [← Finset.sum_filter]
  simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mass]

private lemma CliqueWeights.expected_edgeForm {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (L : CliqueBound.Lottery.Law (V → ℝ)) (S D : Finset V)
    (hmean : ∀ v, CliqueBound.Lottery.expect L (fun m ↦ m v) = if v ∈ S then 1 else 0) :
    CliqueBound.Lottery.expect L (fun m ↦ CliqueWeights.edgeForm G (fun v ↦ w v*m v) (CliqueWeights.restrict D w)) = CliqueWeights.crossMass G w S D := by
  classical
  rw [← CliqueWeights.edgeForm_restrict]
  simp only [CliqueWeights.edgeForm_neighbor]
  rw [CliqueBound.Lottery.expect_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hf : (fun m : V → ℝ ↦ w u*m u*CliqueWeights.neighborMass G (CliqueWeights.restrict D w) u) =
      (fun m ↦ (w u*CliqueWeights.neighborMass G (CliqueWeights.restrict D w) u)*m u) := by ext m; ring
  rw [hf,CliqueBound.Lottery.expect_mul,hmean]
  by_cases hu : u ∈ S <;> simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.restrict,hu]

private lemma CliqueWeights.vertex_divergence_upper {w y L : ℝ} (hw : 0 < w) (hy : 0 ≤ y) (hL : y ≤ L) :
    (w*(1+y))*Real.log ((w*(1+y))/w) - w*(1+y) + w ≤ w*y*Real.log (1+L) := by
  have hy1 : 0 < 1+y := by linarith
  have hL1 : 0 < 1+L := hy1.trans_le (by linarith)
  have hlog := Real.log_le_sub_one_of_pos hy1
  have hmono := Real.log_le_log hy1 (by linarith : 1+y ≤ 1+L)
  have hlo : w*y*Real.log (1+y) ≤ w*y*Real.log (1+L) :=
    mul_le_mul_of_nonneg_left hmono (mul_nonneg hw.le hy)
  have hcancel : w*(1+y)/w = 1+y := by field_simp
  rw [hcancel]
  nlinarith [mul_le_mul_of_nonneg_left hlog hw.le]

private lemma CliqueWeights.variational_cross_lottery {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : CliqueWeights.IsOptimizer G w)
    (S D : Finset V) (hSD : Disjoint S D) (L : CliqueBound.Lottery.Law (V → ℝ)) (hp : CliqueBound.Lottery.IsProb L)
    {b k ε : ℝ} (hk : 0 ≤ k) (hb : CliqueWeights.BoundedOn L S b)
    (hm : ∀ v, CliqueBound.Lottery.expect L (fun m ↦ m v) = if v ∈ S then 1 else 0)
    (he : CliqueWeights.expectedEdges G w L ≤ ε*(CliqueWeights.mass w S)^2) :
    k*CliqueWeights.crossMass G w S D ≤ k^2*ε*(CliqueWeights.mass w S)^2 + (CliqueWeights.mass w D)^2/2 + CliqueWeights.mass w D +
      k*Real.log (1+k*b)*CliqueWeights.mass w S := by
  classical
  have hwpos := fun v ↦ (CliqueWeights.optimizer_stationary hw v).1
  have hw0 := fun v ↦ (hwpos v).le
  let cost (m : V → ℝ) : ℝ :=
    k*Real.log (1+k*b)*(∑ v, w v*m v) + CliqueWeights.mass w D +
      (k^2*CliqueWeights.edgeMass G (fun v ↦ w v*m v) + CliqueWeights.edgeMass G (CliqueWeights.restrict D w) -
        k*CliqueWeights.edgeForm G (fun v ↦ w v*m v) (CliqueWeights.restrict D w))
  have hcost (z : ℝ × (V → ℝ)) (hz : z ∈ L) : 0 ≤ cost z.2 := by
    let m := z.2
    have hm0 := fun v ↦ (hb z hz).1 v |>.1
    have hmb := fun v ↦ (hb z hz).1 v |>.2
    have hmD (v : V) (hv : v ∈ D) : m v = 0 :=
      (hb z hz).2 v (Finset.disjoint_left.1 hSD · hv)
    let q : V → ℝ := fun v ↦ if v ∈ D then 0 else w v*(1+k*m v)
    have hq (v : V) : 0 ≤ q v := by
      dsimp [q]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hw0 v) (by nlinarith [mul_nonneg hk (hm0 v)])
    obtain ⟨hdiv,heq⟩ := CliqueWeights.optimizer_divergence hw q hq
    rw [heq] at hdiv
    have hve (v : V) : q v*Real.log (q v/w v)-q v+w v ≤
        k*Real.log (1+k*b)*(w v*m v) + if v ∈ D then w v else 0 := by
      by_cases hv : v ∈ D
      · simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, q,hv,hmD v hv]
      · have hh := CliqueWeights.vertex_divergence_upper (hwpos v) (mul_nonneg hk (hm0 v))
          (mul_le_mul_of_nonneg_left (hmb v) hk)
        dsimp [q]
        rw [if_neg hv,if_neg hv]
        nlinarith only [hh]
    have hD : (∑ v, if v ∈ D then w v else 0) = CliqueWeights.mass w D := by
      rw [← Finset.sum_filter]; simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueWeights.mass]
    have hvs : (∑ v, (q v*Real.log (q v/w v)-q v+w v)) ≤
        k*Real.log (1+k*b)*(∑ v, w v*m v) + CliqueWeights.mass w D := by
      calc
        _ ≤ ∑ v, (k*Real.log (1+k*b)*(w v*m v) + if v ∈ D then w v else 0) :=
          Finset.sum_le_sum fun v _ ↦ hve v
        _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hD]
    have hqsub : q-w = fun v ↦ k*(w v*m v)-CliqueWeights.restrict D w v := by
      ext v
      by_cases hv : v ∈ D <;> simp [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, q,CliqueWeights.restrict,hv,hmD v,Pi.sub_apply]
      ring
    rw [hqsub,CliqueWeights.edgeMass_lin_sub] at hdiv
    dsimp [cost,m]
    linarith only [hdiv,hvs]
  have havg : 0 ≤ CliqueBound.Lottery.expect L cost := by
    have hh := CliqueBound.Lottery.expect_mono hp.1 (f := fun _ ↦ 0) (g := cost) (fun z hz ↦ hcost z hz)
    simpa [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, CliqueBound.Lottery.expect_const] using hh
  have hec : CliqueBound.Lottery.expect L cost =
      k*Real.log (1+k*b)*CliqueWeights.mass w S + CliqueWeights.mass w D +
        (k^2*CliqueWeights.expectedEdges G w L + CliqueWeights.edgeMass G (CliqueWeights.restrict D w) - k*CliqueWeights.crossMass G w S D) := by
    have hsub (a b : (V → ℝ) → ℝ) : CliqueBound.Lottery.expect L (fun m ↦ a m-b m) = CliqueBound.Lottery.expect L a-CliqueBound.Lottery.expect L b := by
      have hf : (fun m ↦ a m-b m) = (fun m ↦ a m+(-1)*b m) := by ext m; ring
      rw [hf,CliqueBound.Lottery.expect_add,CliqueBound.Lottery.expect_mul]; ring
    dsimp [cost]
    rw [CliqueBound.Lottery.expect_add,CliqueBound.Lottery.expect_add,hsub,CliqueBound.Lottery.expect_add,CliqueBound.Lottery.expect_mul,CliqueWeights.expected_weight w L S hm,
      CliqueBound.Lottery.expect_const,hp.2,mul_one,CliqueBound.Lottery.expect_mul,CliqueBound.Lottery.expect_const,hp.2,mul_one,CliqueBound.Lottery.expect_mul,
      CliqueWeights.expected_edgeForm G w L S D hm]
    rfl
  rw [hec] at havg
  have hDedge : CliqueWeights.edgeMass G (CliqueWeights.restrict D w) ≤ (CliqueWeights.mass w D)^2/2 := by
    rw [CliqueWeights.edgeMass_restrict]
    exact div_le_div_of_nonneg_right (by simpa [CliqueBound.Lottery.expect_cons, CliqueBound.Lottery.expect_nil, CliqueBound.Lottery.expect_singleton, sq] using CliqueWeights.crossMass_le_product G hw0 D D) (by norm_num)
  have hmult := mul_le_mul_of_nonneg_left he (sq_nonneg k)
  nlinarith only [havg,hDedge,hmult]

private lemma CliqueWeights.log_multiplier_le (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log (1 + Real.exp (4*x) * CliqueWeights.multiplierBound k (Real.exp (-8*x))) ≤
      (5 + 10*(k:ℝ) + (k:ℝ)^2)*x := by
  have hx0 : 0 ≤ x := by linarith
  have hε : Real.exp (-8*x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hb := CliqueWeights.multiplierBound_ge_one k (Real.exp_pos _) hε
  have he : 1 ≤ Real.exp (4*x) := Real.one_le_exp_iff.2 (by linarith)
  have hprod : 1 ≤ Real.exp (4*x) * CliqueWeights.multiplierBound k (Real.exp (-8*x)) :=
    one_le_mul_of_one_le_of_one_le he hb
  have hm := Real.log_le_log (by positivity : 0 < 1 + Real.exp (4*x) *
      multiplierBound k (Real.exp (-8*x)))
    (show 1 + Real.exp (4*x) * CliqueWeights.multiplierBound k (Real.exp (-8*x)) ≤
      2 * (Real.exp (4*x) * CliqueWeights.multiplierBound k (Real.exp (-8*x))) by linarith)
  have hbpos := CliqueWeights.multiplierBound_pos k (Real.exp_pos (-8*x))
  have hlogb : Real.log (CliqueWeights.multiplierBound k (Real.exp (-8*x))) =
      (((k:ℝ)+2)*k)*Real.log 2 + 8*(k:ℝ)*x := by
    unfold CliqueWeights.multiplierBound
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [Real.log_mul (by norm_num) (mul_pos (Real.exp_pos _) hbpos).ne',
    Real.log_mul (Real.exp_ne_zero _) hbpos.ne', Real.log_exp,hlogb] at hm
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hc : 0 ≤ (1 + ((k:ℝ)+2)*k) := by positivity
  have haux := mul_le_mul_of_nonneg_left hlog2 hc
  have hxaux := mul_le_mul_of_nonneg_left hx hc
  nlinarith

private lemma CliqueWeights.cross_error_le {s t x : ℝ} (hx : 1 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hslo : Real.exp (-x) ≤ s) (hsup : s ≤ Real.exp x) (htup : t ≤ Real.exp x) :
    s^2 + t^2/2 + t ≤ 3 * Real.exp (4*x) * x * s := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : s ≤ Real.exp (4*x) := hsup.trans (Real.exp_le_exp.2 (by linarith))
  have hss : s^2 ≤ Real.exp (4*x)*s := by nlinarith [mul_le_mul_of_nonneg_right h1 hs]
  have hks : Real.exp (3*x) ≤ Real.exp (4*x)*s := by
    calc
      _ = Real.exp (4*x)*Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hslo (Real.exp_pos _).le
  have ht1 : t ≤ Real.exp (4*x)*s :=
    htup.trans ((Real.exp_le_exp.2 (by linarith : x ≤ 3*x)).trans hks)
  have ht2 : t^2 ≤ Real.exp (4*x)*s := by
    calc
      _ ≤ (Real.exp x)^2 := sq_le_sq₀ ht (Real.exp_pos x).le |>.2 htup
      _ = Real.exp (2*x) := by rw [sq,← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (3*x) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := hks
  have hscale := mul_le_mul_of_nonneg_left hx (mul_nonneg (Real.exp_pos (4*x)).le hs)
  nlinarith

private lemma CliqueWeights.optimizer_cross_disjoint_moderate {V : Type u} [Fintype V] (k : ℕ) (G : SimpleGraph V) {w : V → ℝ}
    (hw : CliqueWeights.IsOptimizer G w) (S D : Finset V) (hSD : Disjoint S D)
    (hfree : G.CliqueFreeOn (↑S) (k+2)) {x : ℝ} (hx : 1 ≤ x)
    (hslo : Real.exp (-x) ≤ CliqueWeights.mass w S) (hsup : CliqueWeights.mass w S ≤ Real.exp x)
    (htup : CliqueWeights.mass w D ≤ Real.exp x) :
    CliqueWeights.crossMass G w S D ≤ (8 + 10*(k:ℝ) + (k:ℝ)^2)*x*CliqueWeights.mass w S := by
  have hwpos := fun v ↦ (CliqueWeights.optimizer_stationary hw v).1
  have hεhalf : Real.exp (-8*x) ≤ 1/2 := by
    have hl : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
  obtain ⟨L,hp,hb,hm,he⟩ := CliqueWeights.sparse_multipliers_on k G hwpos S hfree (Real.exp_pos (-8*x)) hεhalf
  have h := CliqueWeights.variational_cross_lottery G hw S D hSD L hp (Real.exp_pos (4*x)).le hb hm he
  have hcancel : (Real.exp (4*x))^2 * Real.exp (-8*x) = 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  rw [hcancel,one_mul] at h
  have hlog := CliqueWeights.log_multiplier_le k hx
  have hw0 := fun v ↦ (hwpos v).le
  have hs := CliqueWeights.mass_nonneg hw0 S
  have ht := CliqueWeights.mass_nonneg hw0 D
  have hlogs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (Real.exp_pos (4*x)).le) hs
  have herr := CliqueWeights.cross_error_le hx hs ht hslo hsup htup
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (4*x))).1
  nlinarith only [h,hlogs,herr]

private lemma CliqueWeights.optimizer_cross_disjoint {V : Type u} [Fintype V] (k : ℕ) (G : SimpleGraph V) {w : V → ℝ}
    (hw : CliqueWeights.IsOptimizer G w) (S D : Finset V) (hSD : Disjoint S D)
    (hfree : G.CliqueFreeOn (↑S) (k+2)) {x : ℝ} (hx : 1 ≤ x)
    (hsup : CliqueWeights.mass w S ≤ Real.exp x) (htup : CliqueWeights.mass w D ≤ Real.exp x) :
    CliqueWeights.crossMass G w S D ≤ (4*((k:ℝ)+2)^2)*CliqueWeights.growth x (CliqueWeights.mass w S) := by
  have hw0 := fun v ↦ (CliqueWeights.optimizer_stationary hw v).1.le
  have hs := CliqueWeights.mass_nonneg hw0 S
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hcoeff : 8+10*(k:ℝ)+(k:ℝ)^2 ≤ 4*((k:ℝ)+2)^2 := by nlinarith
  have hcoeff0 : 0 ≤ 8+10*(k:ℝ)+(k:ℝ)^2 := by positivity
  rcases hs.eq_or_lt with hs | hs
  · have hc := CliqueWeights.crossMass_le_product G hw0 S D
    simpa [CliqueWeights.growth_zero, ← hs] using hc
  by_cases hlo : Real.exp (-x) ≤ CliqueWeights.mass w S
  · have h := CliqueWeights.optimizer_cross_disjoint_moderate k G hw S D hSD hfree hx hlo hsup htup
    have hg : x*CliqueWeights.mass w S ≤ CliqueWeights.growth x (CliqueWeights.mass w S) := by
      unfold CliqueWeights.growth
      nlinarith [mul_nonneg hs.le (le_max_left 0 (Real.log (1/CliqueWeights.mass w S)))]
    calc
      _ ≤ (8+10*(k:ℝ)+(k:ℝ)^2)*(x*CliqueWeights.mass w S) := by nlinarith only [h]
      _ ≤ (8+10*(k:ℝ)+(k:ℝ)^2)*CliqueWeights.growth x (CliqueWeights.mass w S) := mul_le_mul_of_nonneg_left hg hcoeff0
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (CliqueWeights.growth_nonneg (by linarith) hs.le)
  · let y := Real.log (1/CliqueWeights.mass w S)
    have hxy : x ≤ y := by
      have hlog := Real.log_le_log hs (le_of_not_ge hlo)
      rw [Real.log_exp] at hlog
      dsimp [y]
      rw [one_div,Real.log_inv]
      linarith
    have hy : 1 ≤ y := hx.trans hxy
    have hsy : Real.exp (-y) = CliqueWeights.mass w S := by
      dsimp [y]
      rw [one_div,Real.log_inv,neg_neg,Real.exp_log hs]
    have h := CliqueWeights.optimizer_cross_disjoint_moderate k G hw S D hSD hfree hy hsy.le
      (hsup.trans (Real.exp_le_exp.2 hxy)) (htup.trans (Real.exp_le_exp.2 hxy))
    have hg : y*CliqueWeights.mass w S ≤ CliqueWeights.growth x (CliqueWeights.mass w S) := by
      unfold CliqueWeights.growth
      have hmax := le_max_right 0 y
      change y*CliqueWeights.mass w S ≤ CliqueWeights.mass w S*(x+Max.max 0 y)
      nlinarith [mul_le_mul_of_nonneg_right hmax hs.le]
    calc
      _ ≤ (8+10*(k:ℝ)+(k:ℝ)^2)*(y*CliqueWeights.mass w S) := by nlinarith only [h]
      _ ≤ (8+10*(k:ℝ)+(k:ℝ)^2)*CliqueWeights.growth x (CliqueWeights.mass w S) := mul_le_mul_of_nonneg_left hg hcoeff0
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (CliqueWeights.growth_nonneg (by linarith) hs.le)

private noncomputable def CliqueWeights.classicalDecEq802 (α : Type*) : DecidableEq α := Classical.decEq α

private lemma CliqueWeights.bool_point_count {V : Type u} [Fintype V] [DecidableEq V] (u : V) (b : Bool) :
    (∑ f : V → Bool, if f u = b then (1:ℝ) else 0) =
      (Fintype.card (V → Bool) : ℝ)/2 := by
  let e := Equiv.funSplitAt u Bool
  have hc : (Fintype.card (V → Bool) : ℝ) =
      2*(Fintype.card ({j : V // j ≠ u} → Bool) : ℝ) := by
    have h := Fintype.card_congr e
    simpa only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n : ℕ ↦ (n:ℝ)) h
  calc
    _ = (Fintype.card ({j : V // j ≠ u} → Bool) : ℝ) := by
      rw [← e.symm.sum_comp (fun f : V → Bool ↦ if f u = b then (1:ℝ) else 0)]
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      cases b <;> simp [e,Equiv.funSplitAt_symm_apply]
    _ = _ := by linarith

private lemma CliqueWeights.bool_pair_count {V : Type u} [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) :
    (∑ f : V → Bool, if f u = Bool.false ∧ f v = Bool.true then (1:ℝ) else 0) =
      (Fintype.card (V → Bool) : ℝ)/4 := by
  let e := Equiv.funSplitAt u Bool
  have hc : (Fintype.card (V → Bool) : ℝ) =
      2*(Fintype.card ({j : V // j ≠ u} → Bool) : ℝ) := by
    have h := Fintype.card_congr e
    simpa only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n : ℕ ↦ (n:ℝ)) h
  have hsum := e.symm.sum_comp (fun f : V → Bool ↦
    if f u = Bool.false ∧ f v = Bool.true then (1:ℝ) else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hsum
  simp only [e,Equiv.funSplitAt_symm_apply,eq_self,dite_true,dif_neg huv.symm,
    Bool.true_eq_false,false_and,ite_false,true_and,Finset.sum_const_zero,zero_add] at hsum
  rw [← hsum, CliqueWeights.bool_point_count (⟨v,huv.symm⟩ : {j : V // j ≠ u}) Bool.true]
  linarith only [hc]

private lemma CliqueWeights.crossMass_colored {V : Type u} (G : SimpleGraph V) (w : V → ℝ) (S D : Finset V) (f : V → Bool) :
    CliqueWeights.crossMass G w (S.filter fun u ↦ f u = Bool.false) (D.filter fun v ↦ f v = Bool.true) =
      ∑ u ∈ S, ∑ v ∈ D, (if f u = Bool.false ∧ f v = Bool.true then (1:ℝ) else 0) *
        (if G.Adj u v then w u*w v else 0) := by
  classical
  unfold CliqueWeights.crossMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_filter]
  by_cases hu : f u = Bool.false
  · simp only [hu,true_and,ite_true]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  · simp [hu]

private lemma CliqueWeights.sum_colored_cross {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (S D : Finset V) :
    (∑ f : V → Bool, CliqueWeights.crossMass G w (S.filter fun u ↦ f u = Bool.false) (D.filter fun v ↦ f v = Bool.true)) =
      (Fintype.card (V → Bool) : ℝ)/4 * CliqueWeights.crossMass G w S D := by
  simp_rw [CliqueWeights.crossMass_colored]
  rw [Finset.sum_comm]
  unfold CliqueWeights.crossMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  classical
  by_cases huv : G.Adj u v
  · simp only [if_pos huv]
    rw [← Finset.sum_mul,CliqueWeights.bool_pair_count u v huv.ne]
  · simp [huv]

private theorem CliqueWeights.optimizer_cross_bound {V : Type u} [Fintype V] (k : ℕ) (G : SimpleGraph V) {w : V → ℝ}
    (hw : CliqueWeights.IsOptimizer G w) (hfree : G.CliqueFree (k+2)) :
    CliqueWeights.CrossBound G w (16*((k:ℝ)+2)^2) := by
  classical
  intro x hx S D hs ht
  have hw0 := fun v ↦ (CliqueWeights.optimizer_stationary hw v).1.le
  have hpoint (f : V → Bool) :
      CliqueWeights.crossMass G w (S.filter fun u ↦ f u = Bool.false) (D.filter fun v ↦ f v = Bool.true) ≤
        (4*((k:ℝ)+2)^2)*CliqueWeights.growth x (CliqueWeights.mass w S) := by
    have hSD : Disjoint (S.filter fun u ↦ f u = Bool.false) (D.filter fun v ↦ f v = Bool.true) := by
      apply Finset.disjoint_left.2
      intro v hv hv'
      have h1 := (Finset.mem_filter.1 hv).2
      have h2 := (Finset.mem_filter.1 hv').2
      rw [h1] at h2
      contradiction
    have hS := CliqueWeights.mass_mono hw0 (Finset.filter_subset (fun u ↦ f u = Bool.false) S)
    have hD := CliqueWeights.mass_mono hw0 (Finset.filter_subset (fun v ↦ f v = Bool.true) D)
    have h := CliqueWeights.optimizer_cross_disjoint k G hw _ _ hSD hfree.cliqueFreeOn hx
      (hS.trans hs) (hD.trans ht)
    exact h.trans (mul_le_mul_of_nonneg_left
      (CliqueWeights.growth_mono hx (CliqueWeights.mass_nonneg hw0 _) (CliqueWeights.mass_nonneg hw0 _) hS) (by positivity))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (V → Bool))) fun f _ ↦ hpoint f
  rw [CliqueWeights.sum_colored_cross] at hsum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hn : 0 < (Fintype.card (V → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hn).1
  nlinarith only [hsum]

private noncomputable def CliqueWeights.edgeStateDecEqHere1 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private noncomputable abbrev CliqueWeights.TriangleState {V : Type u} (G : SimpleGraph V) :=
  {t : V × V × V // G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2}

private noncomputable def CliqueWeights.triangleStateFintype {V : Type u} [Fintype V] (G : SimpleGraph V) : Fintype (CliqueWeights.TriangleState G) :=
  Subtype.fintype _

private noncomputable def CliqueWeights.TriangleState.first {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : V := t.val.1

private noncomputable def CliqueWeights.TriangleState.second {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : V := t.val.2.1

private noncomputable def CliqueWeights.TriangleState.third {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : V := t.val.2.2

private lemma CliqueWeights.TriangleState.adj12 {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : G.Adj t.first t.second := t.property.1

private lemma CliqueWeights.TriangleState.adj13 {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : G.Adj t.first t.third := t.property.2.1

private lemma CliqueWeights.TriangleState.adj23 {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : G.Adj t.second t.third := t.property.2.2

private noncomputable def CliqueWeights.TriangleState.edge12 {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : CliqueWeights.EdgeState G := ⟨(t.first, t.second), t.adj12⟩

private noncomputable def CliqueWeights.TriangleState.edge13 {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : CliqueWeights.EdgeState G := ⟨(t.first, t.third), t.adj13⟩

private noncomputable def CliqueWeights.TriangleState.edge23 {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : CliqueWeights.EdgeState G := ⟨(t.second, t.third), t.adj23⟩

private noncomputable def CliqueWeights.TriangleState.swap {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : CliqueWeights.TriangleState G :=
  ⟨(t.second, t.first, t.third), t.adj12.symm, t.adj23, t.adj13⟩

private noncomputable def CliqueWeights.TriangleState.rotate {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : CliqueWeights.TriangleState G :=
  ⟨(t.second, t.third, t.first), t.adj23, t.adj12.symm, t.adj13.symm⟩

private noncomputable def CliqueWeights.TriangleState.swapEquiv {V : Type u} {G : SimpleGraph V} : CliqueWeights.TriangleState G ≃ CliqueWeights.TriangleState G where
  toFun := CliqueWeights.TriangleState.swap
  invFun := CliqueWeights.TriangleState.swap
  left_inv t := by cases t; rfl
  right_inv t := by cases t; rfl

private noncomputable def CliqueWeights.TriangleState.rotateEquiv {V : Type u} {G : SimpleGraph V} : CliqueWeights.TriangleState G ≃ CliqueWeights.TriangleState G where
  toFun := CliqueWeights.TriangleState.rotate
  invFun := CliqueWeights.TriangleState.rotate ∘ CliqueWeights.TriangleState.rotate
  left_inv t := by cases t; rfl
  right_inv t := by cases t; rfl

private noncomputable def CliqueWeights.TriangleState.weight {V : Type u} {G : SimpleGraph V} (w : V → ℝ) (t : CliqueWeights.TriangleState G) : ℝ :=
  w t.first * w t.second * w t.third

private lemma CliqueWeights.TriangleState.weight_pos {V : Type u} {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 < w u) (t : CliqueWeights.TriangleState G) :
    0 < CliqueWeights.TriangleState.weight w t := mul_pos (mul_pos (hw _) (hw _)) (hw _)

private lemma CliqueWeights.TriangleState.weight_swap {V : Type u} {G : SimpleGraph V} (w : V → ℝ) (t : CliqueWeights.TriangleState G) :
    CliqueWeights.TriangleState.weight w (CliqueWeights.TriangleState.swap t) = CliqueWeights.TriangleState.weight w t := by unfold CliqueWeights.TriangleState.weight CliqueWeights.TriangleState.swap CliqueWeights.TriangleState.first CliqueWeights.TriangleState.second CliqueWeights.TriangleState.third; ring

private lemma CliqueWeights.TriangleState.weight_rotate {V : Type u} {G : SimpleGraph V} (w : V → ℝ) (t : CliqueWeights.TriangleState G) :
    CliqueWeights.TriangleState.weight w (CliqueWeights.TriangleState.rotate t) = CliqueWeights.TriangleState.weight w t := by unfold CliqueWeights.TriangleState.weight CliqueWeights.TriangleState.rotate CliqueWeights.TriangleState.first CliqueWeights.TriangleState.second CliqueWeights.TriangleState.third; ring

private lemma CliqueWeights.TriangleState.sum_rotate {V : Type u} [Fintype V] {G : SimpleGraph V} (w : V → ℝ) (f : CliqueWeights.TriangleState G → ℝ) :
    (∑ t, CliqueWeights.TriangleState.weight w t * f (CliqueWeights.TriangleState.rotate t)) = ∑ t, CliqueWeights.TriangleState.weight w t * f t := by
  simpa only [CliqueWeights.TriangleState.rotateEquiv, Equiv.coe_fn_mk, CliqueWeights.TriangleState.weight_rotate] using CliqueWeights.TriangleState.rotateEquiv.sum_comp (fun t ↦ CliqueWeights.TriangleState.weight w t * f t)

private lemma CliqueWeights.TriangleState.sum_swap {V : Type u} [Fintype V] {G : SimpleGraph V} (w : V → ℝ) (f : CliqueWeights.TriangleState G → ℝ) :
    (∑ t, CliqueWeights.TriangleState.weight w t * f (CliqueWeights.TriangleState.swap t)) = ∑ t, CliqueWeights.TriangleState.weight w t * f t := by
  simpa only [CliqueWeights.TriangleState.swapEquiv, Equiv.coe_fn_mk, CliqueWeights.TriangleState.weight_swap] using CliqueWeights.TriangleState.swapEquiv.sum_comp (fun t ↦ CliqueWeights.TriangleState.weight w t * f t)

private lemma CliqueWeights.TriangleState.sum_eq {V : Type u} [Fintype V] {G : SimpleGraph V} (f : V → V → V → ℝ) :
    (∑ t : CliqueWeights.TriangleState G, f t.first t.second t.third) =
      ∑ u, ∑ v ∈ CliqueWeights.neighbors G u, ∑ z ∈ CliqueWeights.neighbors G u,
        if G.Adj v z then f u v z else 0 := by
  classical
  change (∑ t : {t : V × V × V // _}, f t.val.1 t.val.2.1 t.val.2.2) = _
  rw [← Finset.sum_subtype (Finset.univ.filter fun t : V × V × V ↦
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
    (by simp [CliqueWeights.mem_neighbors]) (fun t : V × V × V ↦ f t.1 t.2.1 t.2.2)]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, CliqueWeights.neighbors]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : G.Adj u v
  · simp only [huv, true_and, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro z _
    by_cases huz : G.Adj u z <;> simp [CliqueWeights.mem_neighbors, huz]
  · simp [CliqueWeights.mem_neighbors, huv]

private lemma CliqueWeights.TriangleState.sum_weight {V : Type u} [Fintype V] {G : SimpleGraph V} (w : V → ℝ) : (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t) = 6 * CliqueWeights.triangleMass G w := by
  simp only [CliqueWeights.TriangleState.weight]
  rw [CliqueWeights.TriangleState.sum_eq (fun u v z ↦ w u * w v * w z), CliqueWeights.triangleMass_eq_sum]
  simp only [CliqueWeights.triangleAt, CliqueWeights.commonMass_eq_sum, Finset.mul_sum, mul_ite, MulZeroClass.mul_zero, mul_assoc]

private lemma CliqueWeights.TriangleState.marginal {V : Type u} [Fintype V] {G : SimpleGraph V} (w : V → ℝ) (f : V → V → ℝ) :
    (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * f t.first t.second) =
      ∑ e : CliqueWeights.EdgeState G, w e.src * w e.dst * CliqueWeights.commonMass G w e.src e.dst * f e.src e.dst := by
  simp only [CliqueWeights.TriangleState.weight]
  rw [CliqueWeights.TriangleState.sum_eq (fun u v z ↦ w u * w v * w z * f u v), CliqueWeights.EdgeState.sum_eq (fun u v ↦ w u * w v * CliqueWeights.commonMass G w u v * f u v)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [CliqueWeights.commonMass_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, MulZeroClass.mul_zero, MulZeroClass.zero_mul]

private noncomputable def CliqueWeights.TriangleState.flip {V : Type u} {G : SimpleGraph V} (t : CliqueWeights.TriangleState G) : CliqueWeights.TriangleState G :=
  ⟨(t.first, t.third, t.second), t.adj13, t.adj12, t.adj23.symm⟩

private noncomputable def CliqueWeights.TriangleState.flipEquiv {V : Type u} {G : SimpleGraph V} : CliqueWeights.TriangleState G ≃ CliqueWeights.TriangleState G where
  toFun := CliqueWeights.TriangleState.flip
  invFun := CliqueWeights.TriangleState.flip
  left_inv t := by cases t; rfl
  right_inv t := by cases t; rfl

private lemma CliqueWeights.TriangleState.weight_flip {V : Type u} {G : SimpleGraph V} (w : V → ℝ) (t : CliqueWeights.TriangleState G) :
    CliqueWeights.TriangleState.weight w (CliqueWeights.TriangleState.flip t) = CliqueWeights.TriangleState.weight w t := by unfold CliqueWeights.TriangleState.weight CliqueWeights.TriangleState.flip CliqueWeights.TriangleState.first CliqueWeights.TriangleState.second CliqueWeights.TriangleState.third; ring

private lemma CliqueWeights.TriangleState.sum_flip {V : Type u} [Fintype V] {G : SimpleGraph V} (w : V → ℝ) (f : CliqueWeights.TriangleState G → ℝ) :
    (∑ t, CliqueWeights.TriangleState.weight w t * f (CliqueWeights.TriangleState.flip t)) = ∑ t, CliqueWeights.TriangleState.weight w t * f t := by
  simpa only [CliqueWeights.TriangleState.flipEquiv, Equiv.coe_fn_mk, CliqueWeights.TriangleState.weight_flip] using
    CliqueWeights.TriangleState.flipEquiv.sum_comp (fun t ↦ CliqueWeights.TriangleState.weight w t * f t)

private noncomputable abbrev CliqueWeights.TriangleState.CornerPairs {V : Type u} (G : SimpleGraph V) :=
  {p : CliqueWeights.EdgeState G × CliqueWeights.EdgeState G // p.1.src = p.2.src ∧ G.Adj p.1.dst p.2.dst}

private noncomputable def CliqueWeights.TriangleState.cornerEquiv {V : Type u} {G : SimpleGraph V} : CliqueWeights.TriangleState G ≃ CliqueWeights.TriangleState.CornerPairs G where
  toFun t := ⟨(t.edge12, t.edge13), rfl, t.adj23⟩
  invFun p := ⟨(p.val.1.src, p.val.1.dst, p.val.2.dst), p.val.1.adj,
    by rw [p.property.1]; exact p.val.2.adj, p.property.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact Prod.ext p.property.1 rfl

private lemma CliqueWeights.TriangleState.corner_sum {V : Type u} [Fintype V] {G : SimpleGraph V} (w : V → ℝ) (f : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G → ℝ) :
    (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * f t.edge12 t.edge13) =
      ∑ e : CliqueWeights.EdgeState G, ∑ z : CliqueWeights.EdgeState G,
        if e.src = z.src ∧ G.Adj e.dst z.dst
          then w e.src * w e.dst * w z.dst * f e z else 0 := by
  classical
  calc
    _ = ∑ p : CliqueWeights.TriangleState.CornerPairs G, w p.val.1.src * w p.val.1.dst * w p.val.2.dst * f p.val.1 p.val.2 :=
      (CliqueWeights.TriangleState.cornerEquiv.sum_comp (fun p ↦ w p.val.1.src * w p.val.1.dst * w p.val.2.dst * f p.val.1 p.val.2))
    _ = ∑ p : CliqueWeights.EdgeState G × CliqueWeights.EdgeState G,
        if p.1.src = p.2.src ∧ G.Adj p.1.dst p.2.dst
          then w p.1.src * w p.1.dst * w p.2.dst * f p.1 p.2 else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : CliqueWeights.EdgeState G × CliqueWeights.EdgeState G ↦
          p.1.src = p.2.src ∧ G.Adj p.1.dst p.2.dst) (by simp)
        (fun p ↦ w p.1.src * w p.1.dst * w p.2.dst * f p.1 p.2), Finset.sum_filter]
    _ = _ := Fintype.sum_prod_type _

private lemma CliqueWeights.TriangleState.sum_edge_permutations {V : Type u} [Fintype V] {G : SimpleGraph V} (w : V → ℝ) (g : CliqueWeights.EdgeState G → ℝ) :
    (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge12.rev) = (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge12) ∧
    (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge13) = (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge12) ∧
    (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge13.rev) = (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge12) ∧
    (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge23) = (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge12) ∧
    (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge23.rev) = (∑ t, CliqueWeights.TriangleState.weight w t * g t.edge12) := by
  refine ⟨CliqueWeights.TriangleState.sum_swap w (fun t ↦ g t.edge12), CliqueWeights.TriangleState.sum_flip w (fun t ↦ g t.edge12), ?_,
    CliqueWeights.TriangleState.sum_rotate w (fun t ↦ g t.edge12), ?_⟩
  · exact (CliqueWeights.TriangleState.sum_rotate w (fun t ↦ g (CliqueWeights.TriangleState.rotate t).edge12)).trans (CliqueWeights.TriangleState.sum_rotate w (fun t ↦ g t.edge12))
  · exact (CliqueWeights.TriangleState.sum_rotate w (fun t ↦ g (CliqueWeights.TriangleState.swap t).edge12)).trans (CliqueWeights.TriangleState.sum_swap w (fun t ↦ g t.edge12))

private noncomputable def CliqueWeights.edgeStateDecEqHere2 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private lemma CliqueWeights.sum_injective_le {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    (f : I → J) (hf : Function.Injective f) (g : J → ℝ) (hg : ∀ j, 0 ≤ g j) :
    (∑ i, g (f i)) ≤ ∑ j, g j := by
  classical
  calc
    _ = ∑ j ∈ Finset.univ.image f, g j := (Finset.sum_image (fun _ _ _ _ h ↦ hf h)).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg hg

private def CliqueWeights.EdgeProjection {U V : Type*}
    (H : SimpleGraph U) (G : SimpleGraph V) («π» : U → V) : Prop :=
  (∀ a b, H.Adj a b → G.Adj («π» a) («π» b)) ∧
  (∀ a b c d, H.Adj a b → H.Adj c d → «π» a = «π» c → «π» b = «π» d → a = c ∧ b = d)

private theorem CliqueWeights.EdgeProjection.map_adj {U V : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») :
    ∀ a b, H.Adj a b → G.Adj («π» a) («π» b) := h.1

private theorem CliqueWeights.EdgeProjection.inj {U V : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») :
    ∀ a b c d, H.Adj a b → H.Adj c d → «π» a = «π» c → «π» b = «π» d → a = c ∧ b = d := h.2

private noncomputable def CliqueWeights.EdgeProjection.edgeMap {V : Type u} {U : Type v} {H : SimpleGraph U} {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») (e : CliqueWeights.EdgeState H) : CliqueWeights.EdgeState G :=
  ⟨(«π» e.src, «π» e.dst), h.map_adj _ _ e.adj⟩

private lemma CliqueWeights.EdgeProjection.edgeMap_injective {V : Type u} {U : Type v} {H : SimpleGraph U} {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») : Function.Injective h.edgeMap := by
  intro e f hef
  have heq := congrArg Subtype.val hef
  have hpair := h.inj e.src e.dst f.src f.dst e.adj f.adj
    (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  exact Subtype.ext (Prod.ext hpair.1 hpair.2)

private lemma CliqueWeights.EdgeProjection.mass_image_le {V : Type u} {U : Type v} {«π» : U → V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (A : Finset U) :
    CliqueWeights.mass w (A.image «π») ≤ CliqueWeights.mass (w ∘ «π») A := by
  classical
  exact Finset.sum_image_le_of_nonneg (fun _ _ ↦ hw _)

private lemma CliqueWeights.EdgeProjection.crossMass_edge_sum {U : Type v} [Fintype U] (H : SimpleGraph U) (w : U → ℝ) (A B : Finset U) :
    CliqueWeights.crossMass H w A B =
      ∑ e : CliqueWeights.EdgeState H, if e.src ∈ A ∧ e.dst ∈ B then w e.src * w e.dst else 0 := by
  classical
  rw [CliqueWeights.EdgeState.sum_eq (fun a b ↦ if a ∈ A ∧ b ∈ B then w a * w b else 0)]
  have heq : (∑ a, ∑ b ∈ CliqueWeights.neighbors H a, if a ∈ A ∧ b ∈ B then w a * w b else 0) =
      ∑ a, if a ∈ A then (∑ b, if b ∈ B then if H.Adj a b then w a * w b else 0 else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ A
    · simp only [ha, true_and, ↓reduceIte, CliqueWeights.neighbors, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ B <;> simp [CliqueWeights.mem_neighbors, hb]
    · simp [CliqueWeights.mem_neighbors, ha]
  rw [heq]
  simp [CliqueWeights.mem_neighbors, CliqueWeights.crossMass]

private lemma CliqueWeights.EdgeProjection.crossMass_le {V : Type u} [Fintype V] {U : Type v} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (A B : Finset U) :
    CliqueWeights.crossMass H (w ∘ «π») A B ≤ CliqueWeights.crossMass G w (A.image «π») (B.image «π») := by
  classical
  rw [CliqueWeights.EdgeProjection.crossMass_edge_sum, CliqueWeights.EdgeProjection.crossMass_edge_sum]
  calc
    _ ≤ ∑ e : CliqueWeights.EdgeState H,
        if (h.edgeMap e).src ∈ A.image «π» ∧ (h.edgeMap e).dst ∈ B.image «π»
          then w (h.edgeMap e).src * w (h.edgeMap e).dst else 0 := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : e.src ∈ A ∧ e.dst ∈ B
      · have hi : (h.edgeMap e).src ∈ A.image «π» ∧ (h.edgeMap e).dst ∈ B.image «π» :=
          ⟨Finset.mem_image.2 ⟨e.src, he.1, rfl⟩, Finset.mem_image.2 ⟨e.dst, he.2, rfl⟩⟩
        simp only [he, hi]
        exact le_rfl
      · simp only [he, ↓reduceIte]
        split_ifs
        · exact mul_nonneg (hw _) (hw _)
        · exact le_rfl
    _ ≤ _ := CliqueWeights.sum_injective_le h.edgeMap h.edgeMap_injective
      (fun e ↦ if e.src ∈ A.image «π» ∧ e.dst ∈ B.image «π» then w e.src * w e.dst else 0)
      (fun e ↦ by split_ifs; exact mul_nonneg (hw _) (hw _); exact le_rfl)

private lemma CliqueWeights.EdgeProjection.crossBound {V : Type u} [Fintype V] {U : Type v} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {C : ℝ} (hC : 0 ≤ C) (hc : CliqueWeights.CrossBound G w C) : CliqueWeights.CrossBound H (w ∘ «π») C := by
  classical
  intro x hx A B hA hB
  have hAi := CliqueWeights.EdgeProjection.mass_image_le («π» := «π») hw A
  have hBi := CliqueWeights.EdgeProjection.mass_image_le («π» := «π») hw B
  exact (h.crossMass_le hw A B).trans ((hc x hx _ _ (hAi.trans hA) (hBi.trans hB)).trans
    (mul_le_mul_of_nonneg_left (CliqueWeights.growth_mono hx (CliqueWeights.mass_nonneg hw _) (CliqueWeights.mass_nonneg (fun u ↦ hw («π» u)) _) hAi) hC))

private lemma CliqueWeights.EdgeProjection.edgeMass_le {V : Type u} [Fintype V] {U : Type v} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    CliqueWeights.edgeMass H (w ∘ «π») ≤ CliqueWeights.edgeMass G w := by
  classical
  have hsum : (∑ e : CliqueWeights.EdgeState H, w («π» e.src) * w («π» e.dst)) ≤
      ∑ e : CliqueWeights.EdgeState G, w e.src * w e.dst :=
    CliqueWeights.sum_injective_le h.edgeMap h.edgeMap_injective (fun e ↦ w e.src * w e.dst)
      (fun e ↦ mul_nonneg (hw _) (hw _))
  unfold CliqueWeights.edgeMass
  rw [CliqueWeights.EdgeProjection.crossMass_edge_sum, CliqueWeights.EdgeProjection.crossMass_edge_sum]
  simpa only [Finset.mem_univ, true_and, ↓reduceIte, Function.comp_apply] using
    div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)

private lemma CliqueWeights.EdgeProjection.neighbor_injective {V : Type u} {U : Type v} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») (a : U) :
    Set.InjOn «π» (CliqueWeights.neighbors H a) := by
  intro b hb c hc heq
  exact (h.inj a b a c ((CliqueWeights.mem_neighbors _ _ _).1 hb) ((CliqueWeights.mem_neighbors _ _ _).1 hc) rfl heq).2

private lemma CliqueWeights.EdgeProjection.neighborhood_image {V : Type u} [Fintype V] {U : Type v} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») (a : U) :
    (CliqueWeights.neighbors H a).image «π» ⊆ CliqueWeights.neighbors G («π» a) := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
  exact (CliqueWeights.mem_neighbors _ _ _).2 (h.map_adj _ _ ((CliqueWeights.mem_neighbors _ _ _).1 hc))

private lemma CliqueWeights.EdgeProjection.neighborMass_le {V : Type u} [Fintype V] {U : Type v} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} {«π» : U → V} (h : CliqueWeights.EdgeProjection H G «π») {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (a : U) :
    CliqueWeights.neighborMass H (w ∘ «π») a ≤ CliqueWeights.neighborMass G w («π» a) := by
  classical
  calc
    _ = CliqueWeights.mass w ((CliqueWeights.neighbors H a).image «π») := (Finset.sum_image (h.neighbor_injective a)).symm
    _ ≤ _ := CliqueWeights.mass_mono hw (h.neighborhood_image a)

private noncomputable def CliqueWeights.edgeStateDecEqHere3 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private noncomputable def CliqueWeights.Splitting.graph {V : Type u} {G : SimpleGraph V} (F : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G)
    (hF : ∀ e, (F e).src = e.src) (good : CliqueWeights.EdgeState G → Prop) : SimpleGraph (CliqueWeights.EdgeState G) where
  Adj a b := ∃ e, good e ∧ good e.rev ∧ F e = a ∧ F e.rev = b
  symm := ⟨by
    rintro a b ⟨e, he, hr, ha, hb⟩
    exact ⟨e.rev, hr, by simpa [CliqueWeights.EdgeState.rev_rev] using he, hb, by simpa [CliqueWeights.EdgeState.rev_rev] using ha⟩⟩
  loopless := ⟨by
    rintro a ⟨e, he, hr, ha, hb⟩
    have heq : e.src = e.dst := by
      calc
        e.src = (F e).src := (hF e).symm
        _ = (F e.rev).src := congrArg CliqueWeights.EdgeState.src (ha.trans hb.symm)
        _ = e.dst := hF e.rev
    exact e.adj.ne heq⟩

private lemma CliqueWeights.Splitting.projection {V : Type u} {G : SimpleGraph V} (F : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G)
    (hF : ∀ e, (F e).src = e.src) (good : CliqueWeights.EdgeState G → Prop) :
    CliqueWeights.EdgeProjection (CliqueWeights.Splitting.graph F hF good) G CliqueWeights.EdgeState.src := by
  have endpoints {a b : CliqueWeights.EdgeState G} {e : CliqueWeights.EdgeState G} (ha : F e = a) (hb : F e.rev = b) :
      a.src = e.src ∧ b.src = e.dst :=
    ⟨by rw [← ha, hF], by rw [← hb, hF]; rfl⟩
  constructor
  · rintro a b ⟨e, _, _, ha, hb⟩
    obtain ⟨hs, ht⟩ := endpoints ha hb
    rw [hs, ht]
    exact e.adj
  · rintro a b c d ⟨e, _, _, ha, hb⟩ ⟨f, _, _, hc, hd⟩ hac hbd
    obtain ⟨he1, he2⟩ := endpoints ha hb
    obtain ⟨hf1, hf2⟩ := endpoints hc hd
    have hef : e = f := Subtype.ext (Prod.ext (he1.symm.trans (hac.trans hf1))
      (he2.symm.trans (hbd.trans hf2)))
    subst f
    exact ⟨ha.symm.trans hc, hb.symm.trans hd⟩

private lemma CliqueWeights.Splitting.neighborMass_le {V : Type u} [Fintype V] {G : SimpleGraph V} (w : V → ℝ) (F : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G)
    (hF : ∀ e, (F e).src = e.src) (good : CliqueWeights.EdgeState G → Prop)
    (K : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G → ℝ) (hK0 : ∀ a e, 0 ≤ K a e)
    (hK1 : ∀ a, ∑ e, K a e = 1) {L : ℝ} (hL : 0 ≤ L)
    (hadm : ∀ e, good e → w e.dst ≤ L * K (F e) e) (a : CliqueWeights.EdgeState G) :
    CliqueWeights.neighborMass (CliqueWeights.Splitting.graph F hF good) (w ∘ CliqueWeights.EdgeState.src) a ≤ L := by
  classical
  let H := CliqueWeights.Splitting.graph F hF good
  let N := ↑(CliqueWeights.neighbors H a)
  have hproj := CliqueWeights.Splitting.projection F hF good
  let f : N → CliqueWeights.EdgeState G := fun b ↦
    ⟨(a.src, b.val.src), hproj.map_adj _ _ ((CliqueWeights.mem_neighbors _ _ _).1 b.property)⟩
  have hf : Function.Injective f := by
    intro b c heq
    apply Subtype.ext
    apply hproj.neighbor_injective a b.property c.property
    exact congrArg (fun e : CliqueWeights.EdgeState G ↦ e.dst) heq
  have hle (b : N) : w b.val.src ≤ L * K a (f b) := by
    obtain ⟨e, he, _, ha, hb⟩ := (CliqueWeights.mem_neighbors H a b.val).1 b.property
    have hef : f b = e := by
      apply Subtype.ext
      apply Prod.ext
      · exact (congrArg CliqueWeights.EdgeState.src ha).symm.trans (hF e)
      · exact (congrArg CliqueWeights.EdgeState.src hb).symm.trans (hF e.rev)
    rw [hef, ← ha]
    have hd : b.val.src = e.dst := (congrArg CliqueWeights.EdgeState.src hb).symm.trans (hF e.rev)
    simpa only [hd] using hadm e he
  calc
    _ = ∑ b : N, w b.val.src := (Finset.sum_coe_sort (CliqueWeights.neighbors H a) (fun b ↦ w b.src)).symm
    _ ≤ ∑ b : N, L * K a (f b) := Finset.sum_le_sum (fun b _ ↦ hle b)
    _ = L * ∑ b : N, K a (f b) := (Finset.mul_sum _ _ _).symm
    _ ≤ L * ∑ e, K a e := mul_le_mul_of_nonneg_left (CliqueWeights.sum_injective_le f hf (K a) (hK0 a)) hL
    _ = L := by rw [hK1, mul_one]

private noncomputable def CliqueWeights.Splitting.Survives {V : Type u} {G : SimpleGraph V} (F : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) (good : CliqueWeights.EdgeState G → Prop)
    (t : CliqueWeights.TriangleState G) : Prop :=
  F t.edge12 = F t.edge13 ∧
  F t.edge12.rev = F t.edge23 ∧
  F t.edge13.rev = F t.edge23.rev ∧
  good t.edge12 ∧ good t.edge12.rev ∧ good t.edge13 ∧ good t.edge13.rev ∧
  good t.edge23 ∧ good t.edge23.rev

private lemma CliqueWeights.Splitting.triangleMass_surviving_le {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (F : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) (hF : ∀ e, (F e).src = e.src)
    (good : CliqueWeights.EdgeState G → Prop) :
    (∑ t : CliqueWeights.TriangleState G, if CliqueWeights.Splitting.Survives F good t then CliqueWeights.TriangleState.weight w t else 0) ≤
      6 * CliqueWeights.triangleMass (CliqueWeights.Splitting.graph F hF good) (w ∘ CliqueWeights.EdgeState.src) := by
  classical
  let H := CliqueWeights.Splitting.graph F hF good
  let S := {t : CliqueWeights.TriangleState G // CliqueWeights.Splitting.Survives F good t}
  let f : S → CliqueWeights.TriangleState H := fun t ↦
    ⟨(F t.val.edge12, F t.val.edge12.rev, F t.val.edge13.rev),
      ⟨t.val.edge12, t.property.2.2.2.1, t.property.2.2.2.2.1, rfl, rfl⟩,
      ⟨t.val.edge13, t.property.2.2.2.2.2.1, t.property.2.2.2.2.2.2.1, t.property.1.symm, rfl⟩,
      ⟨t.val.edge23, t.property.2.2.2.2.2.2.2.1, t.property.2.2.2.2.2.2.2.2,
        t.property.2.1.symm, t.property.2.2.1.symm⟩⟩
  have coords (t : S) :
      (f t).first.src = t.val.first ∧ (f t).second.src = t.val.second ∧
        (f t).third.src = t.val.third := by
    change (F t.val.edge12).src = _ ∧ (F t.val.edge12.rev).src = _ ∧ (F t.val.edge13.rev).src = _
    simp only [hF]
    exact ⟨rfl, rfl, rfl⟩
  have hf : Function.Injective f := by
    intro t s hts
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact (coords t).1.symm.trans ((congrArg (fun a : CliqueWeights.TriangleState H ↦ a.first.src) hts).trans (coords s).1)
    · apply Prod.ext
      · exact (coords t).2.1.symm.trans ((congrArg (fun a : CliqueWeights.TriangleState H ↦ a.second.src) hts).trans (coords s).2.1)
      · exact (coords t).2.2.symm.trans ((congrArg (fun a : CliqueWeights.TriangleState H ↦ a.third.src) hts).trans (coords s).2.2)
  calc
    _ = ∑ t : S, CliqueWeights.TriangleState.weight w t.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = ∑ t : S, CliqueWeights.TriangleState.weight (w ∘ CliqueWeights.EdgeState.src) (f t) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [CliqueWeights.TriangleState.weight, Function.comp_apply, (coords t).1, (coords t).2.1, (coords t).2.2]
    _ ≤ ∑ t : CliqueWeights.TriangleState H, CliqueWeights.TriangleState.weight (w ∘ CliqueWeights.EdgeState.src) t :=
      CliqueWeights.sum_injective_le f hf _ (fun t ↦ mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _))
    _ = _ := CliqueWeights.TriangleState.sum_weight _

private noncomputable def CliqueWeights.edgeStateDecEqHere4 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private noncomputable def CliqueWeights.enlarge {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (t : ℝ) (A : Finset V) : Finset V :=
  A ∪ Finset.univ.filter (fun y ↦ t ≤ CliqueWeights.mass w (A ∩ CliqueWeights.neighbors G y))

private noncomputable def CliqueWeights.reach {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (t : ℝ) (v : V) : ℕ → Finset V
  | 0 => CliqueWeights.neighbors G v
  | n+1 => CliqueWeights.enlarge G w t (CliqueWeights.reach G w t v n)

private lemma CliqueWeights.subset_enlarge {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (t : ℝ) (A : Finset V) :
    A ⊆ CliqueWeights.enlarge G w t A := Finset.subset_union_left

private lemma CliqueWeights.not_mem_enlarge {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (t : ℝ) (A : Finset V)
    {y : V} (hy : y ∉ CliqueWeights.enlarge G w t A) :
    y ∉ A ∧ CliqueWeights.mass w (A ∩ CliqueWeights.neighbors G y) < t := by
  simpa [CliqueWeights.mem_neighbors, CliqueWeights.enlarge, not_or, not_le] using hy

private lemma CliqueWeights.enlarge_mass {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {L t : ℝ} (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ L) (ht : 0 < t) (A : Finset V) :
    CliqueWeights.mass w (CliqueWeights.enlarge G w t A) ≤ (1 + L / t) * CliqueWeights.mass w A := by
  let B := Finset.univ.filter (fun y ↦ t ≤ CliqueWeights.mass w (A ∩ CliqueWeights.neighbors G y))
  have hm : t * CliqueWeights.mass w B ≤ L * CliqueWeights.mass w A := by
    calc
      _ = ∑ y ∈ B, w y * t := by rw [← Finset.sum_mul]; exact mul_comm _ _
      _ ≤ ∑ y ∈ B, w y * CliqueWeights.mass w (A ∩ CliqueWeights.neighbors G y) := by
        exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hy).2 (hw y)
      _ ≤ ∑ y, w y * CliqueWeights.mass w (A ∩ CliqueWeights.neighbors G y) := by
        exact Finset.sum_le_univ_sum_of_nonneg (fun y ↦ mul_nonneg (hw y) (CliqueWeights.mass_nonneg hw _))
      _ = CliqueWeights.crossMass G w Finset.univ A := (CliqueWeights.crossMass_factor G w Finset.univ A).symm
      _ = ∑ y ∈ A, w y * CliqueWeights.neighborMass G w y := CliqueWeights.crossMass_all_left G w A
      _ ≤ ∑ y ∈ A, w y * L := Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hL y) (hw y)
      _ = L * CliqueWeights.mass w A := by rw [← Finset.sum_mul]; exact mul_comm _ _
  have hB : CliqueWeights.mass w B ≤ L / t * CliqueWeights.mass w A := by
    calc
      _ ≤ L * CliqueWeights.mass w A / t := (le_div_iff₀ ht).2 (by nlinarith)
      _ = _ := by ring
  have hu := CliqueWeights.mass_union_le hw A B
  change CliqueWeights.mass w (A ∪ B) ≤ _
  nlinarith

private lemma CliqueWeights.reach_mass {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {L t : ℝ} (hL0 : 0 ≤ L) (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ L) (ht : 0 < t)
    (v : V) (n : ℕ) : CliqueWeights.mass w (CliqueWeights.reach G w t v n) ≤ (1 + L / t) ^ n * CliqueWeights.neighborMass G w v := by
  have hfac : 0 ≤ 1 + L / t := by positivity
  induction n with
  | zero => simp [CliqueWeights.mem_neighbors, CliqueWeights.reach, CliqueWeights.neighborMass]
  | succ n ih =>
    exact (CliqueWeights.enlarge_mass G hw hL ht _).trans (by
      have h := mul_le_mul_of_nonneg_left ih hfac
      simpa only [pow_succ', mul_assoc] using h)

private lemma CliqueWeights.reach_mass_exp {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {x : ℝ} (hx : 32 ≤ x) (hL : ∀ v, CliqueWeights.neighborMass G w v ≤ Real.exp x)
    {n : ℕ} (hn : (n : ℝ) ≤ 2 * x) (v : V) :
    CliqueWeights.mass w (CliqueWeights.reach G w (CliqueBound.Numerical.threshold x) v n) ≤ Real.exp (20 * x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have ht := CliqueBound.Numerical.threshold_pos hx0
  have hfac : 0 ≤ 1 + Real.exp x / CliqueBound.Numerical.threshold x := by positivity
  have hfacn := pow_le_pow_left₀ hfac (CliqueBound.Numerical.growth_factor_le hx) n
  calc
    _ ≤ (1 + Real.exp x / CliqueBound.Numerical.threshold x) ^ n * CliqueWeights.neighborMass G w v :=
      CliqueWeights.reach_mass G hw (Real.exp_pos x).le hL ht v n
    _ ≤ Real.exp (4 * x) ^ n * Real.exp x :=
      mul_le_mul hfacn (hL v) (CliqueWeights.neighborMass_nonneg G hw v) (by positivity)
    _ = Real.exp ((n : ℝ) * (4 * x) + x) := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

private lemma CliqueWeights.growth_le_of_lower {x Y s : ℝ} (hx : 1 ≤ x) (hs : 1 / x ≤ s) :
    CliqueWeights.growth Y s ≤ s * (Y + Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < s := (one_div_pos.2 hx0).trans_le hs
  have hrec : 1 / s ≤ x := by
    apply (div_le_iff₀ hs0).2
    have h := (div_le_iff₀ hx0).1 hs
    nlinarith
  have hl := Real.log_le_log (one_div_pos.2 hs0) hrec
  have hm : Max.max 0 (Real.log (1 / s)) ≤ Real.log x := max_le (Real.log_nonneg hx) hl
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hs0.le

private noncomputable def CliqueWeights.badSet {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (S : V → Finset V)
    (b : ℝ) (v : V) : Finset V :=
  (CliqueWeights.neighbors G v).filter (fun u ↦ b < CliqueWeights.mass w (S v ∩ CliqueWeights.neighbors G u))

private lemma CliqueWeights.badSet_subset {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (S : V → Finset V)
    (b : ℝ) (v : V) : CliqueWeights.badSet G w S b v ⊆ CliqueWeights.neighbors G v := Finset.filter_subset _ _

private lemma CliqueWeights.badSet_mass_bound {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ u, 0 ≤ w u)
    {C Y : ℝ} (hCross : CliqueWeights.CrossBound G w C) (hY : 1 ≤ Y)
    (S : V → Finset V) (b : ℝ) (v : V)
    (hv : CliqueWeights.neighborMass G w v ≤ Real.exp Y) (hS : CliqueWeights.mass w (S v) ≤ Real.exp Y) :
    b * CliqueWeights.mass w (CliqueWeights.badSet G w S b v) ≤ C * CliqueWeights.growth Y (CliqueWeights.neighborMass G w v) := by
  calc
    _ = ∑ u ∈ CliqueWeights.badSet G w S b v, w u * b := by rw [← Finset.sum_mul]; exact mul_comm _ _
    _ ≤ ∑ u ∈ CliqueWeights.badSet G w S b v, w u * CliqueWeights.mass w (S v ∩ CliqueWeights.neighbors G u) := by
      exact Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ((Finset.mem_filter.1 hu).2.le) (hw u)
    _ ≤ ∑ u ∈ CliqueWeights.neighbors G v, w u * CliqueWeights.mass w (S v ∩ CliqueWeights.neighbors G u) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (CliqueWeights.badSet_subset G w S b v)
        (fun u _ _ ↦ mul_nonneg (hw u) (CliqueWeights.mass_nonneg hw _))
    _ = CliqueWeights.crossMass G w (CliqueWeights.neighbors G v) (S v) := (CliqueWeights.crossMass_factor _ _ _ _).symm
    _ ≤ _ := hCross Y hY _ _ hv hS

private lemma CliqueWeights.conditional_bad_bound {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ u, 0 ≤ w u)
    {C x k : ℝ} (hC : 0 ≤ C) (hx : 1 ≤ x) (hk : 0 ≤ k)
    (hCross : CliqueWeights.CrossBound G w C) (v : V) (B : Finset V) (hB : B ⊆ CliqueWeights.neighbors G v)
    (hs : 1 / x ≤ CliqueWeights.neighborMass G w v) (hL : CliqueWeights.neighborMass G w v ≤ Real.exp x)
    (hh : CliqueWeights.neighborMass G w v / x ≤ CliqueWeights.triangleAt G w v)
    (hb : CliqueWeights.mass w B ≤ k * CliqueWeights.neighborMass G w v) :
    CliqueWeights.crossMass G w B (CliqueWeights.neighbors G v) ≤
      (2 * C * x ^ 2 * (k + x * Real.exp (-x))) * CliqueWeights.triangleAt G w v := by
  have hx0 : 0 < x := by linarith
  have hxsv : 1 ≤ x * CliqueWeights.neighborMass G w v := by
    have := (div_le_iff₀ hx0).1 hs
    nlinarith
  have hhh : CliqueWeights.neighborMass G w v ≤ x * CliqueWeights.triangleAt G w v := by
    have := (div_le_iff₀ hx0).1 hh
    nlinarith
  have he : Real.exp (-x) ≤ x * Real.exp (-x) * CliqueWeights.neighborMass G w v := by
    nlinarith [mul_le_mul_of_nonneg_left hxsv (Real.exp_pos (-x)).le]
  have hf : 0 ≤ 2 * C * x := by positivity
  have hf' : 0 ≤ 2 * C * x * (k + x * Real.exp (-x)) := by positivity
  calc
    _ ≤ C * CliqueWeights.growth x (CliqueWeights.mass w B) := hCross x hx _ _ ((CliqueWeights.mass_mono hw hB).trans hL) hL
    _ ≤ C * (2 * x * (CliqueWeights.mass w B + Real.exp (-x))) :=
      mul_le_mul_of_nonneg_left (CliqueWeights.growth_le_twice hx (CliqueWeights.mass_nonneg hw B)) hC
    _ = (2 * C * x) * (CliqueWeights.mass w B + Real.exp (-x)) := by ring
    _ ≤ (2 * C * x) * (k * CliqueWeights.neighborMass G w v +
        x * Real.exp (-x) * CliqueWeights.neighborMass G w v) :=
      mul_le_mul_of_nonneg_left (add_le_add hb he) hf
    _ = (2 * C * x * (k + x * Real.exp (-x))) * CliqueWeights.neighborMass G w v := by ring
    _ ≤ (2 * C * x * (k + x * Real.exp (-x))) * (x * CliqueWeights.triangleAt G w v) :=
      mul_le_mul_of_nonneg_left hhh hf'
    _ = _ := by ring

private lemma CliqueWeights.reach_bad_mass {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ u, 0 ≤ w u)
    {C x : ℝ} (hC : 0 ≤ C) (hCross : CliqueWeights.CrossBound G w C) (hx : 32 ≤ x)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    {n : ℕ} (hn : (n : ℝ) ≤ 2 * x) {v : V} (hv : (CliqueWeights.neighbors G v).Nonempty) :
    CliqueWeights.mass w (CliqueWeights.badSet G w (fun u ↦ CliqueWeights.reach G w (CliqueBound.Numerical.threshold x) u n) (x ^ 8) v) ≤
      (21 * C / x ^ 6) * CliqueWeights.neighborMass G w v := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hY : 1 ≤ 20 * x ^ 2 := by nlinarith
  have hxY : x ≤ 20 * x ^ 2 := by nlinarith
  have hs := CliqueWeights.neighborMass_ge_of_commonMass G hw hc hv
  have hS := CliqueWeights.reach_mass_exp G hw hx hL hn v
  have hm := CliqueWeights.badSet_mass_bound G hw hCross hY
    (fun u ↦ CliqueWeights.reach G w (CliqueBound.Numerical.threshold x) u n) (x ^ 8) v
    ((hL v).trans (Real.exp_le_exp.2 hxY)) hS
  have hg := CliqueWeights.growth_le_of_lower (Y := 20 * x ^ 2) hx1 hs
  have hlog : Real.log x ≤ x ^ 2 := by
    have := Real.log_le_self hx0.le
    nlinarith
  have hgs : CliqueWeights.growth (20 * x ^ 2) (CliqueWeights.neighborMass G w v) ≤
      CliqueWeights.neighborMass G w v * (21 * x ^ 2) := by
    apply hg.trans
    apply mul_le_mul_of_nonneg_left _ (CliqueWeights.neighborMass_nonneg G hw v)
    linarith
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hgs hC)
  calc
    _ ≤ C * (CliqueWeights.neighborMass G w v * (21 * x ^ 2)) / x ^ 8 := by
      apply (le_div_iff₀ (pow_pos hx0 8)).2
      nlinarith [hm']
    _ = _ := by field_simp [hx0.ne']

private noncomputable def CliqueWeights.exceptionalConstant (C : ℝ) : ℝ := 42 * C ^ 2 + 2 * C

private noncomputable def CliqueWeights.entropyConstant (C : ℝ) : ℝ := 10 + CliqueWeights.exceptionalConstant C

private noncomputable def CliqueWeights.smoothingConstant (C : ℝ) : ℝ := 2 * Real.sqrt (CliqueWeights.entropyConstant C + 1)

private lemma CliqueWeights.exceptionalConstant_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ CliqueWeights.exceptionalConstant C := by
  unfold CliqueWeights.exceptionalConstant
  positivity

private lemma CliqueWeights.reach_bad_cross {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ u, 0 ≤ w u)
    {C x : ℝ} (hC : 0 ≤ C) (hCross : CliqueWeights.CrossBound G w C) (hx : 32 ≤ x)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    {n : ℕ} (hn : (n : ℝ) ≤ 2 * x) (v : V) :
    CliqueWeights.crossMass G w (CliqueWeights.badSet G w (fun u ↦ CliqueWeights.reach G w (CliqueBound.Numerical.threshold x) u n) (x ^ 8) v)
      (CliqueWeights.neighbors G v) ≤ (CliqueWeights.exceptionalConstant C / x ^ 4) * CliqueWeights.triangleAt G w v := by
  have hx0 : 0 < x := by linarith
  by_cases hv : (CliqueWeights.neighbors G v).Nonempty
  · have hbad := CliqueWeights.reach_bad_mass G hw hC hCross hx hL hc hn hv
    have hcond := CliqueWeights.conditional_bad_bound G hw hC (show 1 ≤ x by linarith)
      (show 0 ≤ 21 * C / x ^ 6 by positivity) hCross v _
      (CliqueWeights.badSet_subset G w _ _ v) (CliqueWeights.neighborMass_ge_of_commonMass G hw hc hv) (hL v)
      (by simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using CliqueWeights.triangleAt_ge_of_commonMass G hw hc v)
      hbad
    have hnum : 2 * C * x ^ 2 * (21 * C / x ^ 6 + x * Real.exp (-x)) ≤
        CliqueWeights.exceptionalConstant C / x ^ 4 := by
      calc
        _ ≤ 2 * C * x ^ 2 * (21 * C / x ^ 6 + x * (1 / x ^ 7)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (CliqueBound.Numerical.exp_neg_le_inv_pow_seven hx) hx0.le)
        _ = _ := by unfold CliqueWeights.exceptionalConstant; field_simp [hx0.ne']; ring
    exact hcond.trans (mul_le_mul_of_nonneg_right hnum (CliqueWeights.triangleAt_nonneg G hw v))
  · have he := Finset.not_nonempty_iff_eq_empty.1 hv
    simp [CliqueWeights.mem_neighbors, CliqueWeights.badSet, he, CliqueWeights.crossMass, CliqueWeights.triangleAt]

private noncomputable abbrev CliqueBound.FiniteKernel.Kernel (I : Type u) := Matrix I I ℝ

private noncomputable def CliqueBound.FiniteKernel.Stochastic {I : Type u} [DecidableEq I] [Fintype I] (P : CliqueBound.FiniteKernel.Kernel I) : Prop := ∀ i, CliqueBound.FiniteEntropy.IsProb (P i)

private noncomputable def CliqueBound.FiniteKernel.Stationary {I : Type u} [DecidableEq I] [Fintype I] («π» : I → ℝ) (P : CliqueBound.FiniteKernel.Kernel I) : Prop := ∀ j, ∑ i, «π» i * P i j = «π» j

private noncomputable def CliqueBound.FiniteKernel.Reversible {I : Type u} [DecidableEq I] («π» : I → ℝ) (P : CliqueBound.FiniteKernel.Kernel I) : Prop := ∀ i j, «π» i * P i j = «π» j * P j i

private noncomputable def CliqueBound.FiniteKernel.lazy {I : Type u} [DecidableEq I] (P : CliqueBound.FiniteKernel.Kernel I) : CliqueBound.FiniteKernel.Kernel I := fun i j ↦
  ((if i = j then 1 else 0) + P i j) / 2

private noncomputable def CliqueBound.FiniteKernel.smoothed {I : Type u} [DecidableEq I] [Fintype I] (P : CliqueBound.FiniteKernel.Kernel I) (j : ℕ) : CliqueBound.FiniteKernel.Kernel I := by
  classical
  exact P * CliqueBound.FiniteKernel.lazy P ^ j

private noncomputable def CliqueBound.FiniteKernel.avgEntropy {I : Type u} [DecidableEq I] [Fintype I] («π» w : I → ℝ) (K : CliqueBound.FiniteKernel.Kernel I) : ℝ := ∑ i, «π» i * CliqueBound.FiniteEntropy.entropy w (K i)

private lemma CliqueBound.FiniteKernel.stochastic_one {I : Type u} [DecidableEq I] [Fintype I] : CliqueBound.FiniteKernel.Stochastic (1 : CliqueBound.FiniteKernel.Kernel I) := by
  classical
  intro i
  constructor
  · intro j
    simp only [Matrix.one_apply]
    split_ifs <;> norm_num
  · simp [Matrix.one_apply]

private lemma CliqueBound.FiniteKernel.stochastic_mul {I : Type u} [DecidableEq I] [Fintype I] {P Q : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stochastic P) (hQ : CliqueBound.FiniteKernel.Stochastic Q) :
    CliqueBound.FiniteKernel.Stochastic (P * Q) := by
  intro i
  exact CliqueBound.FiniteEntropy.mix_isProb (hP i) hQ

private lemma CliqueBound.FiniteKernel.stochastic_pow {I : Type u} [DecidableEq I] [Fintype I] {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stochastic P) (n : ℕ) : CliqueBound.FiniteKernel.Stochastic (P ^ n) := by
  classical
  induction n with
  | zero => simpa using (CliqueBound.FiniteKernel.stochastic_one (I := I))
  | succ n ih => simpa only [pow_succ] using CliqueBound.FiniteKernel.stochastic_mul ih hP

private lemma CliqueBound.FiniteKernel.stochastic_lazy {I : Type u} [DecidableEq I] [Fintype I] {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stochastic P) : CliqueBound.FiniteKernel.Stochastic (CliqueBound.FiniteKernel.lazy P) := by
  classical
  intro i
  constructor
  · intro j
    dsimp [CliqueBound.FiniteKernel.lazy]
    have := (hP i).1 j
    split_ifs <;> positivity
  · change (∑ j, ((if i = j then (1 : ℝ) else 0) + P i j) / 2) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp [(hP i).2]

private lemma CliqueBound.FiniteKernel.stochastic_smoothed {I : Type u} [DecidableEq I] [Fintype I] {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stochastic P) (j : ℕ) :
    CliqueBound.FiniteKernel.Stochastic (CliqueBound.FiniteKernel.smoothed P j) := CliqueBound.FiniteKernel.stochastic_mul hP (CliqueBound.FiniteKernel.stochastic_pow (CliqueBound.FiniteKernel.stochastic_lazy hP) j)

private lemma CliqueBound.FiniteKernel.stationary_of_reversible {I : Type u} [DecidableEq I] [Fintype I] {«π» : I → ℝ} {P : CliqueBound.FiniteKernel.Kernel I}
    (hP : CliqueBound.FiniteKernel.Stochastic P) (hr : CliqueBound.FiniteKernel.Reversible «π» P) : CliqueBound.FiniteKernel.Stationary «π» P := by
  intro j
  calc
    _ = ∑ i, «π» j * P j i := Finset.sum_congr rfl fun i _ ↦ hr i j
    _ = «π» j := by rw [← Finset.mul_sum, (hP j).2, mul_one]

private lemma CliqueBound.FiniteKernel.stationary_lazy {I : Type u} [DecidableEq I] [Fintype I] {«π» : I → ℝ} {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stationary «π» P) :
    CliqueBound.FiniteKernel.Stationary «π» (CliqueBound.FiniteKernel.lazy P) := by
  classical
  intro j
  change (∑ i, «π» i * (((if i = j then 1 else 0) + P i j) / 2)) = «π» j
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib,
    mul_ite, mul_one, MulZeroClass.mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hP j]
  ring

private lemma CliqueBound.FiniteKernel.reversible_one {I : Type u} [DecidableEq I] («π» : I → ℝ) : CliqueBound.FiniteKernel.Reversible «π» (1 : CliqueBound.FiniteKernel.Kernel I) := by
  classical
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp [h, Ne.symm h]

private lemma CliqueBound.FiniteKernel.reversible_mul {I : Type u} [DecidableEq I] [Fintype I] {«π» : I → ℝ} {P Q : CliqueBound.FiniteKernel.Kernel I}
    (hP : CliqueBound.FiniteKernel.Reversible «π» P) (hQ : CliqueBound.FiniteKernel.Reversible «π» Q) (hc : Commute P Q) :
    CliqueBound.FiniteKernel.Reversible «π» (P * Q) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  calc
    _ = ∑ k, «π» j * (Q j k * P k i) := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = («π» i * P i k) * Q k j := by ring
        _ = («π» k * P k i) * Q k j := by rw [hP]
        _ = («π» k * Q k j) * P k i := by ring
        _ = («π» j * Q j k) * P k i := by rw [hQ]
        _ = _ := by ring
    _ = «π» j * (Q * P) j i := by rw [Matrix.mul_apply, Finset.mul_sum]
    _ = _ := by rw [hc.eq]

private lemma CliqueBound.FiniteKernel.reversible_pow {I : Type u} [DecidableEq I] [Fintype I] {«π» : I → ℝ} {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Reversible «π» P) (n : ℕ) :
    CliqueBound.FiniteKernel.Reversible «π» (P ^ n) := by
  classical
  induction n with
  | zero => simpa using CliqueBound.FiniteKernel.reversible_one «π»
  | succ n ih =>
    rw [pow_succ]
    exact CliqueBound.FiniteKernel.reversible_mul ih hP ((Commute.refl P).pow_left n)

private lemma CliqueBound.FiniteKernel.reversible_lazy {I : Type u} [DecidableEq I] {«π» : I → ℝ} {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Reversible «π» P) :
    CliqueBound.FiniteKernel.Reversible «π» (CliqueBound.FiniteKernel.lazy P) := by
  classical
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [CliqueBound.FiniteKernel.lazy, h, Ne.symm h, ite_false, zero_add]
    rw [← mul_div_assoc, ← mul_div_assoc, hP i j]

private lemma CliqueBound.FiniteKernel.lazy_eq {I : Type u} [DecidableEq I] (P : CliqueBound.FiniteKernel.Kernel I) : CliqueBound.FiniteKernel.lazy P = (1 / 2 : ℝ) • (1 + P) := by
  classical
  ext i j
  simp [CliqueBound.FiniteKernel.lazy, Matrix.one_apply, div_eq_mul_inv, mul_comm]

private lemma CliqueBound.FiniteKernel.commute_lazy {I : Type u} [DecidableEq I] [Fintype I] (P : CliqueBound.FiniteKernel.Kernel I) : Commute P (CliqueBound.FiniteKernel.lazy P) := by
  classical
  rw [CliqueBound.FiniteKernel.lazy_eq]
  show P * ((1 / 2 : ℝ) • (1 + P)) = ((1 / 2 : ℝ) • (1 + P)) * P
  simp [mul_add, add_mul]

private lemma CliqueBound.FiniteKernel.reversible_smoothed {I : Type u} [DecidableEq I] [Fintype I] {«π» : I → ℝ} {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Reversible «π» P) (j : ℕ) :
    CliqueBound.FiniteKernel.Reversible «π» (CliqueBound.FiniteKernel.smoothed P j) := by
  classical
  exact CliqueBound.FiniteKernel.reversible_mul hP (CliqueBound.FiniteKernel.reversible_pow (CliqueBound.FiniteKernel.reversible_lazy hP) j)
    ((CliqueBound.FiniteKernel.commute_lazy P).pow_right j)

private lemma CliqueBound.FiniteKernel.smoothed_zero {I : Type u} [DecidableEq I] [Fintype I] (P : CliqueBound.FiniteKernel.Kernel I) : CliqueBound.FiniteKernel.smoothed P 0 = P := by
  classical
  simp [CliqueBound.FiniteKernel.smoothed]

private lemma CliqueBound.FiniteKernel.smoothed_succ {I : Type u} [DecidableEq I] [Fintype I] (P : CliqueBound.FiniteKernel.Kernel I) (j : ℕ) :
    CliqueBound.FiniteKernel.smoothed P (j + 1) = CliqueBound.FiniteKernel.lazy P * CliqueBound.FiniteKernel.smoothed P j := by
  classical
  unfold CliqueBound.FiniteKernel.smoothed
  rw [pow_succ', ← mul_assoc, (CliqueBound.FiniteKernel.commute_lazy P).eq, mul_assoc]

private lemma CliqueBound.FiniteKernel.smoothed_succ_right {I : Type u} [DecidableEq I] [Fintype I] (P : CliqueBound.FiniteKernel.Kernel I) (j : ℕ) :
    CliqueBound.FiniteKernel.smoothed P (j + 1) = CliqueBound.FiniteKernel.smoothed P j * CliqueBound.FiniteKernel.lazy P := by
  classical
  simp [CliqueBound.FiniteKernel.smoothed, pow_succ, mul_assoc]

private lemma CliqueBound.FiniteKernel.smoothed_density {I : Type u} [DecidableEq I] [Fintype I] {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stochastic P) {b : I → ℝ}
    (hb : ∀ i j, P i j ≤ b j) (n : ℕ) : ∀ i j, CliqueBound.FiniteKernel.smoothed P n i j ≤ b j := by
  classical
  intro i j
  unfold CliqueBound.FiniteKernel.smoothed
  rw [((CliqueBound.FiniteKernel.commute_lazy P).pow_right n).eq, Matrix.mul_apply]
  have hQ := CliqueBound.FiniteKernel.stochastic_pow (CliqueBound.FiniteKernel.stochastic_lazy hP) n
  calc
    _ ≤ ∑ k, (CliqueBound.FiniteKernel.lazy P ^ n) i k * b j :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hb k j) ((hQ i).1 k)
    _ = b j := by rw [← Finset.sum_mul, (hQ i).2, one_mul]

private lemma CliqueBound.FiniteKernel.pair_isProb {I : Type u} [DecidableEq I] [Fintype I] {«π» : I → ℝ} (hπ : CliqueBound.FiniteEntropy.IsProb «π») {Q : CliqueBound.FiniteKernel.Kernel I} (hQ : CliqueBound.FiniteKernel.Stochastic Q) :
    CliqueBound.FiniteEntropy.IsProb (fun a : I × I ↦ «π» a.1 * Q a.1 a.2) := by
  constructor
  · intro a
    exact mul_nonneg (hπ.1 a.1) ((hQ a.1).1 a.2)
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, fun i ↦ (hQ i).2, mul_one]
    exact hπ.2

private lemma CliqueBound.FiniteKernel.stationary_average {I : Type u} [DecidableEq I] [Fintype I] {«π» : I → ℝ} {Q : CliqueBound.FiniteKernel.Kernel I} (hQ : CliqueBound.FiniteKernel.Stationary «π» Q) (f : I → ℝ) :
    (∑ i, «π» i * ∑ j, Q i j * f j) = ∑ j, «π» j * f j := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hQ j]

private lemma CliqueBound.FiniteKernel.entropy_increment {I : Type u} [DecidableEq I] [Fintype I] {«π» w : I → ℝ} (hw : ∀ i, 0 < w i)
    {Q K : CliqueBound.FiniteKernel.Kernel I} (hQ : CliqueBound.FiniteKernel.Stochastic Q) (hK : CliqueBound.FiniteKernel.Stochastic K) (hs : CliqueBound.FiniteKernel.Stationary «π» Q) :
    CliqueBound.FiniteKernel.avgEntropy «π» w (Q * K) - CliqueBound.FiniteKernel.avgEntropy «π» w K =
      ∑ i, «π» i * ∑ j, Q i j * CliqueBound.FiniteEntropy.divergence (K j) ((Q * K) i) := by
  have he (i : I) := CliqueBound.FiniteEntropy.entropy_mix_gap hw (hQ i) hK
  have he' : ∀ i, CliqueBound.FiniteEntropy.entropy w ((Q * K) i) - ∑ j, Q i j * CliqueBound.FiniteEntropy.entropy w (K j) =
      ∑ j, Q i j * CliqueBound.FiniteEntropy.divergence (K j) ((Q * K) i) := he
  simp_rw [← he', mul_sub, Finset.sum_sub_distrib]
  rw [CliqueBound.FiniteKernel.stationary_average hs]
  rfl

private lemma CliqueBound.FiniteKernel.entropy_increment_nonneg {I : Type u} [DecidableEq I] [Fintype I] {«π» w : I → ℝ} (hπ : CliqueBound.FiniteEntropy.IsProb «π») (hw : ∀ i, 0 < w i)
    {Q K : CliqueBound.FiniteKernel.Kernel I} (hQ : CliqueBound.FiniteKernel.Stochastic Q) (hK : CliqueBound.FiniteKernel.Stochastic K) (hs : CliqueBound.FiniteKernel.Stationary «π» Q) :
    0 ≤ CliqueBound.FiniteKernel.avgEntropy «π» w (Q * K) - CliqueBound.FiniteKernel.avgEntropy «π» w K := by
  rw [CliqueBound.FiniteKernel.entropy_increment hw hQ hK hs]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hπ.1 i)
  apply Finset.sum_nonneg
  intro j _
  rcases ((hQ i).1 j).eq_or_lt with hj | hj
  · simp [← hj]
  exact mul_nonneg hj.le (CliqueBound.FiniteEntropy.divergence_nonneg (hK j) (CliqueBound.FiniteKernel.stochastic_mul hQ hK i)
    (fun k hk ↦ CliqueBound.FiniteEntropy.mix_support (hQ i).1 (fun z ↦ (hK z).1) hj hk))

private lemma CliqueBound.FiniteKernel.entropy_increment_tv {I : Type u} [DecidableEq I] [Fintype I] {«π» w : I → ℝ} (hπ : CliqueBound.FiniteEntropy.IsProb «π») (hw : ∀ i, 0 < w i)
    {Q K : CliqueBound.FiniteKernel.Kernel I} (hQ : CliqueBound.FiniteKernel.Stochastic Q) (hK : CliqueBound.FiniteKernel.Stochastic K) (hs : CliqueBound.FiniteKernel.Stationary «π» Q) :
    (∑ i, «π» i * ∑ j, Q i j * CliqueBound.FiniteEntropy.tv (K j) ((Q * K) i)) ^ 2 ≤
      CliqueBound.FiniteKernel.avgEntropy «π» w (Q * K) - CliqueBound.FiniteKernel.avgEntropy «π» w K := by
  rw [CliqueBound.FiniteKernel.entropy_increment hw hQ hK hs]
  have h := CliqueBound.FiniteEntropy.average_tv_sq_le_average_divergence (CliqueBound.FiniteKernel.pair_isProb hπ hQ)
    (fun a : I × I ↦ hK a.2) (fun a : I × I ↦ CliqueBound.FiniteKernel.stochastic_mul hQ hK a.1)
    (fun a ha i hi ↦ CliqueBound.FiniteEntropy.mix_support (hQ a.1).1 (fun j ↦ (hK j).1)
      (pos_of_mul_pos_right ha (hπ.1 a.1)) hi)
  simpa only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] using h

private lemma CliqueBound.FiniteKernel.lazy_triangle_tv {I : Type u} [DecidableEq I] [Fintype I] {«π» : I → ℝ} (hπ : CliqueBound.FiniteEntropy.IsProb «π») {P K : CliqueBound.FiniteKernel.Kernel I}
    (hP : CliqueBound.FiniteKernel.Stochastic P) :
    (∑ i, «π» i * ∑ j, P i j * CliqueBound.FiniteEntropy.tv (K i) (K j)) ≤
      2 * (∑ i, «π» i * ∑ j, CliqueBound.FiniteKernel.lazy P i j * CliqueBound.FiniteEntropy.tv (K j) ((CliqueBound.FiniteKernel.lazy P * K) i)) := by
  classical
  have hi (i : I) : (∑ j, P i j * CliqueBound.FiniteEntropy.tv (K i) (K j)) ≤
      2 * ∑ j, CliqueBound.FiniteKernel.lazy P i j * CliqueBound.FiniteEntropy.tv (K j) ((CliqueBound.FiniteKernel.lazy P * K) i) := by
    calc
      _ ≤ ∑ j, P i j * (CliqueBound.FiniteEntropy.tv (K i) ((CliqueBound.FiniteKernel.lazy P * K) i) + CliqueBound.FiniteEntropy.tv (K j) ((CliqueBound.FiniteKernel.lazy P * K) i)) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ ((hP i).1 j)
        have := CliqueBound.FiniteEntropy.tv_triangle (K i) ((CliqueBound.FiniteKernel.lazy P * K) i) (K j)
        simpa only [CliqueBound.FiniteEntropy.tv_comm ((CliqueBound.FiniteKernel.lazy P * K) i)] using this
      _ = _ := by
        have he (f : I → ℝ) : (∑ j, CliqueBound.FiniteKernel.lazy P i j * f j) =
            (f i + ∑ j, P i j * f j) / 2 := by
          simp only [CliqueBound.FiniteKernel.lazy, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib,
            ite_mul, one_mul, MulZeroClass.zero_mul]
          simp
        rw [he]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hP i).2, one_mul]
        ring
  calc
    _ ≤ ∑ i, «π» i * (2 * ∑ j, CliqueBound.FiniteKernel.lazy P i j * CliqueBound.FiniteEntropy.tv (K j) ((CliqueBound.FiniteKernel.lazy P * K) i)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hi i) (hπ.1 i)
    _ = _ := by simp_rw [← mul_assoc, mul_comm («π» _ ) 2, mul_assoc, ← Finset.mul_sum]

private lemma CliqueBound.FiniteKernel.smoothed_entropy_mono {I : Type u} [DecidableEq I] [Fintype I] {«π» w : I → ℝ} (hπ : CliqueBound.FiniteEntropy.IsProb «π») (hw : ∀ i, 0 < w i)
    {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stochastic P) (hs : CliqueBound.FiniteKernel.Stationary «π» P) :
    Monotone (fun j ↦ CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P j)) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [CliqueBound.FiniteKernel.smoothed_succ]
  exact sub_nonneg.1 (CliqueBound.FiniteKernel.entropy_increment_nonneg hπ hw (CliqueBound.FiniteKernel.stochastic_lazy hP)
    (CliqueBound.FiniteKernel.stochastic_smoothed hP j) (CliqueBound.FiniteKernel.stationary_lazy hs))

private lemma CliqueBound.FiniteKernel.smoothed_row_distance_sq {I : Type u} [DecidableEq I] [Fintype I] {«π» w : I → ℝ} (hπ : CliqueBound.FiniteEntropy.IsProb «π») (hw : ∀ i, 0 < w i)
    {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stochastic P) (hs : CliqueBound.FiniteKernel.Stationary «π» P) (j : ℕ) :
    (∑ i, «π» i * ∑ z, P i z * CliqueBound.FiniteEntropy.tv (CliqueBound.FiniteKernel.smoothed P j i) (CliqueBound.FiniteKernel.smoothed P j z)) ^ 2 ≤
      4 * (CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P (j + 1)) - CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P j)) := by
  have h := CliqueBound.FiniteKernel.entropy_increment_tv hπ hw (CliqueBound.FiniteKernel.stochastic_lazy hP)
    (CliqueBound.FiniteKernel.stochastic_smoothed hP j) (CliqueBound.FiniteKernel.stationary_lazy hs)
  have hc := CliqueBound.FiniteKernel.lazy_triangle_tv (K := CliqueBound.FiniteKernel.smoothed P j) hπ hP
  have ha : 0 ≤ ∑ i, «π» i * ∑ z, P i z * CliqueBound.FiniteEntropy.tv (CliqueBound.FiniteKernel.smoothed P j i) (CliqueBound.FiniteKernel.smoothed P j z) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ.1 i)
      (Finset.sum_nonneg fun z _ ↦ mul_nonneg ((hP i).1 z) (CliqueBound.FiniteEntropy.tv_nonneg _ _))
  have hb : 0 ≤ ∑ i, «π» i * ∑ z, CliqueBound.FiniteKernel.lazy P i z * CliqueBound.FiniteEntropy.tv (CliqueBound.FiniteKernel.smoothed P j z)
      ((CliqueBound.FiniteKernel.lazy P * CliqueBound.FiniteKernel.smoothed P j) i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ.1 i)
      (Finset.sum_nonneg fun z _ ↦ mul_nonneg ((CliqueBound.FiniteKernel.stochastic_lazy hP i).1 z) (CliqueBound.FiniteEntropy.tv_nonneg _ _))
  rw [CliqueBound.FiniteKernel.smoothed_succ]
  have hp := mul_nonneg (sub_nonneg.2 hc) (add_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hb) ha)
  nlinarith

private lemma CliqueBound.FiniteKernel.exists_smoothed_row_distance {I : Type u} [DecidableEq I] [Fintype I] {«π» w : I → ℝ} (hπ : CliqueBound.FiniteEntropy.IsProb «π») (hw : ∀ i, 0 < w i)
    {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stochastic P) (hs : CliqueBound.FiniteKernel.Stationary «π» P)
    {R : ℕ} (hR : 0 < R) {D : ℝ}
    (hD : CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P R) - CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P 0) ≤ D) :
    ∃ j < R, (∑ i, «π» i * ∑ z, P i z * CliqueBound.FiniteEntropy.tv (CliqueBound.FiniteKernel.smoothed P j i) (CliqueBound.FiniteKernel.smoothed P j z)) ^ 2 ≤
      4 * D / R := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hR
  have hsum : (∑ j ∈ Finset.range R, (CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P (j + 1)) -
      CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P j))) ≤ ∑ _j ∈ Finset.range R, D / (R : ℝ) := by
    rw [Finset.sum_range_sub (fun j ↦ CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P j)) R]
    have he : (∑ _j ∈ Finset.range R, D / (R : ℝ)) = D := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    rw [he]
    exact hD
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (Nat.ne_of_gt hR)) hsum
  refine ⟨j, Finset.mem_range.1 hj, ?_⟩
  calc
    _ ≤ 4 * (CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P (j + 1)) - CliqueBound.FiniteKernel.avgEntropy «π» w (CliqueBound.FiniteKernel.smoothed P j)) :=
      CliqueBound.FiniteKernel.smoothed_row_distance_sq hπ hw hP hs j
    _ ≤ 4 * (D / (R : ℝ)) := mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = _ := by ring

private noncomputable def CliqueBound.FiniteKernel.Preserves {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] (label : I → J) (P : CliqueBound.FiniteKernel.Kernel I) : Prop :=
  ∀ i j, label i ≠ label j → P i j = 0

private lemma CliqueBound.FiniteKernel.preserves_one {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] (label : I → J) : CliqueBound.FiniteKernel.Preserves label (1 : CliqueBound.FiniteKernel.Kernel I) := by
  intro i j hij
  have h : i ≠ j := fun h ↦ hij (congrArg label h)
  simp [h]

private lemma CliqueBound.FiniteKernel.preserves_mul {I : Type u} [DecidableEq I] [Fintype I] {J : Type v} [DecidableEq J] {label : I → J} {P Q : CliqueBound.FiniteKernel.Kernel I}
    (hP : CliqueBound.FiniteKernel.Preserves label P) (hQ : CliqueBound.FiniteKernel.Preserves label Q) : CliqueBound.FiniteKernel.Preserves label (P * Q) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : label i = label k
  · have hkj : label k ≠ label j := fun h ↦ hij (hik.trans h)
    rw [hQ k j hkj, MulZeroClass.mul_zero]
  · rw [hP i k hik, MulZeroClass.zero_mul]

private lemma CliqueBound.FiniteKernel.preserves_pow {I : Type u} [DecidableEq I] [Fintype I] {J : Type v} [DecidableEq J] {label : I → J} {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Preserves label P) (n : ℕ) :
    CliqueBound.FiniteKernel.Preserves label (P ^ n) := by
  induction n with
  | zero => simpa using CliqueBound.FiniteKernel.preserves_one label
  | succ n ih => simpa only [pow_succ] using CliqueBound.FiniteKernel.preserves_mul ih hP

private lemma CliqueBound.FiniteKernel.preserves_lazy {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] {label : I → J} {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Preserves label P) :
    CliqueBound.FiniteKernel.Preserves label (CliqueBound.FiniteKernel.lazy P) := by
  intro i j hij
  have h : i ≠ j := fun h ↦ hij (congrArg label h)
  simp [CliqueBound.FiniteKernel.lazy, h, hP i j hij]

private lemma CliqueBound.FiniteKernel.preserves_smoothed {I : Type u} [DecidableEq I] [Fintype I] {J : Type v} [DecidableEq J] {label : I → J} {P : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Preserves label P) (n : ℕ) :
    CliqueBound.FiniteKernel.Preserves label (CliqueBound.FiniteKernel.smoothed P n) :=
  CliqueBound.FiniteKernel.preserves_mul hP (CliqueBound.FiniteKernel.preserves_pow (CliqueBound.FiniteKernel.preserves_lazy hP) n)

private noncomputable def CliqueBound.FiniteKernel.rowMass {I : Type u} [DecidableEq I] (K : CliqueBound.FiniteKernel.Kernel I) (i : I) (A : Finset I) : ℝ := ∑ j ∈ A, K i j

private lemma CliqueBound.FiniteKernel.rowMass_le_one {I : Type u} [DecidableEq I] [Fintype I] {K : CliqueBound.FiniteKernel.Kernel I} (hK : CliqueBound.FiniteKernel.Stochastic K) (i : I) (A : Finset I) :
    CliqueBound.FiniteKernel.rowMass K i A ≤ 1 := by
  rw [← (hK i).2]
  exact Finset.sum_le_univ_sum_of_nonneg (hK i).1

private lemma CliqueBound.FiniteKernel.rowMass_mul {I : Type u} [DecidableEq I] [Fintype I] (P Q : CliqueBound.FiniteKernel.Kernel I) (i : I) (A : Finset I) :
    CliqueBound.FiniteKernel.rowMass (P * Q) i A = ∑ j, P i j * CliqueBound.FiniteKernel.rowMass Q j A := by
  unfold CliqueBound.FiniteKernel.rowMass
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma CliqueBound.FiniteKernel.rowMass_compl {I : Type u} [DecidableEq I] [Fintype I] {K : CliqueBound.FiniteKernel.Kernel I} (hK : CliqueBound.FiniteKernel.Stochastic K) (i : I) (A : Finset I) :
    CliqueBound.FiniteKernel.rowMass K i Aᶜ = 1 - CliqueBound.FiniteKernel.rowMass K i A := by
  have h : CliqueBound.FiniteKernel.rowMass K i A + CliqueBound.FiniteKernel.rowMass K i Aᶜ = 1 := by
    rw [CliqueBound.FiniteKernel.rowMass, CliqueBound.FiniteKernel.rowMass, Finset.sum_add_sum_compl, (hK i).2]
  linarith

private lemma CliqueBound.FiniteKernel.leakage_mul_le {I : Type u} [DecidableEq I] [Fintype I] {P Q : CliqueBound.FiniteKernel.Kernel I} (hP : CliqueBound.FiniteKernel.Stochastic P) (hQ : CliqueBound.FiniteKernel.Stochastic Q)
    (i : I) (A B : Finset I) :
    CliqueBound.FiniteKernel.rowMass (P * Q) i Bᶜ ≤ CliqueBound.FiniteKernel.rowMass P i Aᶜ + ∑ y ∈ Bᶜ, ∑ z ∈ A, P i z * Q z y := by
  rw [CliqueBound.FiniteKernel.rowMass_mul]
  have hsplit : (∑ j, P i j * CliqueBound.FiniteKernel.rowMass Q j Bᶜ) =
      (∑ j ∈ A, P i j * CliqueBound.FiniteKernel.rowMass Q j Bᶜ) + ∑ j ∈ Aᶜ, P i j * CliqueBound.FiniteKernel.rowMass Q j Bᶜ :=
    (Finset.sum_add_sum_compl A _).symm
  rw [hsplit]
  have hle : (∑ j ∈ Aᶜ, P i j * CliqueBound.FiniteKernel.rowMass Q j Bᶜ) ≤ CliqueBound.FiniteKernel.rowMass P i Aᶜ := by
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (CliqueBound.FiniteKernel.rowMass_le_one hQ j Bᶜ) ((hP i).1 j)
  have he : (∑ j ∈ A, P i j * CliqueBound.FiniteKernel.rowMass Q j Bᶜ) = ∑ y ∈ Bᶜ, ∑ z ∈ A, P i z * Q z y := by
    simp only [CliqueBound.FiniteKernel.rowMass, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  linarith

private lemma CliqueBound.FiniteKernel.reversed_entropy_tail {I : Type u} [DecidableEq I] [Fintype I] {μ w : I → ℝ} {K : Matrix I I ℝ}
    (hμ : CliqueBound.FiniteEntropy.IsProb μ) (hw : ∀ i, 0 < w i) (hK : CliqueBound.FiniteKernel.Stochastic K)
    (hr : CliqueBound.FiniteKernel.Reversible μ K) {x a : ℝ} (hx : 0 < x)
    (hd : ∀ i j, K i j ≤ x * w j) :
    (a + Real.log x) *
        (∑ i, μ i * ∑ j, if K j i < w i * Real.exp (-a) then K i j else 0) ≤
      CliqueBound.FiniteKernel.avgEntropy μ w K + Real.log x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (CliqueBound.FiniteEntropy.entropy_tail (a := a) (hK i) hw hx (hd i)) (hμ.1 i)
  have heq : (∑ i, μ i * ∑ j, if K j i < w i * Real.exp (-a) then K i j else 0) =
      ∑ i, μ i * ∑ j, if K i j < w j * Real.exp (-a) then K i j else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hb : K i j < w j * Real.exp (-a)
    · simp only [hb, ↓reduceIte]
      exact hr j i
    · simp only [hb, ↓reduceIte, MulZeroClass.mul_zero]
  rw [heq]
  simpa only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul,
    CliqueBound.FiniteKernel.avgEntropy, mul_left_comm] using h

private noncomputable def CliqueWeights.edgeStateDecEqHere5 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private noncomputable def CliqueWeights.LocalWalk.transition {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : CliqueBound.FiniteKernel.Kernel (CliqueWeights.EdgeState G) := fun e f ↦
  if e.src = f.src then
    if G.Adj e.dst f.dst then w f.dst / CliqueWeights.commonMass G w e.src e.dst else 0
  else 0

private noncomputable def CliqueWeights.LocalWalk.normalizer {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  ∑ e : CliqueWeights.EdgeState G, w e.src * w e.dst * CliqueWeights.commonMass G w e.src e.dst

private noncomputable def CliqueWeights.LocalWalk.law {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : CliqueWeights.EdgeState G → ℝ := fun e ↦
  (w e.src * w e.dst * CliqueWeights.commonMass G w e.src e.dst) / CliqueWeights.LocalWalk.normalizer G w

private noncomputable def CliqueWeights.LocalWalk.vertexWeight {V : Type u} (G : SimpleGraph V) (w : V → ℝ) : CliqueWeights.EdgeState G → ℝ := fun e ↦ w e.dst

private noncomputable def CliqueWeights.LocalWalk.fiber {V : Type u} [Fintype V] (G : SimpleGraph V) (u : V) : Finset (CliqueWeights.EdgeState G) := by
  classical
  exact Finset.univ.filter (fun e ↦ e.src = u)

private lemma CliqueWeights.LocalWalk.mem_fiber {V : Type u} [Fintype V] (G : SimpleGraph V) (e : CliqueWeights.EdgeState G) (u : V) : e ∈ CliqueWeights.LocalWalk.fiber G u ↔ e.src = u := by
  classical
  simp [CliqueWeights.LocalWalk.fiber]

private lemma CliqueWeights.LocalWalk.fiber_mass {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (u : V) : (∑ e ∈ CliqueWeights.LocalWalk.fiber G u, CliqueWeights.LocalWalk.vertexWeight G w e) = CliqueWeights.neighborMass G w u := by
  classical
  simp only [CliqueWeights.LocalWalk.fiber, Finset.sum_filter, CliqueWeights.LocalWalk.vertexWeight, CliqueWeights.EdgeState.sum_fiber, CliqueWeights.neighborMass, CliqueWeights.mass]

private lemma CliqueWeights.LocalWalk.normalizer_eq {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : CliqueWeights.LocalWalk.normalizer G w = 6 * CliqueWeights.triangleMass G w := by
  rw [CliqueWeights.LocalWalk.normalizer, CliqueWeights.EdgeState.sum_eq (fun u v ↦ w u * w v * CliqueWeights.commonMass G w u v),
    CliqueWeights.triangleMass_eq_sum]
  simp only [CliqueWeights.triangleAt, Finset.mul_sum, mul_assoc]

private lemma CliqueWeights.LocalWalk.transition_stochastic {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 < w u)
    (hc : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v) : CliqueBound.FiniteKernel.Stochastic (CliqueWeights.LocalWalk.transition G w) := by
  classical
  intro e
  constructor
  · intro f
    dsimp [CliqueWeights.LocalWalk.transition]
    split_ifs
    · exact (div_pos (hw _) (hc _ _ e.adj)).le
    all_goals exact le_rfl
  · change (∑ f : CliqueWeights.EdgeState G, if e.src = f.src then
        (if G.Adj e.dst f.dst then w f.dst / CliqueWeights.commonMass G w e.src e.dst else 0) else 0) = 1
    rw [CliqueWeights.EdgeState.sum_fiber' e.src (fun z ↦
      if G.Adj e.dst z then w z / CliqueWeights.commonMass G w e.src e.dst else 0)]
    have hid (z : V) : (if G.Adj e.dst z then w z / CliqueWeights.commonMass G w e.src e.dst else 0) =
        (if G.Adj e.dst z then w z else 0) / CliqueWeights.commonMass G w e.src e.dst := by
      split_ifs <;> simp [CliqueWeights.EdgeState.adj, CliqueWeights.mem_neighbors]
    simp_rw [hid]
    rw [← Finset.sum_div, ← CliqueWeights.commonMass_eq_sum, div_self (hc _ _ e.adj).ne']

private lemma CliqueWeights.LocalWalk.normalizer_pos {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    (hc : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v) : 0 < CliqueWeights.LocalWalk.normalizer G w := by
  exact Finset.sum_pos (fun e _ ↦ mul_pos (mul_pos (hw _) (hw _)) (hc _ _ e.adj)) Finset.univ_nonempty

private lemma CliqueWeights.LocalWalk.law_isProb {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    (hc : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v) : CliqueBound.FiniteEntropy.IsProb (CliqueWeights.LocalWalk.law G w) := by
  have hZ := CliqueWeights.LocalWalk.normalizer_pos hw hc
  constructor
  · intro e
    exact (div_pos (mul_pos (mul_pos (hw _) (hw _)) (hc _ _ e.adj)) hZ).le
  · unfold CliqueWeights.LocalWalk.law
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

private lemma CliqueWeights.LocalWalk.transition_reversible {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    (hc : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v) :
    CliqueBound.FiniteKernel.Reversible (CliqueWeights.LocalWalk.law G w) (CliqueWeights.LocalWalk.transition G w) := by
  classical
  intro e f
  by_cases hsrc : e.src = f.src
  · by_cases hadj : G.Adj e.dst f.dst
    · simp only [CliqueWeights.LocalWalk.transition, hsrc, ite_true, hadj, hadj.symm, CliqueWeights.LocalWalk.law]
      have he := (hc _ _ e.adj).ne'
      have hf := (hc _ _ f.adj).ne'
      rw [hsrc] at he
      field_simp [he, hf, (CliqueWeights.LocalWalk.normalizer_pos hw hc).ne']
    · simp [CliqueWeights.EdgeState.adj, CliqueWeights.LocalWalk.transition, hsrc, hadj, G.adj_comm f.dst]
  · simp [CliqueWeights.EdgeState.adj, CliqueWeights.LocalWalk.transition, hsrc, Ne.symm hsrc]

private lemma CliqueWeights.LocalWalk.transition_fixed_src {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (e f : CliqueWeights.EdgeState G) (h : e.src ≠ f.src) :
    CliqueWeights.LocalWalk.transition G w e f = 0 := by simp [CliqueWeights.LocalWalk.transition, h]

private lemma CliqueWeights.LocalWalk.transition_density {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 < w u) {x : ℝ} (hx : 0 < x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v) :
    ∀ e f, CliqueWeights.LocalWalk.transition G w e f ≤ x * CliqueWeights.LocalWalk.vertexWeight G w f := by
  classical
  intro e f
  have hc0 : 0 < CliqueWeights.commonMass G w e.src e.dst := (one_div_pos.2 hx).trans_le (hc _ _ e.adj)
  dsimp [CliqueWeights.LocalWalk.transition, CliqueWeights.LocalWalk.vertexWeight]
  split_ifs
  · apply (div_le_iff₀ hc0).2
    have h := (div_le_iff₀ hx).1 (hc _ _ e.adj)
    nlinarith [mul_le_mul_of_nonneg_left h (hw f.dst).le]
  all_goals exact (mul_pos hx (hw _)).le

private lemma CliqueWeights.LocalWalk.smoothed_fixed_src {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (n : ℕ) (e f : CliqueWeights.EdgeState G) (h : e.src ≠ f.src) :
    CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e f = 0 :=
  CliqueBound.FiniteKernel.preserves_smoothed (label := CliqueWeights.EdgeState.src) CliqueWeights.LocalWalk.transition_fixed_src n e f h

private lemma CliqueWeights.LocalWalk.smoothed_supported {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (n : ℕ) (e f : CliqueWeights.EdgeState G) (h : f ∉ CliqueWeights.LocalWalk.fiber G e.src) :
    CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e f = 0 := by
  apply CliqueWeights.LocalWalk.smoothed_fixed_src
  intro he
  apply h
  exact (CliqueWeights.LocalWalk.mem_fiber G f e.src).2 he.symm

private lemma CliqueWeights.LocalWalk.smoothed_density {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 < w u) {x : ℝ} (hx : 0 < x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v) (n : ℕ) :
    ∀ e f, CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e f ≤ x * CliqueWeights.LocalWalk.vertexWeight G w f := by
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx).trans_le (hc u v huv)
  exact CliqueBound.FiniteKernel.smoothed_density (CliqueWeights.LocalWalk.transition_stochastic hw hc0) (CliqueWeights.LocalWalk.transition_density hw hx hc) n

private lemma CliqueWeights.LocalWalk.entropy_bounds {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u) {x : ℝ} (hx : 0 < x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x) (n : ℕ) (e : CliqueWeights.EdgeState G) :
    -Real.log x ≤ CliqueBound.FiniteEntropy.entropy (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e) ∧
      CliqueBound.FiniteEntropy.entropy (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e) ≤ x := by
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx).trans_le (hc u v huv)
  have hp := CliqueBound.FiniteKernel.stochastic_smoothed (CliqueWeights.LocalWalk.transition_stochastic hw hc0) n e
  constructor
  · exact CliqueBound.FiniteEntropy.entropy_ge_neg_log_of_density (w := CliqueWeights.LocalWalk.vertexWeight G w) (fun f ↦ hw f.dst) hp hx
      (CliqueWeights.LocalWalk.smoothed_density hw hx hc n e)
  · have h := CliqueBound.FiniteEntropy.entropy_supported_le_log (w := CliqueWeights.LocalWalk.vertexWeight G w) (CliqueWeights.LocalWalk.fiber G e.src) (fun f _ ↦ hw f.dst) hp
      (CliqueWeights.LocalWalk.smoothed_supported n e) (Real.exp_pos x) (by rw [CliqueWeights.LocalWalk.fiber_mass]; exact hL e.src)
    simpa only [Real.log_exp] using h

private noncomputable def CliqueWeights.edgeStateDecEqHere6 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private noncomputable def CliqueWeights.LocalWalk.liftSet {V : Type u} [Fintype V] {G : SimpleGraph V} (u : V) (A : Finset V) : Finset (CliqueWeights.EdgeState G) :=
  Finset.univ.filter (fun e ↦ e.src = u ∧ e.dst ∈ A)

private lemma CliqueWeights.LocalWalk.mem_liftSet {V : Type u} [Fintype V] {G : SimpleGraph V} (u : V) (A : Finset V) (e : CliqueWeights.EdgeState G) :
    e ∈ CliqueWeights.LocalWalk.liftSet (G := G) u A ↔ e.src = u ∧ e.dst ∈ A := by simp [CliqueWeights.LocalWalk.liftSet]

private lemma CliqueWeights.LocalWalk.liftSet_subset_fiber {V : Type u} [Fintype V] {G : SimpleGraph V} (u : V) (A : Finset V) : CliqueWeights.LocalWalk.liftSet (G := G) u A ⊆ CliqueWeights.LocalWalk.fiber G u := by
  intro e he
  exact (CliqueWeights.LocalWalk.mem_fiber G e u).2 ((CliqueWeights.LocalWalk.mem_liftSet u A e).1 he).1

private lemma CliqueWeights.LocalWalk.sum_liftSet {V : Type u} [Fintype V] {G : SimpleGraph V} (u : V) (A : Finset V) (f : V → ℝ) :
    (∑ e ∈ CliqueWeights.LocalWalk.liftSet (G := G) u A, f e.dst) = ∑ v ∈ A ∩ CliqueWeights.neighbors G u, f v := by
  rw [CliqueWeights.LocalWalk.liftSet, Finset.sum_filter]
  have he : (∑ e : CliqueWeights.EdgeState G, if e.src = u ∧ e.dst ∈ A then f e.dst else 0) =
      ∑ e : CliqueWeights.EdgeState G, if e.src = u then (if e.dst ∈ A then f e.dst else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : e.src = u <;> by_cases hd : e.dst ∈ A <;> simp [CliqueWeights.LocalWalk.mem_liftSet, CliqueWeights.mem_neighbors, hs, hd]
  rw [he, CliqueWeights.EdgeState.sum_fiber u (fun v ↦ if v ∈ A then f v else 0), ← Finset.sum_filter]
  congr 1
  ext v
  simp [CliqueWeights.LocalWalk.mem_liftSet, CliqueWeights.mem_neighbors, and_comm]

private lemma CliqueWeights.LocalWalk.lazy_neighbor_density {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 < w u) {x : ℝ} (hx : 0 < x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    (e f : CliqueWeights.EdgeState G) (h : e.dst ≠ f.dst) :
    CliqueBound.FiniteKernel.lazy (CliqueWeights.LocalWalk.transition G w) e f ≤ if G.Adj e.dst f.dst then x * w f.dst else 0 := by
  have hef : e ≠ f := fun he ↦ h (congrArg CliqueWeights.EdgeState.dst he)
  simp only [CliqueBound.FiniteKernel.lazy, hef, ite_false, zero_add]
  have hp := CliqueWeights.LocalWalk.transition_density hw hx hc e f
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx).trans_le (hc u v huv)
  have hn := (CliqueWeights.LocalWalk.transition_stochastic hw hc0 e).1 f
  by_cases hadj : G.Adj e.dst f.dst
  · rw [if_pos hadj]
    change CliqueWeights.LocalWalk.transition G w e f ≤ x * w f.dst at hp
    linarith
  · simp [CliqueWeights.LocalWalk.transition, hadj]

private lemma CliqueWeights.LocalWalk.liftSet_adj_mass_le {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) (u y : V) (A : Finset V) :
    (∑ z ∈ CliqueWeights.LocalWalk.liftSet (G := G) u A, if G.Adj z.dst y then w z.dst else 0) ≤
      CliqueWeights.mass w (A ∩ CliqueWeights.neighbors G y) := by
  rw [CliqueWeights.LocalWalk.sum_liftSet u A (fun z ↦ if G.Adj z y then w z else 0), ← Finset.sum_filter]
  have he : (A ∩ CliqueWeights.neighbors G u).filter (fun z ↦ G.Adj z y) =
      (A ∩ CliqueWeights.neighbors G y) ∩ CliqueWeights.neighbors G u := by
    ext z
    simp [CliqueWeights.LocalWalk.mem_liftSet, CliqueWeights.mem_neighbors, G.adj_comm z y, and_assoc, and_comm]
  rw [he]
  exact CliqueWeights.mass_mono hw Finset.inter_subset_left

private lemma CliqueWeights.LocalWalk.incoming_good_le {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 < w u) {x : ℝ} (hx : 0 < x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (e : CliqueWeights.EdgeState G) (A : Finset V) :
    (∑ y ∈ (CliqueWeights.LocalWalk.liftSet (G := G) e.src (CliqueWeights.enlarge G w t A))ᶜ,
      ∑ z ∈ CliqueWeights.LocalWalk.liftSet (G := G) e.src A,
        CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e z * CliqueBound.FiniteKernel.lazy (CliqueWeights.LocalWalk.transition G w) z y) ≤
      x ^ 2 * t * CliqueWeights.neighborMass G w e.src := by
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx).trans_le (hc u v huv)
  have hP := CliqueWeights.LocalWalk.transition_stochastic hw hc0
  have hQ := CliqueBound.FiniteKernel.stochastic_lazy hP
  have hpt := CliqueBound.FiniteKernel.preserves_lazy (label := CliqueWeights.EdgeState.src) (CliqueWeights.LocalWalk.transition_fixed_src (G := G) (w := w))
  have hrow (y : CliqueWeights.EdgeState G) (hy : y ∈ (CliqueWeights.LocalWalk.liftSet (G := G) e.src (CliqueWeights.enlarge G w t A))ᶜ) :
      (∑ z ∈ CliqueWeights.LocalWalk.liftSet (G := G) e.src A,
        CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e z * CliqueBound.FiniteKernel.lazy (CliqueWeights.LocalWalk.transition G w) z y) ≤
        if y.src = e.src then x ^ 2 * t * w y.dst else 0 := by
    by_cases hsrc : y.src = e.src
    · rw [if_pos hsrc]
      have hyout : y.dst ∉ CliqueWeights.enlarge G w t A := by
        intro h
        exact (Finset.mem_compl.1 hy) ((CliqueWeights.LocalWalk.mem_liftSet _ _ _).2 ⟨hsrc, h⟩)
      have hymass := (CliqueWeights.not_mem_enlarge G w t A hyout).2.le
      calc
        _ ≤ ∑ z ∈ CliqueWeights.LocalWalk.liftSet (G := G) e.src A,
            (if G.Adj z.dst y.dst then w z.dst else 0) * (x ^ 2 * w y.dst) := by
          apply Finset.sum_le_sum
          intro z hz
          have hzA := ((CliqueWeights.LocalWalk.mem_liftSet _ _ _).1 hz).2
          have hzy : z.dst ≠ y.dst := by
            intro h
            apply hyout
            exact CliqueWeights.subset_enlarge G w t A (h ▸ hzA)
          have h1 := CliqueWeights.LocalWalk.smoothed_density hw hx hc n e z
          have h2 := CliqueWeights.LocalWalk.lazy_neighbor_density hw hx hc z y hzy
          change CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e z ≤ x * w z.dst at h1
          have hm := mul_le_mul h1 h2 ((hQ z).1 y) (mul_pos hx (hw z.dst)).le
          by_cases hadj : G.Adj z.dst y.dst
          · simpa only [if_pos hadj] using hm.trans_eq (by rw [if_pos hadj]; ring)
          · simpa only [if_neg hadj, MulZeroClass.mul_zero, MulZeroClass.zero_mul] using hm
        _ = (∑ z ∈ CliqueWeights.LocalWalk.liftSet (G := G) e.src A,
            if G.Adj z.dst y.dst then w z.dst else 0) * (x ^ 2 * w y.dst) :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ CliqueWeights.mass w (A ∩ CliqueWeights.neighbors G y.dst) * (x ^ 2 * w y.dst) :=
          mul_le_mul_of_nonneg_right (CliqueWeights.LocalWalk.liftSet_adj_mass_le (fun u ↦ (hw u).le) _ _ _)
            (mul_nonneg (sq_nonneg x) (hw y.dst).le)
        _ ≤ t * (x ^ 2 * w y.dst) := mul_le_mul_of_nonneg_right hymass
          (mul_nonneg (sq_nonneg x) (hw y.dst).le)
        _ = _ := by ring
    · rw [if_neg hsrc]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro z hz
      have hzs := ((CliqueWeights.LocalWalk.mem_liftSet _ _ _).1 hz).1
      rw [hpt z y (fun h ↦ hsrc (h.symm.trans hzs)), MulZeroClass.mul_zero]
  calc
    _ ≤ ∑ y ∈ (CliqueWeights.LocalWalk.liftSet (G := G) e.src (CliqueWeights.enlarge G w t A))ᶜ,
        if y.src = e.src then x ^ 2 * t * w y.dst else 0 := Finset.sum_le_sum hrow
    _ ≤ ∑ y : CliqueWeights.EdgeState G, if y.src = e.src then x ^ 2 * t * w y.dst else 0 := by
      apply Finset.sum_le_univ_sum_of_nonneg
      intro y
      split_ifs
      · exact mul_nonneg (mul_nonneg (sq_nonneg x) ht) (hw _).le
      · exact le_rfl
    _ = _ := by
      rw [CliqueWeights.EdgeState.sum_fiber e.src (fun y ↦ x ^ 2 * t * w y), ← Finset.mul_sum]
      rfl

private lemma CliqueWeights.LocalWalk.reach_leakage {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 < w u) {x : ℝ} (hx : 0 < x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    {L t : ℝ} (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ L) (ht : 0 ≤ t)
    (n : ℕ) (e : CliqueWeights.EdgeState G) :
    CliqueBound.FiniteKernel.rowMass (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n) e
      (CliqueWeights.LocalWalk.liftSet (G := G) e.src (CliqueWeights.reach G w t e.dst n))ᶜ ≤ n * (x ^ 2 * t * L) := by
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx).trans_le (hc u v huv)
  have hP := CliqueWeights.LocalWalk.transition_stochastic hw hc0
  induction n with
  | zero =>
    simp only [CliqueBound.FiniteKernel.smoothed_zero, Nat.cast_zero, MulZeroClass.zero_mul, CliqueWeights.reach]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro f hf
    have hf' := Finset.mem_compl.1 hf
    by_cases hs : e.src = f.src
    · have ha : ¬G.Adj e.dst f.dst := by
        intro h
        exact hf' ((CliqueWeights.LocalWalk.mem_liftSet _ _ _).2 ⟨hs.symm, (CliqueWeights.mem_neighbors G _ _).2 h⟩)
      simp [CliqueWeights.LocalWalk.mem_liftSet, CliqueWeights.mem_neighbors, CliqueWeights.LocalWalk.transition, hs, ha]
    · exact CliqueWeights.LocalWalk.transition_fixed_src e f hs
  | succ n ih =>
    rw [CliqueBound.FiniteKernel.smoothed_succ_right]
    have h := CliqueBound.FiniteKernel.leakage_mul_le (CliqueBound.FiniteKernel.stochastic_smoothed hP n) (CliqueBound.FiniteKernel.stochastic_lazy hP) e
      (CliqueWeights.LocalWalk.liftSet (G := G) e.src (CliqueWeights.reach G w t e.dst n))
      (CliqueWeights.LocalWalk.liftSet (G := G) e.src (CliqueWeights.reach G w t e.dst (n+1)))
    have hinc := CliqueWeights.LocalWalk.incoming_good_le hw hx hc ht n e (CliqueWeights.reach G w t e.dst n)
    have hmass := mul_le_mul_of_nonneg_left (hL e.src) (mul_nonneg (sq_nonneg x) ht)
    simp only [CliqueWeights.reach] at h
    simp only [Nat.cast_add, Nat.cast_one]
    change CliqueBound.FiniteKernel.rowMass (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n * CliqueBound.FiniteKernel.lazy (CliqueWeights.LocalWalk.transition G w)) e
      (CliqueWeights.LocalWalk.liftSet (G := G) e.src (CliqueWeights.enlarge G w t (CliqueWeights.reach G w t e.dst n)))ᶜ ≤ _
    calc
      _ ≤ _ := h
      _ ≤ n * (x ^ 2 * t * L) + x ^ 2 * t * L :=
        add_le_add ih (hinc.trans hmass)
      _ = ((n : ℝ) + 1) * (x ^ 2 * t * L) := by ring

private lemma CliqueWeights.LocalWalk.law_rev {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (e : CliqueWeights.EdgeState G) : CliqueWeights.LocalWalk.law G w e.rev = CliqueWeights.LocalWalk.law G w e := by
  simp only [CliqueWeights.LocalWalk.law, CliqueWeights.EdgeState.src_rev, CliqueWeights.EdgeState.dst_rev, CliqueWeights.commonMass_comm G w e.dst e.src]
  ring

private lemma CliqueWeights.LocalWalk.law_bad_sum {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (B : V → Finset V) (hB : ∀ v, B v ⊆ CliqueWeights.neighbors G v) :
    (∑ e : CliqueWeights.EdgeState G, if e.src ∈ B e.dst then CliqueWeights.LocalWalk.law G w e else 0) =
      (∑ v, w v * CliqueWeights.crossMass G w (B v) (CliqueWeights.neighbors G v)) / CliqueWeights.LocalWalk.normalizer G w := by
  have hr := CliqueWeights.EdgeState.revEquiv (G := G) |>.sum_comp
    (fun e : CliqueWeights.EdgeState G ↦ if e.src ∈ B e.dst then CliqueWeights.LocalWalk.law G w e else 0)
  simp only [CliqueWeights.EdgeState.revEquiv, Equiv.coe_fn_mk, CliqueWeights.EdgeState.src_rev, CliqueWeights.EdgeState.dst_rev,
    CliqueWeights.LocalWalk.law_rev] at hr
  rw [← hr]
  unfold CliqueWeights.LocalWalk.law
  rw [CliqueWeights.EdgeState.sum_eq (fun u v ↦ if v ∈ B u then
    w u * w v * CliqueWeights.commonMass G w u v / CliqueWeights.LocalWalk.normalizer G w else 0)]
  simp_rw [CliqueWeights.crossMass_neighbors, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  have he : (CliqueWeights.neighbors G v).filter (fun u ↦ u ∈ B v) = B v :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 (hB v))
  rw [he]
  apply Finset.sum_congr rfl
  intro u _
  rw [CliqueWeights.commonMass_comm G w v u]
  ring

private lemma CliqueWeights.LocalWalk.law_bad_le {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    (hc : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v)
    (B : V → Finset V) (hB : ∀ v, B v ⊆ CliqueWeights.neighbors G v) {q : ℝ}
    (hb : ∀ v, CliqueWeights.crossMass G w (B v) (CliqueWeights.neighbors G v) ≤ q * CliqueWeights.triangleAt G w v) :
    (∑ e : CliqueWeights.EdgeState G, if e.src ∈ B e.dst then CliqueWeights.LocalWalk.law G w e else 0) ≤ q := by
  rw [CliqueWeights.LocalWalk.law_bad_sum B hB, div_le_iff₀ (CliqueWeights.LocalWalk.normalizer_pos hw hc)]
  calc
    _ ≤ ∑ v, w v * (q * CliqueWeights.triangleAt G w v) :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hb v) (hw v).le
    _ = q * CliqueWeights.LocalWalk.normalizer G w := by
      rw [CliqueWeights.LocalWalk.normalizer_eq, CliqueWeights.triangleMass_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

private lemma CliqueWeights.LocalWalk.entropy_good_row {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ u, 0 < w u) {x : ℝ} (hx : 0 < x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (e : CliqueWeights.EdgeState G) {b : ℝ} (hb : 1 ≤ b)
    (he : e.src ∉ CliqueWeights.badSet G w (fun v ↦ CliqueWeights.reach G w t v n) b e.dst) :
    CliqueBound.FiniteEntropy.entropy (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e) ≤
      Real.log 2 + Real.log b + (n * (x ^ 2 * t * Real.exp x)) * x := by
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx).trans_le (hc u v huv)
  have hP := CliqueWeights.LocalWalk.transition_stochastic hw hc0
  have hsmall : CliqueWeights.mass w (CliqueWeights.reach G w t e.dst n ∩ CliqueWeights.neighbors G e.src) ≤ b := by
    by_contra! h
    exact he (Finset.mem_filter.2 ⟨(CliqueWeights.mem_neighbors G _ _).2 e.adj.symm, h⟩)
  have h := CliqueBound.FiniteEntropy.entropy_supported_concentration (w := CliqueWeights.LocalWalk.vertexWeight G w)
    (CliqueWeights.LocalWalk.fiber G e.src) (CliqueWeights.LocalWalk.liftSet (G := G) e.src (CliqueWeights.reach G w t e.dst n))
    (CliqueWeights.LocalWalk.liftSet_subset_fiber _ _) (fun f _ ↦ hw f.dst) (CliqueBound.FiniteKernel.stochastic_smoothed hP n e)
    (CliqueWeights.LocalWalk.smoothed_supported n e) hb (Real.exp_pos x)
    (by change (∑ f ∈ CliqueWeights.LocalWalk.liftSet (G := G) e.src (CliqueWeights.reach G w t e.dst n), w f.dst) ≤ b
        rw [CliqueWeights.LocalWalk.sum_liftSet]; exact hsmall)
    (by rw [CliqueWeights.LocalWalk.fiber_mass]; exact hL _)
  rw [Real.log_exp] at h
  have hl := CliqueWeights.LocalWalk.reach_leakage hw hx hc hL ht n e
  rw [CliqueBound.FiniteKernel.rowMass_compl (CliqueBound.FiniteKernel.stochastic_smoothed hP n)] at hl
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl hx.le))

private lemma CliqueWeights.LocalWalk.averaged_entropy_bound {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    {x : ℝ} (hx : 0 < x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {b q : ℝ} (hb : 1 ≤ b)
    (hbad : (∑ e : CliqueWeights.EdgeState G,
      if e.src ∈ CliqueWeights.badSet G w (fun v ↦ CliqueWeights.reach G w t v n) b e.dst then CliqueWeights.LocalWalk.law G w e else 0) ≤ q) :
    CliqueBound.FiniteKernel.avgEntropy (CliqueWeights.LocalWalk.law G w) (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n) ≤
      Real.log 2 + Real.log b + (n * (x ^ 2 * t * Real.exp x)) * x + q * x := by
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx).trans_le (hc u v huv)
  have hmu := CliqueWeights.LocalWalk.law_isProb hw hc0
  let A := Real.log 2 + Real.log b + (n * (x ^ 2 * t * Real.exp x)) * x
  have hA : 0 ≤ A := by
    dsimp [A]
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlb : 0 ≤ Real.log b := Real.log_nonneg hb
    positivity
  have hrow (e : CliqueWeights.EdgeState G) :
      CliqueBound.FiniteEntropy.entropy (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e) ≤
        A + if e.src ∈ CliqueWeights.badSet G w (fun v ↦ CliqueWeights.reach G w t v n) b e.dst then x else 0 := by
    split_ifs with he
    · exact (CliqueWeights.LocalWalk.entropy_bounds hw hx hc hL n e).2.trans (by linarith)
    · simpa only [add_zero] using CliqueWeights.LocalWalk.entropy_good_row hw hx hc hL ht n e hb he
  calc
    _ ≤ ∑ e, CliqueWeights.LocalWalk.law G w e *
        (A + if e.src ∈ CliqueWeights.badSet G w (fun v ↦ CliqueWeights.reach G w t v n) b e.dst then x else 0) :=
      Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hrow e) (hmu.1 e)
    _ = A + (∑ e : CliqueWeights.EdgeState G,
        if e.src ∈ CliqueWeights.badSet G w (fun v ↦ CliqueWeights.reach G w t v n) b e.dst then CliqueWeights.LocalWalk.law G w e else 0) * x := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmu.2, one_mul, mul_ite, MulZeroClass.mul_zero]
      rw [Finset.sum_mul]
      simp only [ite_mul, MulZeroClass.zero_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad hx.le)

private lemma CliqueWeights.LocalWalk.avg_entropy_lower {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    {x : ℝ} (hx : 0 < x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x) (n : ℕ) :
    -Real.log x ≤ CliqueBound.FiniteKernel.avgEntropy (CliqueWeights.LocalWalk.law G w) (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n) := by
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx).trans_le (hc u v huv)
  have hmu := CliqueWeights.LocalWalk.law_isProb hw hc0
  calc
    _ = (∑ e, CliqueWeights.LocalWalk.law G w e) * (-Real.log x) := by rw [hmu.2, one_mul]
    _ = ∑ e, CliqueWeights.LocalWalk.law G w e * (-Real.log x) := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
      (CliqueWeights.LocalWalk.entropy_bounds hw hx hc hL n e).1 (hmu.1 e)

private lemma CliqueWeights.LocalWalk.avg_entropy_upper {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    {C x : ℝ} (hC : 0 ≤ C) (hCross : CliqueWeights.CrossBound G w C) (hx : 32 ≤ x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x)
    (n : ℕ) (hn : (n : ℝ) ≤ 2 * x) :
    CliqueBound.FiniteKernel.avgEntropy (CliqueWeights.LocalWalk.law G w) (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n) ≤
      CliqueWeights.entropyConstant C * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx0).trans_le (hc u v huv)
  have hbad := CliqueWeights.LocalWalk.law_bad_le hw hc0
    (CliqueWeights.badSet G w (fun u ↦ CliqueWeights.reach G w (CliqueBound.Numerical.threshold x) u n) (x ^ 8))
    (CliqueWeights.badSet_subset G w _ _) (CliqueWeights.reach_bad_cross G (fun u ↦ (hw u).le) hC hCross hx hL hc hn)
  have hb : (1 : ℝ) ≤ x ^ 8 := one_le_pow₀ hx1
  have h := CliqueWeights.LocalWalk.averaged_entropy_bound hw hx0 hc hL (CliqueBound.Numerical.threshold_pos hx0).le n hb hbad
  rw [Real.log_pow] at h
  have hleak : ((n : ℝ) * (x ^ 2 * CliqueBound.Numerical.threshold x * Real.exp x)) * x ≤ 1 := by
    rw [CliqueBound.Numerical.leakage_factor hx0]
    calc
      _ = (n : ℝ) / x ^ 3 := by field_simp [hx0.ne']
      _ ≤ (2 * x) / x ^ 3 := div_le_div_of_nonneg_right hn (pow_pos hx0 3).le
      _ = 2 / x ^ 2 := by field_simp [hx0.ne']
      _ ≤ 1 := (div_le_iff₀ (pow_pos hx0 2)).2 (by nlinarith)
  have hE := CliqueWeights.exceptionalConstant_nonneg hC
  have hq : (CliqueWeights.exceptionalConstant C / x ^ 4) * x ≤ CliqueWeights.exceptionalConstant C * Real.log x := by
    calc
      _ = CliqueWeights.exceptionalConstant C / x ^ 3 := by field_simp [hx0.ne']
      _ ≤ CliqueWeights.exceptionalConstant C := (div_le_iff₀ (pow_pos hx0 3)).2 (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hx1 (n := 3)) hE)
      _ ≤ _ := by nlinarith [(CliqueBound.Numerical.log_bounds hx).1]
  have hl2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hl1 := (CliqueBound.Numerical.log_bounds hx).1
  unfold CliqueWeights.entropyConstant
  norm_num only [Nat.cast_ofNat] at h
  linarith

private noncomputable def CliqueWeights.LocalWalk.rowDistance {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (n : ℕ) : ℝ :=
  ∑ e : CliqueWeights.EdgeState G, CliqueWeights.LocalWalk.law G w e * ∑ f, CliqueWeights.LocalWalk.transition G w e f *
    CliqueBound.FiniteEntropy.tv (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n e) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) n f)

private lemma CliqueWeights.LocalWalk.exists_smooth_index {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    {C x : ℝ} (hC : 1 ≤ C) (hCross : CliqueWeights.CrossBound G w C) (hx : 32 ≤ x)
    (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x) :
    ∃ j < ⌈x⌉₊,
      CliqueBound.FiniteKernel.avgEntropy (CliqueWeights.LocalWalk.law G w) (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) j) ≤
        CliqueWeights.entropyConstant C * Real.log x ∧
      CliqueWeights.LocalWalk.rowDistance (G := G) (w := w) j ≤ CliqueWeights.smoothingConstant C * Real.sqrt (Real.log x / x) := by
  have hx0 : 0 < x := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx0).trans_le (hc u v huv)
  have hmu := CliqueWeights.LocalWalk.law_isProb hw hc0
  have hP := CliqueWeights.LocalWalk.transition_stochastic hw hc0
  have hs := CliqueBound.FiniteKernel.stationary_of_reversible hP (CliqueWeights.LocalWalk.transition_reversible hw hc0)
  have hceil := CliqueBound.Numerical.ceil_bounds hx
  have hlow := CliqueWeights.LocalWalk.avg_entropy_lower hw hx0 hc hL 0
  have hupp := CliqueWeights.LocalWalk.avg_entropy_upper hw hC0 hCross hx hc hL ⌈x⌉₊ hceil.2.2
  have hD : CliqueBound.FiniteKernel.avgEntropy (CliqueWeights.LocalWalk.law G w) (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) ⌈x⌉₊) -
      CliqueBound.FiniteKernel.avgEntropy (CliqueWeights.LocalWalk.law G w) (CliqueWeights.LocalWalk.vertexWeight G w) (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) 0) ≤
      (CliqueWeights.entropyConstant C + 1) * Real.log x := by linarith
  obtain ⟨j, hj, hdist⟩ := CliqueBound.FiniteKernel.exists_smoothed_row_distance hmu (fun e ↦ hw e.dst) hP hs hceil.1 hD
  refine ⟨j, hj, ?_, ?_⟩
  · exact (CliqueBound.FiniteKernel.smoothed_entropy_mono hmu (fun e ↦ hw e.dst) hP hs (Nat.le_of_lt hj)).trans hupp
  · have hA : 0 ≤ CliqueWeights.entropyConstant C + 1 := by
      have := CliqueWeights.exceptionalConstant_nonneg hC0
      unfold CliqueWeights.entropyConstant
      linarith
    have hlog : 0 ≤ Real.log x := ((CliqueBound.Numerical.log_bounds hx).1.trans' (by norm_num))
    have href : CliqueWeights.LocalWalk.rowDistance (G := G) (w := w) j ^ 2 ≤
        4 * ((CliqueWeights.entropyConstant C + 1) * Real.log x) / x := by
      exact hdist.trans (div_le_div_of_nonneg_left (by positivity) hx0 hceil.2.1)
    have hf : 0 ≤ Real.log x / x := div_nonneg hlog hx0.le
    have hsq : (CliqueWeights.smoothingConstant C * Real.sqrt (Real.log x / x)) ^ 2 =
        4 * ((CliqueWeights.entropyConstant C + 1) * Real.log x) / x := by
      rw [mul_pow, CliqueWeights.smoothingConstant, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hf]
      ring
    have hn : 0 ≤ CliqueWeights.smoothingConstant C * Real.sqrt (Real.log x / x) := by
      unfold CliqueWeights.smoothingConstant
      positivity
    nlinarith

private noncomputable def CliqueWeights.edgeStateDecEqHere7 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private lemma CliqueWeights.LocalWalk.triangle_pair_sum {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    (hc : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v)
    (f : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G → ℝ) :
    (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * f t.edge12 t.edge13) =
      CliqueWeights.LocalWalk.normalizer G w * ∑ e, CliqueWeights.LocalWalk.law G w e * ∑ z, CliqueWeights.LocalWalk.transition G w e z * f e z := by
  rw [CliqueWeights.TriangleState.corner_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro z _
  have he := (hc _ _ e.adj).ne'
  have hZ := (CliqueWeights.LocalWalk.normalizer_pos hw hc).ne'
  by_cases hs : e.src = z.src
  · by_cases ha : G.Adj e.dst z.dst
    · simp only [hs, ha, true_and, ↓reduceIte, CliqueWeights.LocalWalk.transition, CliqueWeights.LocalWalk.law]
      rw [hs] at he
      field_simp
    · simp [CliqueWeights.EdgeState.adj, hs, ha, CliqueWeights.LocalWalk.transition]
  · simp [CliqueWeights.EdgeState.adj, hs, CliqueWeights.LocalWalk.transition]

private lemma CliqueWeights.LocalWalk.triangle_edge_sum {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} [Nonempty (CliqueWeights.EdgeState G)] (hw : ∀ u, 0 < w u)
    (hc : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v) (f : CliqueWeights.EdgeState G → ℝ) :
    (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * f t.edge12) =
      CliqueWeights.LocalWalk.normalizer G w * ∑ e, CliqueWeights.LocalWalk.law G w e * f e := by
  rw [CliqueWeights.LocalWalk.triangle_pair_sum hw hc (fun e _ ↦ f e)]
  simp only [← Finset.sum_mul, (CliqueWeights.LocalWalk.transition_stochastic hw hc _).2, one_mul]

private noncomputable abbrev CliqueBound.FiniteCoupling.Law {I : Type u} [DecidableEq I] [Fintype I] (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

private noncomputable def CliqueBound.FiniteCoupling.dist {I : Type u} [DecidableEq I] [Fintype I] (p q : I → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

private noncomputable def CliqueBound.FiniteCoupling.push {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] (p : I → ℝ) (f : I → J) (y : J) : ℝ := ∑ i, if f i = y then p i else 0

private noncomputable def CliqueBound.FiniteCoupling.mix {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] (p : I → ℝ) (q : I → J → ℝ) (y : J) : ℝ := ∑ i, p i * q i y

private lemma CliqueBound.FiniteCoupling.sum_push {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] [Fintype J] (p : I → ℝ) (f : I → J) (g : J → ℝ) :
    ∑ y, CliqueBound.FiniteCoupling.push p f y * g y = ∑ i, p i * g (f i) := by
  simp only [CliqueBound.FiniteCoupling.push, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

private lemma CliqueBound.FiniteCoupling.law_push {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] [Fintype J] {p : I → ℝ} (hp : CliqueBound.FiniteCoupling.Law p) (f : I → J) : CliqueBound.FiniteCoupling.Law (CliqueBound.FiniteCoupling.push p f) := by
  refine ⟨fun y ↦ Finset.sum_nonneg fun i _ ↦ by split_ifs <;> simp_all, ?_⟩
  have h := CliqueBound.FiniteCoupling.sum_push p f (fun _ ↦ 1)
  simpa [hp.2] using h

private lemma CliqueBound.FiniteCoupling.sum_mix {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] [Fintype J] (p : I → ℝ) (q : I → J → ℝ) (g : J → ℝ) :
    ∑ y, CliqueBound.FiniteCoupling.mix p q y * g y = ∑ i, p i * ∑ y, q i y * g y := by
  simp only [CliqueBound.FiniteCoupling.mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma CliqueBound.FiniteCoupling.law_mix {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] [Fintype J] {p : I → ℝ} {q : I → J → ℝ} (hp : CliqueBound.FiniteCoupling.Law p) (hq : ∀ i, CliqueBound.FiniteCoupling.Law (q i)) :
    CliqueBound.FiniteCoupling.Law (CliqueBound.FiniteCoupling.mix p q) := by
  refine ⟨fun y ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) ((hq i).1 y), ?_⟩
  have h := CliqueBound.FiniteCoupling.sum_mix p q (fun _ ↦ 1)
  simpa only [mul_one, (hq _).2, hp.2] using h

private lemma CliqueBound.FiniteCoupling.law_dirac {J : Type v} [DecidableEq J] [Fintype J] (j : J) : CliqueBound.FiniteCoupling.Law (fun y ↦ if y = j then (1 : ℝ) else 0) := by
  constructor
  · intro y; dsimp; split_ifs <;> norm_num
  · simp

private lemma CliqueBound.FiniteCoupling.prob_event_le_one {I : Type u} [DecidableEq I] [Fintype I] {p : I → ℝ} (hp : CliqueBound.FiniteCoupling.Law p) (b : I → Prop) [DecidablePred b] :
    (∑ i, if b i then p i else 0) ≤ 1 := by
  rw [← hp.2]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp_all

private lemma CliqueBound.FiniteCoupling.expected_indicator_push {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] [Fintype J] {p : I → ℝ} (f : I → J) (b : J → Prop) [DecidablePred b] :
    (∑ y, if b y then CliqueBound.FiniteCoupling.push p f y else 0) = ∑ i, if b (f i) then p i else 0 := by
  simpa only [mul_ite, mul_one, MulZeroClass.mul_zero] using CliqueBound.FiniteCoupling.sum_push p f (fun y ↦ if b y then 1 else 0)

private lemma CliqueBound.FiniteCoupling.expected_indicator_mix {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] [Fintype J] (p : I → ℝ) (q : I → J → ℝ) (b : J → Prop) [DecidablePred b] :
    (∑ y, if b y then CliqueBound.FiniteCoupling.mix p q y else 0) =
      ∑ i, p i * ∑ y, if b y then q i y else 0 := by
  simpa only [mul_ite, mul_one, MulZeroClass.mul_zero] using CliqueBound.FiniteCoupling.sum_mix p q (fun y ↦ if b y then 1 else 0)

private lemma CliqueBound.FiniteCoupling.exists_threshold_law {I : Type u} [DecidableEq I] [Fintype I] (a : I → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    ∃ q : Finset I → ℝ, CliqueBound.FiniteCoupling.Law q ∧
      (∀ i, (∑ A, if i ∈ A then q A else 0) = a i) ∧
      (∀ i j, (∑ A, if i ∈ A ∧ j ∈ A then q A else 0) = Min.min (a i) (a j)) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.MeasureSpace.volume.restrict (Set.Icc 0 1)
  have : MeasureTheory.IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Icc]
  let f : ℝ → Finset I := fun t ↦ Finset.univ.filter (fun i ↦ t ≤ a i)
  have hf : ∀ A, MeasurableSet (f ⁻¹' {A}) := by
    intro A
    have heq : f ⁻¹' {A} = ⋂ i, {t : ℝ | (t ≤ a i ↔ i ∈ A)} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff,
        f, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ A
    · simpa only [hi, iff_true, Set.Iic] using (measurableSet_Iic : MeasurableSet (Set.Iic (a i)))
    · simpa only [hi, iff_false, not_le, Set.Ioi] using (measurableSet_Ioi : MeasurableSet (Set.Ioi (a i)))
  let q : Finset I → ℝ := fun A ↦ μ.real (f ⁻¹' {A})
  have hevent (b : Finset I → Prop) [DecidablePred b] :
      (∑ A, if b A then q A else 0) = μ.real {t | b (f t)} := by
    rw [← Finset.sum_filter]
    have h := MeasureTheory.sum_measureReal_preimage_singleton (μ := μ) (Finset.univ.filter b) (fun A _ ↦ hf A)
    convert h using 1; simp
  have hmass (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
      μ.real {t | t ≤ c} = c := by
    change (MeasureTheory.MeasureSpace.volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic c) = c
    rw [MeasureTheory.measureReal_restrict_apply measurableSet_Iic]
    have heq : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨ht, h0, _⟩; exact ⟨h0, ht⟩
      · rintro ⟨h0, htc⟩; exact ⟨htc, h0, htc.trans hc1⟩
    change MeasureTheory.MeasureSpace.volume.real (Set.Iic c ∩ Set.Icc (0 : ℝ) 1) = _
    rw [heq, MeasureTheory.measureReal_def, Real.volume_Icc]
    simpa using ENNReal.toReal_ofReal hc0
  refine ⟨q, ⟨fun A ↦ MeasureTheory.measureReal_nonneg, ?_⟩, ?_, ?_⟩
  · have h := hevent (fun _ ↦ True)
    simpa [μ, MeasureTheory.measureReal_def, Real.volume_Icc] using h
  · intro i
    trans μ.real {t | i ∈ f t}
    · exact hevent (fun A ↦ i ∈ A)
    simpa only [f, Finset.mem_filter, Finset.mem_univ, true_and] using hmass (a i) (ha0 i) (ha1 i)
  · intro i j
    trans μ.real {t | i ∈ f t ∧ j ∈ f t}
    · exact hevent (fun A ↦ i ∈ A ∧ j ∈ A)
    simpa only [f, Finset.mem_filter, Finset.mem_univ, true_and, le_min_iff] using
      hmass (Min.min (a i) (a j)) (le_min (ha0 i) (ha0 j)) ((min_le_left _ _).trans (ha1 i))

private lemma CliqueBound.FiniteCoupling.joint_of_trials {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] {E : Type z} [DecidableEq E] [Fintype I] [Fintype J] [Fintype E] [Nonempty J] (p : I → J → ℝ) (hp : ∀ i, CliqueBound.FiniteCoupling.Law (p i))
    (t : E → ℝ) (ht : ∀ e, 0 ≤ t e) (A : E → Finset I) (label : E → J)
    (hmarg : ∀ i y, (∑ e, if i ∈ A e ∧ label e = y then t e else 0) = p i y)
    (D : I → I → ℝ)
    (hpair : ∀ i j,
      (∑ e, if Xor (i ∈ A e) (j ∈ A e) then t e else 0) ≤
        D i j * (∑ e, if i ∈ A e ∨ j ∈ A e then t e else 0)) :
    ∃ q : (I → J) → ℝ, CliqueBound.FiniteCoupling.Law q ∧
      (∀ i y, (∑ f, if f i = y then q f else 0) = p i y) ∧
      (∀ i j, (∑ f, if f i ≠ f j then q f else 0) ≤ D i j) := by
  have hacc (i : I) : (∑ e, if i ∈ A e then t e else 0) = 1 := by
    have h := congrArg (fun g : J → ℝ ↦ ∑ y, g y) (funext (hmarg i))
    change (∑ y, ∑ e, if i ∈ A e ∧ label e = y then t e else 0) = ∑ y, p i y at h
    rw [Finset.sum_comm, (hp i).2] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases hi : i ∈ A e <;> simp [hi]
  let base : I → J := fun _ ↦ Classical.choice (inferInstance : Nonempty J)
  have hpartial (S : Finset I) :
      ∃ q : (I → J) → ℝ, CliqueBound.FiniteCoupling.Law q ∧
        (∀ i ∈ S, ∀ y, (∑ f, if f i = y then q f else 0) = p i y) ∧
        (∀ i ∈ S, ∀ j ∈ S, (∑ f, if f i ≠ f j then q f else 0) ≤ D i j) := by
    refine Finset.strongInductionOn S ?_
    intro S ih
    by_cases hS : S.Nonempty
    · let active : E → Prop := fun e ↦ (S ∩ A e).Nonempty
      let r : E → ℝ := fun e ↦ if active e then t e else 0
      let Q : ℝ := ∑ e, r e
      have hr (e : E) : 0 ≤ r e := by dsimp [r]; split_ifs <;> simp_all
      have hactive (i : I) (hi : i ∈ S) (e : E) (ha : i ∈ A e) : active e :=
        ⟨i, Finset.mem_inter.2 ⟨hi, ha⟩⟩
      have hQ : 0 < Q := by
        obtain ⟨i, hi⟩ := hS
        have hle : (∑ e, if i ∈ A e then t e else 0) ≤ Q := by
          apply Finset.sum_le_sum
          intro e _
          by_cases ha : i ∈ A e
          · simp only [ha, ↓reduceIte, r, hactive i hi e ha, le_refl]
          · simpa only [ha, ↓reduceIte] using hr e
        rw [hacc] at hle
        linarith
      have hrec (e : E) : ∃ q : (I → J) → ℝ, CliqueBound.FiniteCoupling.Law q ∧
          (active e →
            (∀ i ∈ S \ A e, ∀ y, (∑ f, if f i = y then q f else 0) = p i y) ∧
            (∀ i ∈ S \ A e, ∀ j ∈ S \ A e,
              (∑ f, if f i ≠ f j then q f else 0) ≤ D i j)) := by
        by_cases he : active e
        · have hlt : S \ A e ⊂ S := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, ?_⟩
            intro heq
            obtain ⟨i, hi⟩ := he
            obtain ⟨hiS, hiA⟩ := Finset.mem_inter.1 hi
            rw [← heq] at hiS
            exact (Finset.mem_sdiff.1 hiS).2 hiA
          obtain ⟨q, hq, hqm, hqd⟩ := ih (S \ A e) hlt
          exact ⟨q, hq, fun _ ↦ ⟨hqm, hqd⟩⟩
        · exact ⟨_, CliqueBound.FiniteCoupling.law_dirac base, fun h ↦ (he h).elim⟩
      choose q hq hqrec using hrec
      let update : E → (I → J) → (I → J) :=
        fun e f i ↦ if i ∈ A e then label e else f i
      let coeff : E → ℝ := fun e ↦ r e / Q
      have hcoeff : CliqueBound.FiniteCoupling.Law coeff := by
        refine ⟨fun e ↦ div_nonneg (hr e) hQ.le, ?_⟩
        dsimp [coeff]
        rw [← Finset.sum_div]
        exact div_self hQ.ne'
      let out : (I → J) → ℝ := CliqueBound.FiniteCoupling.mix coeff (fun e ↦ CliqueBound.FiniteCoupling.push (q e) (update e))
      refine ⟨out, CliqueBound.FiniteCoupling.law_mix hcoeff (fun e ↦ CliqueBound.FiniteCoupling.law_push (hq e) (update e)), ?_, ?_⟩
      · intro i hi y
        change (∑ f, if f i = y then CliqueBound.FiniteCoupling.mix coeff (fun e ↦ CliqueBound.FiniteCoupling.push (q e) (update e)) f else 0) = _
        rw [CliqueBound.FiniteCoupling.expected_indicator_mix]
        simp_rw [CliqueBound.FiniteCoupling.expected_indicator_push]
        have heq (e : E) :
            r e * (∑ f, if update e f i = y then q e f else 0) =
              (if i ∈ A e ∧ label e = y then t e else 0) +
                p i y * (r e - if i ∈ A e then t e else 0) := by
          by_cases ha : i ∈ A e
          · have hb := hactive i hi e ha
            simp only [update, ha, ↓reduceIte, r, hb, true_and, sub_self, MulZeroClass.mul_zero, add_zero,
              Finset.sum_ite_irrel, (hq e).2]
            split_ifs <;> simp
          · have hni : i ∈ S \ A e := Finset.mem_sdiff.2 ⟨hi, ha⟩
            by_cases hb : active e
            · have hm := (hqrec e hb).1 i hni y
              simp only [update, ha, ↓reduceIte, false_and, r, hb, sub_zero, zero_add] at *
              rw [hm]
              ring
            · simp [r, hb, ha]
        simp only [coeff, div_mul_eq_mul_div, ← Finset.sum_div]
        simp_rw [heq]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hmarg, hacc]
        change (p i y + p i y * (Q - 1)) / Q = p i y
        field_simp
        ring
      · intro i hi j hj
        change (∑ f, if f i ≠ f j then CliqueBound.FiniteCoupling.mix coeff (fun e ↦ CliqueBound.FiniteCoupling.push (q e) (update e)) f else 0) ≤ _
        have hem : (∑ f, if f i ≠ f j then CliqueBound.FiniteCoupling.mix coeff (fun e ↦ CliqueBound.FiniteCoupling.push (q e) (update e)) f else 0) =
            ∑ e, coeff e * ∑ f, if f i ≠ f j then CliqueBound.FiniteCoupling.push (q e) (update e) f else 0 :=
          CliqueBound.FiniteCoupling.expected_indicator_mix coeff (fun e ↦ CliqueBound.FiniteCoupling.push (q e) (update e)) (fun f ↦ f i ≠ f j)
        rw [hem]
        simp_rw [CliqueBound.FiniteCoupling.expected_indicator_push]
        have he (e : E) :
            r e * (∑ f, if update e f i ≠ update e f j then q e f else 0) ≤
              D i j * r e + (if Xor (i ∈ A e) (j ∈ A e) then t e else 0) -
                D i j * (if i ∈ A e ∨ j ∈ A e then t e else 0) := by
          by_cases hai : i ∈ A e <;> by_cases haj : j ∈ A e
          · have hb := hactive i hi e hai
            simp [update, hai, haj, r, hb, Xor]
          · have hb := hactive i hi e hai
            have hle := mul_le_mul_of_nonneg_left
              (CliqueBound.FiniteCoupling.prob_event_le_one (hq e) (fun f ↦ label e ≠ f j)) (ht e)
            simpa [update, hai, haj, r, hb, Xor] using hle
          · have hb := hactive j hj e haj
            have hle := mul_le_mul_of_nonneg_left
              (CliqueBound.FiniteCoupling.prob_event_le_one (hq e) (fun f ↦ f i ≠ label e)) (ht e)
            simpa [update, hai, haj, r, hb, Xor] using hle
          · by_cases hb : active e
            · have hle := mul_le_mul_of_nonneg_left
                ((hqrec e hb).2 i (Finset.mem_sdiff.2 ⟨hi, hai⟩) j (Finset.mem_sdiff.2 ⟨hj, haj⟩)) (ht e)
              simpa [update, hai, haj, r, hb, Xor, mul_comm] using hle
            · simp [r, hb, hai, haj, Xor]
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ ↦ he e)
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
        have hbound : (∑ e, r e * ∑ f, if update e f i ≠ update e f j then q e f else 0) ≤
            D i j * Q := by
          have hpij := hpair i j
          dsimp [Q]
          linarith
        simp only [coeff, div_mul_eq_mul_div, ← Finset.sum_div]
        exact (div_le_iff₀ hQ).2 (by nlinarith [hbound])
    · refine ⟨_, CliqueBound.FiniteCoupling.law_dirac base, ?_, ?_⟩ <;> simp_all
  obtain ⟨q, hq, hm, hd⟩ := hpartial Finset.univ
  exact ⟨q, hq, fun i ↦ hm i (Finset.mem_univ i), fun i j ↦ hd i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

private lemma CliqueBound.FiniteCoupling.sum_abs_eq (a b : ℝ) : a + b - 2 * Min.min a b = |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

private lemma CliqueBound.FiniteCoupling.shared_rejection {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] [Fintype J] [Nonempty J] (p : I → J → ℝ) (hp : ∀ i, CliqueBound.FiniteCoupling.Law (p i)) :
    ∃ q : (I → J) → ℝ, CliqueBound.FiniteCoupling.Law q ∧
      (∀ i y, (∑ f, if f i = y then q f else 0) = p i y) ∧
      (∀ i j, (∑ f, if f i ≠ f j then q f else 0) ≤
        2 * CliqueBound.FiniteCoupling.dist (p i) (p j) / (1 + CliqueBound.FiniteCoupling.dist (p i) (p j))) := by
  have hbound (i : I) (y : J) : p i y ≤ 1 := by
    rw [← (hp i).2]
    exact Finset.single_le_sum (fun z _ ↦ (hp i).1 z) (Finset.mem_univ y)
  have hex (y : J) := CliqueBound.FiniteCoupling.exists_threshold_law (fun i ↦ p i y) (fun i ↦ (hp i).1 y) (fun i ↦ hbound i y)
  choose q hq hsingle hboth using hex
  let t : J × Finset I → ℝ := fun e ↦ q e.1 e.2
  have hmarg (i : I) (y : J) :
      (∑ e : J × Finset I, if i ∈ e.2 ∧ e.1 = y then t e else 0) = p i y := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ z, if z = y then (∑ A, if i ∈ A then q z A else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z = y <;> simp [hz, t]
      _ = _ := by simp [hsingle]
  have hxor (i j : I) (y : J) :
      (∑ A, if Xor (i ∈ A) (j ∈ A) then q y A else 0) = |p i y - p j y| := by
    calc
      _ = ∑ A, ((if i ∈ A then q y A else 0) + (if j ∈ A then q y A else 0) -
          2 * (if i ∈ A ∧ j ∈ A then q y A else 0)) := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi, hj, Xor]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsingle, hsingle, hboth]
        exact CliqueBound.FiniteCoupling.sum_abs_eq _ _
  have hor (i j : I) (y : J) :
      (∑ A, if i ∈ A ∨ j ∈ A then q y A else 0) =
        (p i y + p j y + |p i y - p j y|) / 2 := by
    calc
      _ = ∑ A, ((if i ∈ A then q y A else 0) + (if j ∈ A then q y A else 0) -
          (if i ∈ A ∧ j ∈ A then q y A else 0)) := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi, hj]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsingle, hsingle, hboth]
        linarith [CliqueBound.FiniteCoupling.sum_abs_eq (p i y) (p j y)]
  have hdist0 (i j : I) : 0 ≤ CliqueBound.FiniteCoupling.dist (p i) (p j) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  apply CliqueBound.FiniteCoupling.joint_of_trials p hp t (fun e ↦ (hq e.1).1 e.2) Prod.snd Prod.fst hmarg
    (fun i j ↦ 2 * CliqueBound.FiniteCoupling.dist (p i) (p j) / (1 + CliqueBound.FiniteCoupling.dist (p i) (p j)))
  intro i j
  have hden : 1 + CliqueBound.FiniteCoupling.dist (p i) (p j) ≠ 0 := by linarith [hdist0 i j]
  have hX : (∑ e : J × Finset I, if Xor (i ∈ e.2) (j ∈ e.2) then t e else 0) =
      2 * CliqueBound.FiniteCoupling.dist (p i) (p j) := by
    rw [Fintype.sum_prod_type]
    simp only [t, hxor, CliqueBound.FiniteCoupling.dist]
    ring
  have hU : (∑ e : J × Finset I, if i ∈ e.2 ∨ j ∈ e.2 then t e else 0) =
      1 + CliqueBound.FiniteCoupling.dist (p i) (p j) := by
    rw [Fintype.sum_prod_type]
    simp only [t, hor, ← Finset.sum_div, Finset.sum_add_distrib, (hp i).2, (hp j).2, CliqueBound.FiniteCoupling.dist]
    ring
  change (∑ e : J × Finset I, if Xor (i ∈ e.2) (j ∈ e.2) then t e else 0) ≤ _
  rw [hX, hU, div_mul_cancel₀ _ hden]

private lemma CliqueBound.FiniteCoupling.sharp_bound_le {I : Type u} [DecidableEq I] [Fintype I] (p q : I → ℝ) : 2 * CliqueBound.FiniteCoupling.dist p q / (1 + CliqueBound.FiniteCoupling.dist p q) ≤ 2 * CliqueBound.FiniteCoupling.dist p q := by
  have hd : 0 ≤ CliqueBound.FiniteCoupling.dist p q := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  apply div_le_self (by positivity) (by linarith)

private lemma CliqueBound.FiniteCoupling.positive_output {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] [Fintype J] {p : I → J → ℝ} {q : (I → J) → ℝ} (hq : CliqueBound.FiniteCoupling.Law q)
    (hm : ∀ i y, (∑ f, if f i = y then q f else 0) = p i y)
    {f : I → J} (hf : 0 < q f) (i : I) : 0 < p i (f i) := by
  rw [← hm]
  exact hf.trans_le (by
    have h := Finset.single_le_sum (s := Finset.univ) (a := f)
      (f := fun g ↦ if g i = f i then q g else 0)
      (fun g _ ↦ by split_ifs <;> simp_all [hq.1 g]) (Finset.mem_univ f)
    simpa using h)

private lemma CliqueBound.FiniteCoupling.marginal_expectation {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] [Fintype I] [Fintype J] {p : I → J → ℝ} {q : (I → J) → ℝ}
    (hm : ∀ i y, (∑ f, if f i = y then q f else 0) = p i y) (i : I) (g : J → ℝ) :
    (∑ f, q f * g (f i)) = ∑ y, p i y * g y := by
  have h := CliqueBound.FiniteCoupling.sum_push q (fun f ↦ f i) g
  simpa only [CliqueBound.FiniteCoupling.push, hm] using h.symm

private lemma CliqueBound.FiniteCoupling.exists_positive_ge {I : Type u} [DecidableEq I] [Fintype I] {q : I → ℝ} (hq : CliqueBound.FiniteCoupling.Law q) (f : I → ℝ) {L : ℝ}
    (hL : L ≤ ∑ i, q i * f i) : ∃ i, 0 < q i ∧ L ≤ f i := by
  by_contra h
  have hf : ∀ i, 0 < q i → f i < L := by
    intro i hi
    by_contra hn
    exact h ⟨i, hi, le_of_not_gt hn⟩
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) ↦ hq.1 j)).1
    (show 0 < ∑ j, q j by rw [hq.2]; norm_num)
  have hlt : (∑ j, q j * f j) < ∑ j, q j * L := by
    apply Finset.sum_lt_sum
    · intro j _
      rcases (hq.1 j).eq_or_lt with hj | hj
      · simp [← hj]
      · exact (mul_lt_mul_of_pos_left (hf j hj) hj).le
    · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hf i hi) hi⟩
  rw [← Finset.sum_mul, hq.2, one_mul] at hlt
  linarith

private noncomputable def CliqueBound.FiniteCoupling.bad (p : Prop) : ℝ := if p then 0 else 1

private lemma CliqueBound.FiniteCoupling.bad_and (p q : Prop) : CliqueBound.FiniteCoupling.bad (p ∧ q) ≤ CliqueBound.FiniteCoupling.bad p + CliqueBound.FiniteCoupling.bad q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [CliqueBound.FiniteCoupling.bad, hp, hq]

private noncomputable def CliqueWeights.edgeStateDecEqHere8 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private lemma CliqueWeights.Splitting.bad_survives {V : Type u} {G : SimpleGraph V} (F : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) (good : CliqueWeights.EdgeState G → Prop)
    (t : CliqueWeights.TriangleState G) :
    CliqueBound.FiniteCoupling.bad (CliqueWeights.Splitting.Survives F good t) ≤ CliqueBound.FiniteCoupling.bad (F t.edge12 = F t.edge13) +
      CliqueBound.FiniteCoupling.bad (F t.edge12.rev = F t.edge23) + CliqueBound.FiniteCoupling.bad (F t.edge13.rev = F t.edge23.rev) +
      CliqueBound.FiniteCoupling.bad (good t.edge12) + CliqueBound.FiniteCoupling.bad (good t.edge12.rev) + CliqueBound.FiniteCoupling.bad (good t.edge13) +
      CliqueBound.FiniteCoupling.bad (good t.edge13.rev) + CliqueBound.FiniteCoupling.bad (good t.edge23) + CliqueBound.FiniteCoupling.bad (good t.edge23.rev) := by
  unfold CliqueWeights.Splitting.Survives
  have h1 := CliqueBound.FiniteCoupling.bad_and (F t.edge12 = F t.edge13)
    (F t.edge12.rev = F t.edge23 ∧ F t.edge13.rev = F t.edge23.rev ∧
      good t.edge12 ∧ good t.edge12.rev ∧ good t.edge13 ∧ good t.edge13.rev ∧
      good t.edge23 ∧ good t.edge23.rev)
  have h2 := CliqueBound.FiniteCoupling.bad_and (F t.edge12.rev = F t.edge23)
    (F t.edge13.rev = F t.edge23.rev ∧ good t.edge12 ∧ good t.edge12.rev ∧
      good t.edge13 ∧ good t.edge13.rev ∧ good t.edge23 ∧ good t.edge23.rev)
  have h3 := CliqueBound.FiniteCoupling.bad_and (F t.edge13.rev = F t.edge23.rev)
    (good t.edge12 ∧ good t.edge12.rev ∧ good t.edge13 ∧ good t.edge13.rev ∧
      good t.edge23 ∧ good t.edge23.rev)
  have h4 := CliqueBound.FiniteCoupling.bad_and (good t.edge12)
    (good t.edge12.rev ∧ good t.edge13 ∧ good t.edge13.rev ∧ good t.edge23 ∧ good t.edge23.rev)
  have h5 := CliqueBound.FiniteCoupling.bad_and (good t.edge12.rev)
    (good t.edge13 ∧ good t.edge13.rev ∧ good t.edge23 ∧ good t.edge23.rev)
  have h6 := CliqueBound.FiniteCoupling.bad_and (good t.edge13) (good t.edge13.rev ∧ good t.edge23 ∧ good t.edge23.rev)
  have h7 := CliqueBound.FiniteCoupling.bad_and (good t.edge13.rev) (good t.edge23 ∧ good t.edge23.rev)
  have h8 := CliqueBound.FiniteCoupling.bad_and (good t.edge23) (good t.edge23.rev)
  linarith

private lemma CliqueWeights.Splitting.bad_mass_le {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (F : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) (good : CliqueWeights.EdgeState G → Prop) :
    (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (CliqueWeights.Splitting.Survives F good t)) ≤
      3 * (∑ t, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (F t.edge12 = F t.edge13)) +
      6 * (∑ t, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (good t.edge12)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
    mul_le_mul_of_nonneg_left (CliqueWeights.Splitting.bad_survives F good t)
      (show 0 ≤ CliqueWeights.TriangleState.weight w t from
        mul_nonneg (mul_nonneg (hw t.first) (hw t.second)) (hw t.third))
  simp only [mul_add, Finset.sum_add_distrib] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := CliqueWeights.TriangleState.sum_edge_permutations w (fun e ↦ CliqueBound.FiniteCoupling.bad (good e))
  have hc2 : (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (F t.edge12.rev = F t.edge23)) =
      ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (F t.edge12 = F t.edge13) := by
    have h := CliqueWeights.TriangleState.sum_rotate w (fun t ↦ CliqueBound.FiniteCoupling.bad (F t.edge12 = F t.edge13))
    convert h using 1
    apply Finset.sum_congr rfl
    intro t _
    change _ * CliqueBound.FiniteCoupling.bad (F t.edge12.rev = F t.edge23) = _ * CliqueBound.FiniteCoupling.bad (F t.edge23 = F t.edge12.rev)
    rw [eq_comm (a := F t.edge23)]
  have hc3 : (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (F t.edge13.rev = F t.edge23.rev)) =
      ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (F t.edge12 = F t.edge13) :=
    (CliqueWeights.TriangleState.sum_rotate w (fun t ↦ CliqueBound.FiniteCoupling.bad (F (CliqueWeights.TriangleState.rotate t).edge12 = F (CliqueWeights.TriangleState.rotate t).edge13))).trans
      (CliqueWeights.TriangleState.sum_rotate w (fun t ↦ CliqueBound.FiniteCoupling.bad (F t.edge12 = F t.edge13)))
  rw [h1,h2,h3,h4,h5,hc2,hc3] at h
  linarith

private lemma CliqueWeights.Splitting.surviving_mass_eq {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (F : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) (good : CliqueWeights.EdgeState G → Prop) :
    (∑ t : CliqueWeights.TriangleState G, if CliqueWeights.Splitting.Survives F good t then CliqueWeights.TriangleState.weight w t else 0) =
      6 * CliqueWeights.triangleMass G w - ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (CliqueWeights.Splitting.Survives F good t) := by
  rw [← CliqueWeights.TriangleState.sum_weight, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : CliqueWeights.Splitting.Survives F good t <;> simp [CliqueBound.FiniteCoupling.bad, ht]

private lemma CliqueWeights.Splitting.expected_loss_le {V : Type u} [Fintype V] {G : SimpleGraph V} [Nonempty (CliqueWeights.EdgeState G)] {w : V → ℝ} (hw : ∀ u, 0 < w u)
    (hc : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v)
    (K : CliqueBound.FiniteKernel.Kernel (CliqueWeights.EdgeState G)) {q : (CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) → ℝ}
    (hq : CliqueBound.FiniteCoupling.Law q) (hm : ∀ i y, (∑ F, if F i = y then q F else 0) = K i y)
    (hp : ∀ i j, (∑ F, if F i ≠ F j then q F else 0) ≤ 2 * CliqueBound.FiniteEntropy.tv (K i) (K j))
    (good : (CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) → CliqueWeights.EdgeState G → Prop)
    (b : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G → Prop)
    (hb : ∀ F e, good F e ↔ b e (F e)) :
    (∑ F, q F * ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (CliqueWeights.Splitting.Survives F (good F) t)) ≤
      CliqueWeights.LocalWalk.normalizer G w *
        (6 * (∑ e, CliqueWeights.LocalWalk.law G w e * ∑ z, CliqueWeights.LocalWalk.transition G w e z * CliqueBound.FiniteEntropy.tv (K e) (K z)) +
         6 * (∑ e, CliqueWeights.LocalWalk.law G w e * ∑ y, K e y * CliqueBound.FiniteCoupling.bad (b e y))) := by
  have hcoup (i j : CliqueWeights.EdgeState G) : (∑ F, q F * CliqueBound.FiniteCoupling.bad (F i = F j)) ≤ 2 * CliqueBound.FiniteEntropy.tv (K i) (K j) := by
    convert hp i j using 1
    apply Finset.sum_congr rfl
    intro F _
    by_cases h : F i = F j <;> simp [CliqueBound.FiniteCoupling.bad, h]
  have hadm (e : CliqueWeights.EdgeState G) : (∑ F, q F * CliqueBound.FiniteCoupling.bad (good F e)) = ∑ y, K e y * CliqueBound.FiniteCoupling.bad (b e y) := by
    simp_rw [hb]
    exact CliqueBound.FiniteCoupling.marginal_expectation hm e (fun y ↦ CliqueBound.FiniteCoupling.bad (b e y))
  have hcorner : (∑ F, q F * ∑ t : CliqueWeights.TriangleState G,
      CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (F t.edge12 = F t.edge13)) ≤
      2 * CliqueWeights.LocalWalk.normalizer G w * (∑ e, CliqueWeights.LocalWalk.law G w e * ∑ z, CliqueWeights.LocalWalk.transition G w e z * CliqueBound.FiniteEntropy.tv (K e) (K z)) := by
    calc
      _ = ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * ∑ F, q F * CliqueBound.FiniteCoupling.bad (F t.edge12 = F t.edge13) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        ext t
        apply Finset.sum_congr rfl
        intro F _
        ring
      _ ≤ ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * (2 * CliqueBound.FiniteEntropy.tv (K t.edge12) (K t.edge13)) :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hcoup _ _) (CliqueWeights.TriangleState.weight_pos hw t).le
      _ = 2 * ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteEntropy.tv (K t.edge12) (K t.edge13) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by
        rw [CliqueWeights.LocalWalk.triangle_pair_sum hw hc (fun e z ↦ CliqueBound.FiniteEntropy.tv (K e) (K z))]
        ring
  have hincidence : (∑ F, q F * ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (good F t.edge12)) =
      CliqueWeights.LocalWalk.normalizer G w * ∑ e, CliqueWeights.LocalWalk.law G w e * ∑ y, K e y * CliqueBound.FiniteCoupling.bad (b e y) := by
    calc
      _ = ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * ∑ F, q F * CliqueBound.FiniteCoupling.bad (good F t.edge12) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        ext t
        apply Finset.sum_congr rfl
        intro F _
        ring
      _ = _ := by simp_rw [hadm]; exact CliqueWeights.LocalWalk.triangle_edge_sum hw hc (fun e ↦ ∑ y, K e y * CliqueBound.FiniteCoupling.bad (b e y))
  have h := Finset.sum_le_sum (s := Finset.univ) fun F _ ↦
    mul_le_mul_of_nonneg_left (CliqueWeights.Splitting.bad_mass_le (fun u ↦ (hw u).le) F (good F)) (hq.1 F)
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc] at h
  have hid (a : ℝ) (f : (CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) → ℝ) :
      (∑ F, q F * a * f F) = a * ∑ F, q F * f F := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F _
    ring
  rw [hid, hid, hincidence] at h
  nlinarith

private lemma CliqueWeights.Splitting.exists_graph {V : Type u} [Fintype V] {G : SimpleGraph V} [Nonempty (CliqueWeights.EdgeState G)] {w : V → ℝ} (hw : ∀ u, 0 < w u)
    (hc : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v)
    (K : CliqueBound.FiniteKernel.Kernel (CliqueWeights.EdgeState G)) (hK : CliqueBound.FiniteKernel.Stochastic K)
    (hblock : ∀ e z, e.src ≠ z.src → K e z = 0)
    {a D δ : ℝ}
    (hD : (∑ e, CliqueWeights.LocalWalk.law G w e * ∑ z, CliqueWeights.LocalWalk.transition G w e z * CliqueBound.FiniteEntropy.tv (K e) (K z)) ≤ D)
    (hδ : (∑ e, CliqueWeights.LocalWalk.law G w e * ∑ y,
      if K y e < w e.dst * Real.exp (-a) then K e y else 0) ≤ δ) :
    ∃ H : SimpleGraph (CliqueWeights.EdgeState G), CliqueWeights.EdgeProjection H G CliqueWeights.EdgeState.src ∧
      (∀ z, CliqueWeights.neighborMass H (w ∘ CliqueWeights.EdgeState.src) z ≤ Real.exp a) ∧
      (1 - 6 * D - 6 * δ) * CliqueWeights.triangleMass G w ≤ CliqueWeights.triangleMass H (w ∘ CliqueWeights.EdgeState.src) := by
  obtain ⟨q,hq,hm,hp⟩ := CliqueBound.FiniteCoupling.shared_rejection K hK
  have hp' (i j : CliqueWeights.EdgeState G) : (∑ F, if F i ≠ F j then q F else 0) ≤ 2 * CliqueBound.FiniteEntropy.tv (K i) (K j) :=
    (hp i j).trans (CliqueBound.FiniteCoupling.sharp_bound_le (K i) (K j))
  let b : CliqueWeights.EdgeState G → CliqueWeights.EdgeState G → Prop := fun e y ↦ w e.dst * Real.exp (-a) ≤ K y e
  let good : (CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) → CliqueWeights.EdgeState G → Prop := fun F e ↦ b e (F e)
  have hb (e y : CliqueWeights.EdgeState G) : K e y * CliqueBound.FiniteCoupling.bad (b e y) =
      if K y e < w e.dst * Real.exp (-a) then K e y else 0 := by
    by_cases h : K y e < w e.dst * Real.exp (-a)
    · simp [b,CliqueBound.FiniteCoupling.bad,h,not_le.2 h]
    · simp [b,CliqueBound.FiniteCoupling.bad,h,le_of_not_gt h]
  have hloss := CliqueWeights.Splitting.expected_loss_le hw hc K hq hm hp' good b (fun _ _ ↦ Iff.rfl)
  simp_rw [hb] at hloss
  have hZ := (CliqueWeights.LocalWalk.normalizer_pos hw hc).le
  have hZeq := CliqueWeights.LocalWalk.normalizer_eq G w
  have hbound : (∑ F, q F * ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (CliqueWeights.Splitting.Survives F (good F) t)) ≤
      CliqueWeights.LocalWalk.normalizer G w * (6 * D + 6 * δ) :=
    hloss.trans (mul_le_mul_of_nonneg_left (by linarith [hD,hδ]) hZ)
  let S : (CliqueWeights.EdgeState G → CliqueWeights.EdgeState G) → ℝ := fun F ↦
    ∑ t : CliqueWeights.TriangleState G, if CliqueWeights.Splitting.Survives F (good F) t then CliqueWeights.TriangleState.weight w t else 0
  have havg : CliqueWeights.LocalWalk.normalizer G w * (1 - 6 * D - 6 * δ) ≤ ∑ F, q F * S F := by
    dsimp [S]
    simp_rw [CliqueWeights.Splitting.surviving_mass_eq]
    rw [show (∑ F, q F * (6 * CliqueWeights.triangleMass G w -
        ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (CliqueWeights.Splitting.Survives F (good F) t))) =
        6 * CliqueWeights.triangleMass G w - ∑ F, q F * ∑ t : CliqueWeights.TriangleState G,
          CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (CliqueWeights.Splitting.Survives F (good F) t) by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]]
    nlinarith
  obtain ⟨F,hFq,hFS⟩ := CliqueBound.FiniteCoupling.exists_positive_ge hq S havg
  have hF (e : CliqueWeights.EdgeState G) : (F e).src = e.src := by
    have hpos := CliqueBound.FiniteCoupling.positive_output hq hm hFq e
    by_contra hn
    have hzero := hblock e (F e) (Ne.symm hn)
    linarith
  let H := CliqueWeights.Splitting.graph F hF (good F)
  refine ⟨H,CliqueWeights.Splitting.projection F hF (good F),?_,?_⟩
  · intro z
    apply CliqueWeights.Splitting.neighborMass_le w F hF (good F) K (fun a e ↦ (hK a).1 e)
      (fun a ↦ (hK a).2) (Real.exp_pos a).le ?_ z
    intro e he
    have hh : w e.dst * Real.exp (-a) ≤ K (F e) e := he
    have ht := mul_le_mul_of_nonneg_left hh (Real.exp_pos a).le
    have hid : Real.exp a * (w e.dst * Real.exp (-a)) = w e.dst := by
      calc
        _ = w e.dst * (Real.exp a * Real.exp (-a)) := by ring
        _ = _ := by rw [← Real.exp_add]; simp
    rwa [hid] at ht
  · have ht := CliqueWeights.Splitting.triangleMass_surviving_le (fun v ↦ (hw v).le) F hF (good F)
    change S F ≤ 6 * CliqueWeights.triangleMass H (w ∘ CliqueWeights.EdgeState.src) at ht
    rw [hZeq] at hFS
    nlinarith only [ht, hFS]

private noncomputable def CliqueWeights.edgeStateDecEqHere9 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private noncomputable def CliqueWeights.splittingConstant (C : ℝ) : ℝ :=
  6 * (CliqueWeights.smoothingConstant C + CliqueWeights.entropyConstant C + 1)

private lemma CliqueWeights.splitting_error_le {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x) :
    6 * (CliqueWeights.smoothingConstant C * Real.sqrt (Real.log x / x)) +
    6 * ((CliqueWeights.entropyConstant C + 1) * Real.log x / (Real.sqrt x + Real.log x)) ≤
    CliqueWeights.splittingConstant C * (Real.log x / Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hl := (CliqueBound.Numerical.log_bounds hx).1
  have hl0 : 0 ≤ Real.log x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hA : 0 ≤ CliqueWeights.entropyConstant C + 1 := by
    unfold CliqueWeights.entropyConstant CliqueWeights.exceptionalConstant
    positivity
  have hB : 0 ≤ CliqueWeights.smoothingConstant C := by unfold CliqueWeights.smoothingConstant; positivity
  have hslog : Real.sqrt (Real.log x) ≤ Real.log x := by
    have hh := Real.sq_sqrt hl0
    have hn := Real.sqrt_nonneg (Real.log x)
    nlinarith
  have h1 : Real.sqrt (Real.log x / x) ≤ Real.log x / Real.sqrt x := by
    rw [Real.sqrt_div hl0]
    exact div_le_div_of_nonneg_right hslog hs.le
  have h2 : (CliqueWeights.entropyConstant C + 1) * Real.log x / (Real.sqrt x + Real.log x) ≤
      (CliqueWeights.entropyConstant C + 1) * (Real.log x / Real.sqrt x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg hA hl0) hs (by linarith)
  unfold CliqueWeights.splittingConstant
  nlinarith [mul_le_mul_of_nonneg_left h1 hB]

private lemma CliqueWeights.weighted_splitting {V : Type u} [Fintype V] {G : SimpleGraph V} [Nonempty (CliqueWeights.EdgeState G)] {w : V → ℝ}
    (hw : ∀ u, 0 < w u) {C x : ℝ} (hC : 1 ≤ C) (hCross : CliqueWeights.CrossBound G w C)
    (hx : 32 ≤ x) (hc : ∀ u v, G.Adj u v → 1 / x ≤ CliqueWeights.commonMass G w u v)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x) :
    ∃ H : SimpleGraph (CliqueWeights.EdgeState G), CliqueWeights.EdgeProjection H G CliqueWeights.EdgeState.src ∧
      (∀ z, CliqueWeights.neighborMass H (w ∘ CliqueWeights.EdgeState.src) z ≤ Real.exp (Real.sqrt x)) ∧
      (1 - CliqueWeights.splittingConstant C * (Real.log x / Real.sqrt x)) * CliqueWeights.triangleMass G w ≤
        CliqueWeights.triangleMass H (w ∘ CliqueWeights.EdgeState.src) := by
  have hx0 : 0 < x := by linarith
  have hc0 : ∀ u v, G.Adj u v → 0 < CliqueWeights.commonMass G w u v :=
    fun u v huv ↦ (one_div_pos.2 hx0).trans_le (hc u v huv)
  obtain ⟨j,_,hH,hD⟩ := CliqueWeights.LocalWalk.exists_smooth_index hw hC hCross hx hc hL
  let K := CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) j
  have hP := CliqueWeights.LocalWalk.transition_stochastic hw hc0
  have hK := CliqueBound.FiniteKernel.stochastic_smoothed hP j
  have hrev := CliqueBound.FiniteKernel.reversible_smoothed (CliqueWeights.LocalWalk.transition_reversible hw hc0) j
  have htail := CliqueBound.FiniteKernel.reversed_entropy_tail (CliqueWeights.LocalWalk.law_isProb hw hc0)
    (fun e : CliqueWeights.EdgeState G ↦ hw e.dst) hK hrev hx0 (CliqueWeights.LocalWalk.smoothed_density hw hx0 hc j)
    (a := Real.sqrt x)
  have hden : 0 < Real.sqrt x + Real.log x := by
    have hs := Real.sqrt_pos.2 hx0
    linarith [(CliqueBound.Numerical.log_bounds hx).1]
  have hδ : (∑ e, CliqueWeights.LocalWalk.law G w e * ∑ y,
      if K y e < w e.dst * Real.exp (-Real.sqrt x) then K e y else 0) ≤
        (CliqueWeights.entropyConstant C + 1) * Real.log x / (Real.sqrt x + Real.log x) := by
    apply (le_div_iff₀ hden).2
    dsimp [K]
    change CliqueBound.FiniteKernel.avgEntropy (CliqueWeights.LocalWalk.law G w) (fun e ↦ w e.dst)
      (CliqueBound.FiniteKernel.smoothed (CliqueWeights.LocalWalk.transition G w) j) ≤ CliqueWeights.entropyConstant C * Real.log x at hH
    nlinarith only [htail,hH]
  obtain ⟨H,hproj,hneigh,htri⟩ := CliqueWeights.Splitting.exists_graph hw hc0 K hK
    (CliqueWeights.LocalWalk.smoothed_fixed_src j) hD hδ
  refine ⟨H,hproj,hneigh,?_⟩
  have hn := CliqueWeights.triangleMass_nonneg G (fun u ↦ (hw u).le)
  have he := CliqueWeights.splitting_error_le hC hx
  nlinarith [mul_le_mul_of_nonneg_right he hn]

private noncomputable def CliqueWeights.edgeStateDecEqHere10 {V : Type u} (G : SimpleGraph V) : DecidableEq (CliqueWeights.EdgeState G) := CliqueWeights.edgeStateDecEq G

private lemma CliqueWeights.triangle_subgraph_surviving_le {V : Type u} [Fintype V] {G H : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    (∑ t : CliqueWeights.TriangleState G, if H.Adj t.first t.second ∧ H.Adj t.first t.third ∧ H.Adj t.second t.third
      then CliqueWeights.TriangleState.weight w t else 0) ≤ 6 * CliqueWeights.triangleMass H w := by
  classical
  let S := {t : CliqueWeights.TriangleState G // H.Adj t.first t.second ∧ H.Adj t.first t.third ∧ H.Adj t.second t.third}
  let f : S → CliqueWeights.TriangleState H := fun t ↦ ⟨t.val.val, t.property⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : CliqueWeights.TriangleState H ↦ t.val) hab
  calc
    _ = ∑ t : S, CliqueWeights.TriangleState.weight w t.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = ∑ t : S, CliqueWeights.TriangleState.weight w (f t) := rfl
    _ ≤ ∑ t : CliqueWeights.TriangleState H, CliqueWeights.TriangleState.weight w t :=
      CliqueWeights.sum_injective_le f hf _ (fun t ↦ mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _))
    _ = _ := CliqueWeights.TriangleState.sum_weight _

private lemma CliqueWeights.triangle_deletion_bound {V : Type u} [Fintype V] {G H : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    6 * CliqueWeights.triangleMass G w ≤ 6 * CliqueWeights.triangleMass H w +
      3 * ∑ e : CliqueWeights.EdgeState G, w e.src * w e.dst * CliqueWeights.commonMass G w e.src e.dst * CliqueBound.FiniteCoupling.bad (H.Adj e.src e.dst) := by
  have ht (t : CliqueWeights.TriangleState G) : CliqueWeights.TriangleState.weight w t ≤
      (if H.Adj t.first t.second ∧ H.Adj t.first t.third ∧ H.Adj t.second t.third
        then CliqueWeights.TriangleState.weight w t else 0) +
      CliqueWeights.TriangleState.weight w t * (CliqueBound.FiniteCoupling.bad (H.Adj t.first t.second) +
        CliqueBound.FiniteCoupling.bad (H.Adj t.first t.third) + CliqueBound.FiniteCoupling.bad (H.Adj t.second t.third)) := by
    have hn : 0 ≤ CliqueWeights.TriangleState.weight w t := mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)
    by_cases h1 : H.Adj t.first t.second <;> by_cases h2 : H.Adj t.first t.third <;>
      by_cases h3 : H.Adj t.second t.third <;> simp [CliqueBound.FiniteCoupling.bad,h1,h2,h3] <;> linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ ht t)
  simp only [Finset.sum_add_distrib, mul_add] at hs
  rw [CliqueWeights.TriangleState.sum_weight] at hs
  have h13 : (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (H.Adj t.first t.third)) =
      ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (H.Adj t.first t.second) :=
    CliqueWeights.TriangleState.sum_flip w (fun t ↦ CliqueBound.FiniteCoupling.bad (H.Adj t.first t.second))
  have h23 : (∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (H.Adj t.second t.third)) =
      ∑ t : CliqueWeights.TriangleState G, CliqueWeights.TriangleState.weight w t * CliqueBound.FiniteCoupling.bad (H.Adj t.first t.second) :=
    CliqueWeights.TriangleState.sum_rotate w (fun t ↦ CliqueBound.FiniteCoupling.bad (H.Adj t.first t.second))
  rw [h13,h23,CliqueWeights.TriangleState.marginal w (fun u v ↦ CliqueBound.FiniteCoupling.bad (H.Adj u v))] at hs
  have hsurv := CliqueWeights.triangle_subgraph_surviving_le (G := G) (H := H) hw
  linarith

private noncomputable def CliqueWeights.eraseEdge {V : Type u} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ (a = u ∧ b = v ∨ a = v ∧ b = u)
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm,?_⟩
    intro hab
    apply h.2
    rcases hab with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inr ⟨h2,h1⟩
    · exact Or.inl ⟨h2,h1⟩⟩
  loopless := ⟨fun a h ↦ G.irrefl h.1⟩

private lemma CliqueWeights.eraseEdge_le {V : Type u} (G : SimpleGraph V) (u v : V) : CliqueWeights.eraseEdge G u v ≤ G := fun _ _ h ↦ h.1

private lemma CliqueWeights.edgeMass_eraseEdge {V : Type u} [Fintype V] {G : SimpleGraph V} (w : V → ℝ) {u v : V} (huv : G.Adj u v) :
    CliqueWeights.edgeMass (CliqueWeights.eraseEdge G u v) w = CliqueWeights.edgeMass G w - w u * w v := by
  classical
  have hn : u ≠ v := huv.ne
  have heq (a b : V) : (if G.Adj a b then w a * w b else 0) =
      (if (CliqueWeights.eraseEdge G u v).Adj a b then w a * w b else 0) +
      (if a = u ∧ b = v then w u * w v else 0) +
      (if a = v ∧ b = u then w v * w u else 0) := by
    by_cases h1 : a = u ∧ b = v
    · obtain ⟨rfl,rfl⟩ := h1
      simp [CliqueWeights.eraseEdge,huv,hn,Ne.symm hn]
    by_cases h2 : a = v ∧ b = u
    · obtain ⟨rfl,rfl⟩ := h2
      simp [CliqueWeights.eraseEdge,huv.symm,hn,Ne.symm hn]
    simp only [CliqueWeights.eraseEdge, h1, h2, or_self, not_false_eq_true, and_true, ite_false, add_zero]
  have he : CliqueWeights.crossMass G w Finset.univ Finset.univ = CliqueWeights.crossMass (CliqueWeights.eraseEdge G u v) w Finset.univ Finset.univ + 2 * w u * w v := by
    unfold CliqueWeights.crossMass
    simp_rw [heq,Finset.sum_add_distrib]
    simp [ite_and]

    ring
  unfold CliqueWeights.edgeMass
  linarith

private lemma CliqueWeights.sum_removed_directed {V : Type u} [Fintype V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (f : V → V → ℝ) :
    (∑ e : CliqueWeights.EdgeState G, f e.src e.dst * CliqueBound.FiniteCoupling.bad ((CliqueWeights.eraseEdge G u v).Adj e.src e.dst)) =
      f u v + f v u := by
  classical
  have hn : u ≠ v := huv.ne
  have heq (a b : V) : (if G.Adj a b then f a b * CliqueBound.FiniteCoupling.bad ((CliqueWeights.eraseEdge G u v).Adj a b) else 0) =
      (if a = u ∧ b = v then f u v else 0) + (if a = v ∧ b = u then f v u else 0) := by
    by_cases h1 : a = u ∧ b = v
    · obtain ⟨rfl,rfl⟩ := h1
      simp [CliqueWeights.mem_neighbors, CliqueWeights.eraseEdge,huv,hn,Ne.symm hn,CliqueBound.FiniteCoupling.bad]
    by_cases h2 : a = v ∧ b = u
    · obtain ⟨rfl,rfl⟩ := h2
      simp [CliqueWeights.mem_neighbors, CliqueWeights.eraseEdge,huv.symm,hn,Ne.symm hn,CliqueBound.FiniteCoupling.bad]
    by_cases ha : G.Adj a b <;> simp [CliqueWeights.mem_neighbors, CliqueWeights.eraseEdge,h1,h2,CliqueBound.FiniteCoupling.bad,ha]
  rw [CliqueWeights.EdgeState.sum_eq (fun a b ↦ f a b * CliqueBound.FiniteCoupling.bad ((CliqueWeights.eraseEdge G u v).Adj a b))]
  simp only [CliqueWeights.neighbors,Finset.sum_filter]
  simp_rw [heq,Finset.sum_add_distrib,ite_and]
  simp [CliqueWeights.mem_neighbors]

private lemma CliqueWeights.triangleMass_eraseEdge {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {u v : V} (huv : G.Adj u v) :
    CliqueWeights.triangleMass G w - w u * w v * CliqueWeights.commonMass G w u v ≤ CliqueWeights.triangleMass (CliqueWeights.eraseEdge G u v) w := by
  have h := CliqueWeights.triangle_deletion_bound (G := G) (H := CliqueWeights.eraseEdge G u v) hw
  rw [CliqueWeights.sum_removed_directed huv (fun a b ↦ w a * w b * CliqueWeights.commonMass G w a b), CliqueWeights.commonMass_comm G w v u] at h
  nlinarith only [h]

private lemma CliqueWeights.peeling {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ u v, H.Adj u v → τ ≤ CliqueWeights.commonMass H w u v) ∧
      CliqueWeights.triangleMass G w - τ * CliqueWeights.edgeMass G w ≤ CliqueWeights.triangleMass H w := by
  classical
  let S : Finset (SimpleGraph V) := Finset.univ.filter (fun H ↦ H ≤ G)
  obtain ⟨H,hHS,hmax⟩ := S.exists_max_image (fun H ↦ CliqueWeights.triangleMass H w - τ * CliqueWeights.edgeMass H w)
    ⟨G,by simp [S]⟩
  have hHG : H ≤ G := (Finset.mem_filter.1 hHS).2
  have hw0 := fun v ↦ (hw v).le
  refine ⟨H,hHG,?_,?_⟩
  · intro u v huv
    by_contra hn
    have hc : CliqueWeights.commonMass H w u v < τ := lt_of_not_ge hn
    have hle := hmax (CliqueWeights.eraseEdge H u v) (by simp [S]; exact (CliqueWeights.eraseEdge_le H u v).trans hHG)
    rw [CliqueWeights.edgeMass_eraseEdge w huv] at hle
    have ht := CliqueWeights.triangleMass_eraseEdge hw0 huv
    have hprod : 0 < w u * w v := mul_pos (hw u) (hw v)
    nlinarith [mul_lt_mul_of_pos_left hc hprod]
  · have hle := hmax G (by simp [S])
    have he := CliqueWeights.edgeMass_nonneg H hw0
    nlinarith

private lemma CliqueWeights.EdgeProjection.of_le {V : Type u} {G H : SimpleGraph V} (hHG : H ≤ G) : CliqueWeights.EdgeProjection H G id :=
  ⟨fun _ _ h => hHG h, fun _ _ _ _ _ _ h1 h2 => ⟨h1, h2⟩⟩

private lemma CliqueWeights.neighborMass_bot {V : Type u} [Fintype V] (w : V → ℝ) (u : V) : CliqueWeights.neighborMass (⊥ : SimpleGraph V) w u = 0 := by
  simp [CliqueWeights.mem_neighbors, CliqueWeights.neighborMass, CliqueWeights.neighbors, CliqueWeights.mass]

private lemma CliqueWeights.triangleMass_bot {V : Type u} [Fintype V] (w : V → ℝ) : CliqueWeights.triangleMass (⊥ : SimpleGraph V) w = 0 := by
  simp [CliqueWeights.mem_neighbors, CliqueWeights.triangleMass,CliqueWeights.triangleAt,CliqueWeights.neighbors]

private lemma CliqueWeights.splittingConstant_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ CliqueWeights.splittingConstant C := by
  unfold CliqueWeights.splittingConstant CliqueWeights.smoothingConstant CliqueWeights.entropyConstant CliqueWeights.exceptionalConstant
  positivity

private lemma CliqueWeights.neighborhood_reduction {V : Type u} [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ u, 0 < w u)
    {C x : ℝ} (hC : 1 ≤ C) (hCross : CliqueWeights.CrossBound G w C) (hx : 32 ≤ x)
    (hε : CliqueWeights.splittingConstant C * CliqueBound.Numerical.lossRatio x ≤ 1)
    (hL : ∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp x) :
    ∃ (U : Type u) (_ : Fintype U) (J : SimpleGraph U) («π» : U → V),
      CliqueWeights.EdgeProjection J G «π» ∧ (∀ a, CliqueWeights.neighborMass J (w ∘ «π») a ≤ Real.exp (Real.sqrt x)) ∧
      (1-CliqueWeights.splittingConstant C * CliqueBound.Numerical.lossRatio x) * CliqueWeights.triangleMass G w - CliqueWeights.edgeMass G w / x ≤
        CliqueWeights.triangleMass J (w ∘ «π») := by
  have hx0 : 0 < x := by linarith
  have hw0 := fun v ↦ (hw v).le
  have hε0 : 0 ≤ CliqueWeights.splittingConstant C * CliqueBound.Numerical.lossRatio x :=
    mul_nonneg (CliqueWeights.splittingConstant_nonneg hC) (CliqueBound.Numerical.lossRatio_nonneg (by linarith))
  obtain ⟨H,hHG,hc,hpeel⟩ := CliqueWeights.peeling G hw (one_div_pos.2 hx0)
  have hprojH := CliqueWeights.EdgeProjection.of_le hHG
  have hcH : CliqueWeights.CrossBound H w C := by
    simpa only [Function.comp_id] using hprojH.crossBound hw0 (by linarith) hCross
  have hLH : ∀ u, CliqueWeights.neighborMass H w u ≤ Real.exp x := by
    intro u
    exact (hprojH.neighborMass_le hw0 u).trans (hL u)
  by_cases hne : Nonempty (CliqueWeights.EdgeState H)
  · let := hne
    obtain ⟨J,hproj,hJ,hT⟩ := CliqueWeights.weighted_splitting hw hC hcH hx hc hLH
    refine ⟨CliqueWeights.EdgeState H,inferInstance,J,CliqueWeights.EdgeState.src,?_,hJ,?_⟩
    · exact ⟨fun a b h ↦ hHG (hproj.map_adj a b h),hproj.inj⟩
    · change (1-CliqueWeights.splittingConstant C * CliqueBound.Numerical.lossRatio x) * CliqueWeights.triangleMass H w ≤
        CliqueWeights.triangleMass J (w ∘ CliqueWeights.EdgeState.src) at hT
      have hh := mul_le_mul_of_nonneg_left hpeel (sub_nonneg.2 hε)
      have hm := div_nonneg (CliqueWeights.edgeMass_nonneg G hw0) hx0.le
      rw [one_div_mul_eq_div] at hh
      nlinarith only [hT, hh, mul_nonneg hε0 hm]
  · have hbot : H = ⊥ := by
      apply SimpleGraph.ext
      funext a b
      apply propext
      simpa only [SimpleGraph.bot_adj, iff_false] using
        (fun hab : H.Adj a b ↦ hne ⟨⟨(a,b),hab⟩⟩)
    rw [hbot,CliqueWeights.triangleMass_bot] at hpeel
    refine ⟨V,inferInstance,⊥,id,CliqueWeights.EdgeProjection.of_le bot_le,?_,?_⟩
    · intro a
      simp only [Function.comp_id,CliqueWeights.neighborMass_bot]
      exact (Real.exp_pos _).le
    · simp only [Function.comp_id,CliqueWeights.triangleMass_bot]
      rw [one_div_mul_eq_div] at hpeel
      nlinarith [mul_nonneg hε0 (CliqueWeights.triangleMass_nonneg G hw0)]

private lemma CliqueWeights.triangle_bound_scale {C X : ℝ} (hC : 1 ≤ C) (hX : 32 ≤ X)
    (hsmall : CliqueWeights.splittingConstant C * CliqueBound.Numerical.lossRatio X ≤ 1/4) (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ),
      (∀ u, 0 < w u) → CliqueWeights.CrossBound G w C →
      (∀ u, CliqueWeights.neighborMass G w u ≤ Real.exp (CliqueBound.Numerical.scale X n)) →
      CliqueWeights.triangleMass G w ≤ (1+Real.exp X/3) * (2-(1/2:ℝ)^n) * CliqueWeights.edgeMass G w := by
  induction n with
  | zero =>
    intro V _ G w hw hCross hL
    have ht := CliqueWeights.triangleMass_le_of_neighborMass G (fun v ↦ (hw v).le) hL
    simp only [CliqueBound.Numerical.scale, pow_zero] at ht ⊢
    have he := CliqueWeights.edgeMass_nonneg G (fun v ↦ (hw v).le)
    nlinarith
  | succ n ih =>
    intro V _ G w hw hCross hL
    let x := CliqueBound.Numerical.scale X (n+1)
    let q : ℝ := (1/2:ℝ)^(n+1)
    let ε := CliqueWeights.splittingConstant C * CliqueBound.Numerical.lossRatio x
    have hx : 32 ≤ x := hX.trans (CliqueBound.Numerical.scale_ge (by linarith) _)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hε0 : 0 ≤ ε := mul_nonneg (CliqueWeights.splittingConstant_nonneg hC)
      (CliqueBound.Numerical.lossRatio_nonneg (by linarith))
    have hε : ε ≤ q/4 := by
      have hh := mul_le_mul_of_nonneg_left (CliqueBound.Numerical.lossRatio_scale (by linarith : 16 ≤ X) (n+1))
        (CliqueWeights.splittingConstant_nonneg hC)
      have hh2 := mul_le_mul_of_nonneg_left hsmall hq0
      dsimp [ε,x,q]
      nlinarith only [hh,hh2]
    obtain ⟨U,inst,J,«π»,hproj,hJ,hstep⟩ := CliqueWeights.neighborhood_reduction G hw hC hCross hx
      (by linarith : ε ≤ 1) hL
    let := inst
    have hsqrt : Real.sqrt x = CliqueBound.Numerical.scale X n := by
      dsimp [x,CliqueBound.Numerical.scale]
      exact Real.sqrt_sq (by linarith [CliqueBound.Numerical.scale_ge (by linarith : 1 ≤ X) n])
    rw [hsqrt] at hJ
    have hJcross := hproj.crossBound (fun v ↦ (hw v).le) (by linarith) hCross
    have hupper := ih J (w ∘ «π») (fun a ↦ hw («π» a)) hJcross hJ
    have hmass := hproj.edgeMass_le (fun v ↦ (hw v).le)
    have hcoeff : 0 ≤ (1+Real.exp X/3)*(2-(1/2:ℝ)^n) := by
      apply mul_nonneg (by positivity)
      have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hupperG := hupper.trans (mul_le_mul_of_nonneg_left hmass hcoeff)
    have hqeq : (1/2:ℝ)^n = 2*q := by dsimp [q]; rw [pow_succ]; ring
    rw [hqeq] at hupperG
    have hinv : 1/x ≤ q/2 := by
      have hi := CliqueBound.Numerical.inv_scale (by linarith : 2 ≤ X) (n+1)
      have hXi : 1/X ≤ 1/2 := (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have hi2 := mul_le_mul_of_nonneg_left hXi hq0
      dsimp [x,q] at *
      linarith
    apply CliqueBound.Numerical.recurrence_bound (by linarith [Real.exp_pos X] : 1 ≤ 1+Real.exp X/3)
      hq0 hq1 hε0 hε (CliqueWeights.triangleMass_nonneg G (fun v ↦ (hw v).le))
      (CliqueWeights.edgeMass_nonneg G (fun v ↦ (hw v).le)) hinv
    calc
      (1-ε)*CliqueWeights.triangleMass G w - (1/x)*CliqueWeights.edgeMass G w =
          (1-ε)*CliqueWeights.triangleMass G w - CliqueWeights.edgeMass G w/x := by ring
      _ ≤ CliqueWeights.triangleMass J (w ∘ «π») := hstep
      _ ≤ _ := hupperG

private theorem CliqueWeights.weighted_triangles {C : ℝ} (hC : 1 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ),
      (∀ v, 0 < w v) → CliqueWeights.CrossBound G w C → CliqueWeights.triangleMass G w ≤ B * CliqueWeights.edgeMass G w := by
  obtain ⟨X,hX,hsmall⟩ := CliqueBound.Numerical.exists_iteration_threshold (CliqueWeights.splittingConstant C)
  refine ⟨2*(1+Real.exp X/3),by positivity,?_⟩
  intro V _ G w hw hCross
  obtain ⟨n,hn⟩ := exists_nat_ge (CliqueWeights.mass w (Finset.univ : Finset V))
  have hL : ∀ v, CliqueWeights.neighborMass G w v ≤ Real.exp (CliqueBound.Numerical.scale X n) := by
    intro v
    calc
      _ ≤ CliqueWeights.mass w Finset.univ := CliqueWeights.mass_mono (fun v ↦ (hw v).le) (Finset.subset_univ _)
      _ ≤ n := hn
      _ ≤ CliqueBound.Numerical.scale X n := by
        have hh := CliqueBound.Numerical.scale_ge_add (by linarith : 2 ≤ X) n
        linarith
      _ ≤ Real.exp (CliqueBound.Numerical.scale X n) := by linarith [Real.add_one_le_exp (CliqueBound.Numerical.scale X n)]
  have ht := CliqueWeights.triangle_bound_scale hC hX hsmall n G w hw hCross hL
  have he := CliqueWeights.edgeMass_nonneg G (fun v ↦ (hw v).le)
  have hB : 0 ≤ 1+Real.exp X/3 := by positivity
  have hq : 0 ≤ (1/2:ℝ)^n := by positivity
  nlinarith [mul_nonneg hB hq, mul_nonneg (mul_nonneg hB hq) he]

private lemma CliqueWeights.exists_optimizer_triangle_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ),
      CliqueWeights.IsOptimizer G w → G.CliqueFree (k+2) → CliqueWeights.triangleMass G w ≤ B * CliqueWeights.edgeMass G w := by
  have hC : 1 ≤ 16*((k : ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨B,hB,hbound⟩ := CliqueWeights.weighted_triangles.{u} hC
  exact ⟨B,hB,fun G w hw hf ↦ hbound G w (fun v ↦ (CliqueWeights.optimizer_stationary hw v).1)
    (CliqueWeights.optimizer_cross_bound k G hw hf)⟩

private lemma CliqueWeights.exists_cheap_vertex {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (hw : CliqueWeights.IsOptimizer G w)
    [Nonempty V] {Δ B : ℝ} (hΔ : 3 ≤ Δ) (hB : 0 ≤ B)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (htri : CliqueWeights.triangleMass G w ≤ B * CliqueWeights.edgeMass G w) :
    ∃ v, CliqueWeights.mass w (CliqueWeights.closedNeighbors G v) + CliqueWeights.edgeMass G (CliqueWeights.restrict (CliqueWeights.closedNeighbors G v) w) ≤
      (3+3*B/2) * Real.log Δ := by
  have hwpos (v : V) : 0 < w v := (CliqueWeights.optimizer_stationary hw v).1
  have hp (v : V) :
      w v * (CliqueWeights.mass w (CliqueWeights.closedNeighbors G v) + CliqueWeights.edgeMass G (CliqueWeights.restrict (CliqueWeights.closedNeighbors G v) w)) ≤
      w v + 2 * (w v * CliqueWeights.neighborMass G w v) + w v * CliqueWeights.triangleAt G w v / 2 := by
    rw [CliqueWeights.mass_closedNeighbors,CliqueWeights.edgeMass_closedNeighbors]
    have hv := (CliqueWeights.optimizer_stationary hw v).2.2
    have hN := CliqueWeights.neighborMass_nonneg G hw.1 v
    have hsq : w v * w v ≤ w v := by nlinarith [hw.1 v]
    have hmul := mul_le_mul_of_nonneg_right hsq hN
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hp v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  have he := CliqueWeights.edgeForm_self G w
  rw [CliqueWeights.edgeForm_neighbor] at he
  have ht : (∑ v, w v * CliqueWeights.triangleAt G w v) / 2 = 3*CliqueWeights.triangleMass G w := by
    unfold CliqueWeights.triangleMass
    ring
  rw [he,ht] at hsum
  have hedge := CliqueWeights.optimizer_edge_bound hw hΔ hdeg
  have hlog : 1 ≤ Real.log Δ := le_of_lt <| (Real.lt_log_iff_exp_lt (by linarith)).2
    (Real.exp_one_lt_three.trans_le hΔ)
  have hW : 0 ≤ ∑ v, w v := Finset.sum_nonneg (fun v _ ↦ hw.1 v)
  have htot : (∑ v, w v * (CliqueWeights.mass w (CliqueWeights.closedNeighbors G v) +
      CliqueWeights.edgeMass G (CliqueWeights.restrict (CliqueWeights.closedNeighbors G v) w))) ≤
        ((3+3*B/2)*Real.log Δ) * (∑ v, w v) := by
    have h1 := mul_le_mul_of_nonneg_right hlog hW
    have h2 := mul_le_mul_of_nonneg_left hedge (show 0 ≤ 2+3*B/2 by positivity)
    nlinarith
  by_contra h
  push Not at h
  have hlt (v : V) := mul_lt_mul_of_pos_left (h v) (hwpos v)
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun v _ ↦ (hlt v).le)
    ⟨Classical.arbitrary V, Finset.mem_univ _, hlt _⟩
  rw [← Finset.sum_mul] at hh
  linarith

private lemma CliqueWeights.degree_induce_le {V : Type u} [Fintype V] (G : SimpleGraph V) (A : Finset V) (v : (A : Set V)) :
    (G.induce (A : Set V)).degree v ≤ G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective
    (fun u : (G.induce (A : Set V)).neighborSet v ↦
      (⟨u.val.val, u.property⟩ : G.neighborSet v))
    (fun u z h ↦ by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : G.neighborSet v ↦ (x : V)) h)

private lemma CliqueWeights.indepSet_image_induce {V : Type u} (G : SimpleGraph V) (A : Finset V) (I : Finset (A : Set V))
    (hI : (G.induce (A : Set V)).IsIndepSet (I : Set (A : Set V))) :
    G.IsIndepSet (I.map ⟨Subtype.val, Subtype.val_injective⟩ : Set V) := by
  classical
  intro a ha b hb hab
  obtain ⟨a',ha',rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨b',hb',rfl⟩ := Finset.mem_map.1 hb
  exact hI ha' hb' (fun h ↦ hab (congrArg Subtype.val h))

private lemma CliqueWeights.indepSet_insert_induce {V : Type u} (G : SimpleGraph V) (A : Finset V) (v : V)
    (hA : ∀ b ∈ A, b ≠ v ∧ ¬G.Adj v b)
    (I : Finset (A : Set V))
    (hI : (G.induce (A : Set V)).IsIndepSet (I : Set _)) :
    G.IsIndepSet (↑(Insert.insert v (I.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) : Set V) ∧
      (Insert.insert v (I.map ⟨Subtype.val, Subtype.val_injective⟩)).card = I.card + 1 := by
  classical
  have hnot (b : V) (hb : b ∈ I.map ⟨Subtype.val, Subtype.val_injective⟩) :
      b ≠ v ∧ ¬G.Adj v b := by
    obtain ⟨b',_,rfl⟩ := Finset.mem_map.1 hb
    exact hA b' b'.property
  have hi := CliqueWeights.indepSet_image_induce G A I hI
  constructor
  · intro a ha b hb hab
    change a ∈ Insert.insert v (I.map _) at ha
    change b ∈ Insert.insert v (I.map _) at hb
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact fun _ ↦ hab rfl
      · exact (hnot b hb).2
    · rcases hb with rfl | hb
      · exact fun h ↦ (hnot a ha).2 h.symm
      · exact hi ha hb hab
  · rw [Finset.card_insert_of_notMem (fun h ↦ (hnot v h).1 rfl), Finset.card_map]

private lemma CliqueWeights.maximum_degree_potential_bound {V : Type u} [Fintype V] (k : ℕ) {B Δ : ℝ} (hB : 0 ≤ B) (hΔ : 3 ≤ Δ)
    (htri : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U) (w : U → ℝ),
      CliqueWeights.IsOptimizer H w → H.CliqueFree (k+2) → CliqueWeights.triangleMass H w ≤ B * CliqueWeights.edgeMass H w)
    (G : SimpleGraph V) (hf : G.CliqueFree (k+2)) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∀ q : V → ℝ, (∀ v, 0 ≤ q v) →
        CliqueWeights.potential G q ≤ ((3+3*B/2)*Real.log Δ) * (I.card : ℝ) := by
  classical
  have aux : ∀ n : ℕ, ∀ (U : Type u) [Fintype U], Fintype.card U = n →
      ∀ H : SimpleGraph U, H.CliqueFree (k+2) → (∀ v, (H.degree v : ℝ) ≤ Δ) →
        ∃ I : Finset U, H.IsIndepSet (I : Set U) ∧
          ∀ q : U → ℝ, (∀ v, 0 ≤ q v) →
            CliqueWeights.potential H q ≤ ((3+3*B/2)*Real.log Δ) * (I.card : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U _ hn H hfree hdegree
      rcases isEmpty_or_nonempty U with hU | hU
      · let _ := hU
        refine ⟨∅,by simp [CliqueWeights.mem_closedNeighbors],?_⟩
        intro q _
        simp [CliqueWeights.mem_closedNeighbors, CliqueWeights.potential,CliqueWeights.edgeMass,CliqueWeights.crossMass]
      · let _ := hU
        obtain ⟨w,hw⟩ := CliqueWeights.exists_optimizer H
        obtain ⟨v,hv⟩ := CliqueWeights.exists_cheap_vertex hw hΔ hB hdegree (htri H w hw hfree)
        let A : Finset U := (CliqueWeights.closedNeighbors H v)ᶜ
        have hA : ∀ b ∈ A, b ≠ v ∧ ¬H.Adj v b := by
          intro b hb
          simpa [CliqueWeights.mem_closedNeighbors, A] using hb
        have hcard : Fintype.card (A : Set U) < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (x := v) (by simp [CliqueWeights.mem_closedNeighbors, A])
        have hfreeA : (H.induce (A : Set U)).CliqueFree (k+2) :=
          (H.cliqueFree_induce_iff _ _).2 hfree.cliqueFreeOn
        have hdegA (a : (A : Set U)) : ((H.induce (A : Set U)).degree a : ℝ) ≤ Δ :=
          (Nat.cast_le.2 (CliqueWeights.degree_induce_le H A a)).trans (hdegree a)
        obtain ⟨I,hI,hIp⟩ := ih _ hcard (A : Set U) rfl (H.induce (A : Set U)) hfreeA hdegA
        obtain ⟨hJ,hJcard⟩ := CliqueWeights.indepSet_insert_induce H A v hA I hI
        refine ⟨Insert.insert v (I.map ⟨Subtype.val,Subtype.val_injective⟩),hJ,?_⟩
        intro q hq
        have hres := hIp (fun a ↦ w a) (fun a ↦ hw.1 a)
        rw [CliqueWeights.potential_induce] at hres
        have hcost := CliqueWeights.optimizer_deletion_cost hw (CliqueWeights.closedNeighbors H v)
        change CliqueWeights.potential H w - CliqueWeights.potential H (CliqueWeights.restrict A w) = _ at hcost
        rw [hJcard,Nat.cast_add,Nat.cast_one]
        have hmax := hw.2 q hq
        nlinarith
  exact aux _ V rfl G hf hdeg

private lemma CliqueWeights.log_le_one_add_quarter {t : ℝ} (ht : 0 < t) : Real.log t ≤ 1+t/4 := by
  have h4 : Real.log 4 ≤ 2 := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have he : Real.log 4 = 2*Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : (0 : ℝ) < 4))
  rw [Real.log_div ht.ne' (by norm_num : (4 : ℝ) ≠ 0)] at hh
  linarith

private lemma CliqueWeights.neighborMass_const {V : Type u} [Fintype V] (G : SimpleGraph V) (p : ℝ) (v : V) :
    CliqueWeights.neighborMass G (fun _ ↦ p) v = (G.degree v : ℝ)*p := by
  simp only [CliqueWeights.neighborMass,CliqueWeights.mass,Finset.sum_const,nsmul_eq_mul,CliqueWeights.card_neighbors]

private lemma CliqueWeights.edgeMass_const_le {V : Type u} [Fintype V] (G : SimpleGraph V) {Δ : ℝ}
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (p : ℝ) :
    CliqueWeights.edgeMass G (fun _ ↦ p) ≤ (Fintype.card V : ℝ)*Δ*p^2/2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ mul_le_mul_of_nonneg_right (hdeg v) (sq_nonneg p)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have he := CliqueWeights.edgeForm_self G (fun _ ↦ p)
  rw [CliqueWeights.edgeForm_neighbor] at he
  simp only [CliqueWeights.neighborMass_const] at he
  have he' : (∑ u, p*((G.degree u : ℝ)*p)) = ∑ u, (G.degree u : ℝ)*p^2 := by
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [he'] at he
  nlinarith

private lemma CliqueWeights.potential_const_lower {V : Type u} [Fintype V] (G : SimpleGraph V) {Δ : ℝ} (hΔ : 1 < Δ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    (Fintype.card V : ℝ)*(Real.log Δ)^2/(4*Δ) ≤
      CliqueWeights.potential G (fun _ ↦ Real.log Δ / Δ) := by
  have hΔpos : 0 < Δ := lt_trans zero_lt_one hΔ
  have ht : 0 < Real.log Δ := Real.log_pos hΔ
  have hp : 0 < Real.log Δ / Δ := div_pos ht hΔpos
  have hlog := CliqueWeights.log_le_one_add_quarter ht
  have hhe : Δ*(Real.log Δ/Δ) = Real.log Δ := by field_simp
  have hterm : Real.log Δ/4 ≤ 1-Real.log (Real.log Δ/Δ)-Δ*(Real.log Δ/Δ)/2 := by
    rw [Real.log_div ht.ne' hΔpos.ne', hhe]
    linarith
  have hc : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hterm (mul_nonneg hc hp.le)
  have he := CliqueWeights.edgeMass_const_le G hdeg (Real.log Δ/Δ)
  simp only [CliqueWeights.potential,CliqueWeights.vertexPotential,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have heq : (Fintype.card V : ℝ)*(Real.log Δ)^2/(4*Δ) =
      (Fintype.card V : ℝ)*(Real.log Δ/Δ)*(Real.log Δ/4) := by ring
  rw [heq]
  nlinarith

private lemma CliqueWeights.maximum_degree_independence {V : Type u} [Fintype V] (k : ℕ) {B Δ : ℝ} (hB : 0 ≤ B) (hΔ : 3 ≤ Δ)
    (htri : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U) (w : U → ℝ),
      CliqueWeights.IsOptimizer H w → H.CliqueFree (k+2) → CliqueWeights.triangleMass H w ≤ B * CliqueWeights.edgeMass H w)
    (G : SimpleGraph V) (hf : G.CliqueFree (k+2)) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    (Fintype.card V : ℝ)*Real.log Δ/(4*(3+3*B/2)*Δ) ≤ (G.indepNum : ℝ) := by
  have hΔpos : 0 < Δ := by linarith
  have ht : 0 < Real.log Δ := Real.log_pos (by linarith)
  have hD : 0 < 3+3*B/2 := by positivity
  obtain ⟨I,hI,hIp⟩ := CliqueWeights.maximum_degree_potential_bound k hB hΔ htri G hf hdeg
  have hupper := hIp (fun _ ↦ Real.log Δ/Δ) (fun _ ↦ (div_pos ht hΔpos).le)
  have hlower := CliqueWeights.potential_const_lower G (by linarith : 1 < Δ) hdeg
  have hc : (I.card : ℝ) ≤ G.indepNum := Nat.cast_le.2 hI.card_le_indepNum
  have hfinal := hupper.trans (mul_le_mul_of_nonneg_left hc (mul_pos hD ht).le)
  have hbound := hlower.trans hfinal
  apply (mul_le_mul_iff_left₀ (mul_pos hD ht)).1
  convert hbound using 1 <;> field_simp

private lemma CliqueWeights.indepNum_induce_le {V : Type u} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    (G.induce (A : Set V)).indepNum ≤ G.indepNum := by
  classical
  obtain ⟨I,hI⟩ := (G.induce (A : Set V)).exists_isNIndepSet_indepNum
  have h := (CliqueWeights.indepSet_image_induce G A I hI.isIndepSet).card_le_indepNum
  simpa only [Finset.card_map,hI.card_eq] using h

private lemma CliqueWeights.degree_cutoff_card {V : Type u} [Fintype V] (G : SimpleGraph V) {d : ℝ} (hd : 0 < d)
    (hsum : (∑ v, (G.degree v : ℝ)) = (Fintype.card V : ℝ)*d) :
    (Fintype.card V : ℝ)/2 ≤ ((Finset.univ.filter fun v ↦ (G.degree v : ℝ) ≤ 2*d).card : ℝ) := by
  classical
  let A : Finset V := Finset.univ.filter fun v ↦ (G.degree v : ℝ) ≤ 2*d
  have hv (v : V) (h : v ∈ Aᶜ) : 2*d ≤ (G.degree v : ℝ) := by
    have hh : ¬(G.degree v : ℝ) ≤ 2*d := by simpa [A] using h
    exact le_of_lt (lt_of_not_ge hh)
  have hlow := Finset.sum_le_sum (s := Aᶜ) fun v h ↦ hv v h
  simp only [Finset.sum_const,nsmul_eq_mul] at hlow
  have hu : (∑ v ∈ Aᶜ, (G.degree v : ℝ)) ≤ ∑ v, (G.degree v : ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hcard : (A.card : ℝ)+(Aᶜ.card : ℝ) = Fintype.card V := by
    exact_mod_cast Finset.card_add_card_compl A
  change (Fintype.card V : ℝ)/2 ≤ (A.card : ℝ)
  rw [hsum] at hu
  nlinarith

private lemma CliqueLog.sum_degrees_real {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem CliqueLog.logarithmic_independence_bound (r : ℕ) (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree r → 2 ≤ CliqueLog.averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (CliqueLog.averageDegree G) / CliqueLog.averageDegree G ≤
          (G.indepNum : ℝ) := by
  classical
  obtain ⟨B,hB,htri⟩ := CliqueWeights.exists_optimizer_triangle_bound.{0} (r-2)
  let D : ℝ := 3+3*B/2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1/(16*D),by positivity,?_⟩
  intro V _ G hf hd
  let d : ℝ := CliqueLog.averageDegree G
  have hd2 : 2 ≤ d := hd
  have hdpos : 0 < d := by linarith
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    intro hn
    have hz : CliqueLog.averageDegree G = 0 := by simp [CliqueLog.averageDegree,hn]
    rw [hz] at hd
    norm_num at hd
  have hsum : (∑ v, (G.degree v : ℝ)) = (Fintype.card V : ℝ)*d := by
    rw [CliqueLog.sum_degrees_real]
    dsimp [d, CliqueLog.averageDegree]
    field_simp
  let A : Finset V := Finset.univ.filter fun v ↦ (G.degree v : ℝ) ≤ 2*d
  have hAcard : (Fintype.card V : ℝ)/2 ≤ (Fintype.card (A : Set V) : ℝ) := by
    have he : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
    rw [he]
    exact CliqueWeights.degree_cutoff_card G hdpos hsum
  have hk : r-2+2 = r := Nat.sub_add_cancel (by omega)
  have hfree : (G.induce (A : Set V)).CliqueFree (r-2+2) := by
    rw [hk]
    exact (G.cliqueFree_induce_iff _ _).2 hf.cliqueFreeOn
  have hdeg (v : (A : Set V)) : ((G.induce (A : Set V)).degree v : ℝ) ≤ 2*d := by
    have hv : (G.degree v : ℝ) ≤ 2*d := (Finset.mem_filter.1 v.property).2
    exact (Nat.cast_le.2 (CliqueWeights.degree_induce_le G A v)).trans hv
  have hmax := CliqueWeights.maximum_degree_independence (r-2) hB.le (by linarith : 3 ≤ 2*d)
    htri (G.induce (A : Set V)) hfree hdeg
  have hi : ((G.induce (A : Set V)).indepNum : ℝ) ≤ G.indepNum :=
    Nat.cast_le.2 (CliqueWeights.indepNum_induce_le G A)
  have hlog : Real.log d ≤ Real.log (2*d) :=
    Real.log_le_log hdpos (by linarith)
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hnum : (Fintype.card V : ℝ)*Real.log d/2 ≤
      (Fintype.card (A : Set V) : ℝ)*Real.log (2*d) := by
    have h1 := mul_le_mul_of_nonneg_right hAcard hlog0
    have h2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (Fintype.card (A : Set V)))
    nlinarith
  have hden : 0 < 8*D*d := by positivity
  have hcompare := div_le_div_of_nonneg_right hnum hden.le
  change (Fintype.card (A : Set V) : ℝ)*Real.log (2*d)/(4*D*(2*d)) ≤ _ at hmax
  have heq : (1/(16*D))*(Fintype.card V : ℝ)*Real.log d/d =
      ((Fintype.card V : ℝ)*Real.log d/2)/(8*D*d) := by
    field_simp
    ring
  change (1/(16*D))*(Fintype.card V : ℝ)*Real.log d/d ≤ _
  rw [heq]
  apply hcompare.trans
  have hdeneq : 8*D*d = 4*D*(2*d) := by ring
  rw [hdeneq]
  exact hmax.trans hi

private theorem Erdos802Bridge.averageDegree_cast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (G.averageDegree : ℝ) = CliqueLog.averageDegree G := by
  classical
  simp only [SimpleGraph.averageDegree, CliqueLog.averageDegree,
    Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  have hsum := CliqueLog.sum_degrees_real G
  exact congrArg (fun x : ℝ => x / (Fintype.card V : ℝ)) hsum

private theorem Erdos802Bridge.all_degrees_bound (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r →
      c * (Fintype.card V : ℝ) * Real.log (CliqueLog.averageDegree G) /
        CliqueLog.averageDegree G ≤ (G.indepNum : ℝ) := by
  classical
  let s := Max.max r 4
  have hs : 4 ≤ s := Nat.le_max_right r 4
  have hsk : s - 2 + 2 = s := Nat.sub_add_cancel (by omega)
  obtain ⟨c₁, hc₁, hmain⟩ := CliqueLog.logarithmic_independence_bound s hs
  obtain ⟨B, hB, htri⟩ := CliqueWeights.exists_optimizer_triangle_bound.{0} (s - 2)
  let D : ℝ := 3 + 3 * B / 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let c₂ : ℝ := Real.log 4 / (32 * D)
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  let c := Min.min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨c, hc, ?_⟩
  intro V _ G hf
  have hfs : G.CliqueFree s := SimpleGraph.CliqueFree.mono (Nat.le_max_left r 4) hf
  let d := CliqueLog.averageDegree G
  have hd0 : 0 ≤ d := by dsimp [d, CliqueLog.averageDegree]; positivity
  change c * (Fintype.card V : ℝ) * Real.log d / d ≤ (G.indepNum : ℝ)
  by_cases hz : d = 0
  · simp [hz]
  have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hz)
  by_cases hd : 2 ≤ d
  · have hb := hmain G hfs hd
    have hfactor : 0 ≤ (Fintype.card V : ℝ) * Real.log d / d := by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))) hd0
    calc
      c * (Fintype.card V : ℝ) * Real.log d / d =
          c * ((Fintype.card V : ℝ) * Real.log d / d) := by ring
      _ ≤ c₁ * ((Fintype.card V : ℝ) * Real.log d / d) :=
        mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hfactor
      _ = c₁ * (Fintype.card V : ℝ) * Real.log d / d := by ring
      _ ≤ (G.indepNum : ℝ) := hb
  have hdlt : d < 2 := lt_of_not_ge hd
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    intro he
    have : d = 0 := by simp [d, CliqueLog.averageDegree, he]
    exact hz this
  have hsum : (∑ v, (G.degree v : ℝ)) = (Fintype.card V : ℝ) * d := by
    rw [CliqueLog.sum_degrees_real]
    dsimp [d, CliqueLog.averageDegree]
    field_simp
  let A : Finset V := Finset.univ.filter fun v ↦ (G.degree v : ℝ) ≤ 2 * d
  have hAcard : (Fintype.card V : ℝ) / 2 ≤ (Fintype.card (A : Set V) : ℝ) := by
    have he : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
    rw [he]
    exact CliqueWeights.degree_cutoff_card G hdpos hsum
  have hfree : (G.induce (A : Set V)).CliqueFree (s - 2 + 2) := by
    rw [hsk]
    exact (G.cliqueFree_induce_iff _ _).2 hfs.cliqueFreeOn
  have hdeg (v : (A : Set V)) : ((G.induce (A : Set V)).degree v : ℝ) ≤ 4 := by
    have hv : (G.degree v : ℝ) ≤ 2 * d := (Finset.mem_filter.mp v.property).2
    have hi := Nat.cast_le (α := ℝ).mpr (CliqueWeights.degree_induce_le G A v)
    linarith
  have hmax := CliqueWeights.maximum_degree_independence (s - 2) hB.le (by norm_num : (3 : ℝ) ≤ 4)
    htri (G.induce (A : Set V)) hfree hdeg
  have hi : ((G.induce (A : Set V)).indepNum : ℝ) ≤ (G.indepNum : ℝ) :=
    Nat.cast_le.mpr (CliqueWeights.indepNum_induce_le G A)
  have hden : 4 * (3 + 3 * B / 2) * 4 = 16 * D := by dsimp [D]; ring
  rw [hden] at hmax
  have hnum : (Fintype.card V : ℝ) * Real.log 4 / 2 ≤
      (Fintype.card (A : Set V) : ℝ) * Real.log 4 := by
    have hh := mul_le_mul_of_nonneg_right hAcard hlog4.le
    nlinarith
  have hquot := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 16 * D)
  have hstrong : c₂ * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) := by
    calc
      c₂ * (Fintype.card V : ℝ) =
          ((Fintype.card V : ℝ) * Real.log 4 / 2) / (16 * D) := by
        dsimp [c₂]
        field_simp
        ring
      _ ≤ (Fintype.card (A : Set V) : ℝ) * Real.log 4 / (16 * D) := hquot
      _ ≤ (G.indepNum : ℝ) := hmax.trans hi
  have hratio : Real.log d / d ≤ 1 := by
    apply (div_le_one hdpos).mpr
    have hh := Real.log_le_sub_one_of_pos hdpos
    linarith
  calc
    c * (Fintype.card V : ℝ) * Real.log d / d =
        (c * (Fintype.card V : ℝ)) * (Real.log d / d) := by ring
    _ ≤ c * (Fintype.card V : ℝ) :=
      mul_le_of_le_one_right (mul_nonneg hc.le (Nat.cast_nonneg _)) hratio
    _ ≤ c₂ * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg _)
    _ ≤ (G.indepNum : ℝ) := hstrong

private theorem Erdos802Bridge.erdos_802 : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (Real.log G.averageDegree / G.averageDegree) * n ≤ G.indepNum := by
  classical
  intro r
  obtain ⟨c, hc, hb⟩ := Erdos802Bridge.all_degrees_bound r
  refine ⟨c, hc, ?_⟩
  intro n G hf
  have hh := hb G hf
  rw [← Erdos802Bridge.averageDegree_cast] at hh
  simpa only [Fintype.card_fin, mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using hh

/- Sparse graphs also have a lower bound independent of the logarithmic coefficient.
Choose one endpoint of every edge. Removing those endpoints leaves an independent set. -/
private theorem card_vertices_le_indep_add_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ G.indepNum + G.edgeFinset.card := by
  classical
  let C := G.edgeFinset.image (fun e : Sym2 V => e.out.1)
  have cover : G.IsVertexCover (C : Set V) := by
    intro a b hab
    have he : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
    have hm : (s(a, b)).out.1 ∈ C := Finset.mem_image_of_mem _ he
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(a, b)) with ha | hb
    · exact Or.inl (ha ▸ hm)
    · exact Or.inr (hb ▸ hm)
  have hind : G.IsIndepSet (Cᶜ : Finset V) := by
    rw [Finset.coe_compl]
    exact SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr cover
  have hi := hind.card_le_indepNum
  have hc : C.card ≤ G.edgeFinset.card := Finset.card_image_le
  have htotal := Finset.card_compl_add_card C
  omega

/- The same positive constant works for every forbidden clique size up to a given R.
The edge count keeps the estimate informative at average degree zero or one. -/
private theorem uniform_clique_bound_with_sparse_endpoint
    (log_bound : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      G.CliqueFree r → c * (Real.log G.averageDegree / G.averageDegree) * n ≤ G.indepNum)
    (R : ℕ) : ∃ c > (0 : ℝ), ∀ r ≤ R, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      G.CliqueFree r → max (c * (Real.log G.averageDegree / G.averageDegree) * n)
        ((n : ℝ) - G.edgeFinset.card) ≤ G.indepNum := by
  obtain ⟨c, hc, h⟩ := log_bound R
  refine ⟨c, hc, ?_⟩
  intro r hr n G hf
  refine max_le (h n G (SimpleGraph.CliqueFree.mono hr hf)) ?_
  have hcard := card_vertices_le_indep_add_edges G
  rw [Fintype.card_fin] at hcard
  exact sub_le_iff_le_add.mpr (by exact_mod_cast hcard)

theorem Opn.erdos_802 :
    ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum := by
  intro r
  obtain ⟨c, hc, h⟩ := uniform_clique_bound_with_sparse_endpoint Erdos802Bridge.erdos_802 r
  exact ⟨c, hc, fun n G hf => (le_max_left _ _).trans (h r le_rfl n G hf)⟩
