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
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Erdős problem 120: Let $A \subseteq \mathbb{R}$ be an infinite set. — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/120.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Set MeasureTheory
open Erdos120

theorem Opn.erdos_120 :
    ∀ A : Set ℝ, A.Infinite → Erdos120For A := by
  -- approach: For countably many controlled chain families a single large compact set blocks even nonlinear images on finite samples with a margin. Compare Feng, Lai and Xiong, Prop. 3.2 (2312.01319). A reachability cut reduces the outstanding affine case to bounded sets with proportional gaps.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ (A : ℕ → Set ℝ) (P Q : ℕ → ℝ → ℝ → ℝ) (ε : ℝ),
    (0 < ε ∧ (∀ i : ℕ, ∀ K : ℝ, 0 < K →
      ∃ (x : ℕ → ℝ) (m : ℕ) (δ : ℝ), 0 < δ ∧
        (∀ j ≤ m, x j ∈ A i) ∧ (∀ j < m, P i (x (j+1)) (x j) ≤ δ) ∧
        K * δ < Q i (x m) (x 0))) →
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0 : ℝ) 1 ∧
      ENNReal.ofReal (1 - ε) < volume E ∧
      ∀ i : ℕ, ∀ L : ℝ, 0 < L →
        ∃ (F : Finset ℝ) (τ : ℝ), 0 < τ ∧ (∀ x ∈ F, x ∈ A i) ∧
          ∀ f : ℝ → ℝ, (∀ x ∈ F, ∀ y ∈ F,
            |f x - f y| ≤ L * P i x y ∧ Q i x y ≤ L * |f x - f y|) →
            ∃ x ∈ F, ∀ y ∈ E, τ ≤ |f x - y|) ∧
      (∀ (A : Set ℝ) (K L : ℝ),
    (0 < K ∧ K < L ∧ (∀ (a : ℕ → ℝ) (m : ℕ) (δ : ℝ), 0 < δ →
      (∀ j ≤ m, a j ∈ A) → (∀ j < m, |a (j+1) - a j| ≤ δ) →
      |a m - a 0| ≤ K * δ)) →
    (∀ x ∈ A, ∀ y ∈ A, x < y →
        ∃ u v : ℝ, x ≤ u ∧ u < v ∧ v ≤ y ∧ y - x ≤ L * (v-u) ∧
          ∀ z : ℝ, u < z → z < v → z ∉ A)) ∧
      (∀ A : Set ℝ,
    (A.Infinite ∧ (∃ M : ℝ, ∀ z ∈ A, |z| ≤ M) ∧
      ∃ L : ℝ, 0 < L ∧ (∀ x ∈ A, ∀ y ∈ A, x < y →
        ∃ u v : ℝ, x ≤ u ∧ u < v ∧ v ≤ y ∧ y - x ≤ L * (v-u) ∧
          ∀ z : ℝ, u < z → z < v → z ∉ A)) →
    Erdos120For A) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: One compact set and finite barriers for controlled maps
      -- claim: $\forall \varepsilon>0\ \exists E\subseteq [0,1],\ |E|>1-\varepsilon:\ \forall i\in\mathbb{N},L>0\ \exists F\subseteq_{fin} A_i,\tau>0\ \forall f\ (Q_i/L\le |\Delta f|\le L P_i\Rightarrow\max_{x\in F} d(f(x),E)\ge \tau)$
      have controlledChains : ∀ (A : ℕ → Set ℝ) (P Q : ℕ → ℝ → ℝ → ℝ) (ε : ℝ),
          (0 < ε ∧ (∀ i : ℕ, ∀ K : ℝ, 0 < K →
            ∃ (x : ℕ → ℝ) (m : ℕ) (δ : ℝ), 0 < δ ∧
              (∀ j ≤ m, x j ∈ A i) ∧ (∀ j < m, P i (x (j+1)) (x j) ≤ δ) ∧
              K * δ < Q i (x m) (x 0))) →
          ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0 : ℝ) 1 ∧
            ENNReal.ofReal (1 - ε) < volume E ∧
            ∀ i : ℕ, ∀ L : ℝ, 0 < L →
              ∃ (F : Finset ℝ) (τ : ℝ), 0 < τ ∧ (∀ x ∈ F, x ∈ A i) ∧
                ∀ f : ℝ → ℝ, (∀ x ∈ F, ∀ y ∈ F,
                  |f x - f y| ≤ L * P i x y ∧ Q i x y ≤ L * |f x - f y|) →
                  ∃ x ∈ F, ∀ y ∈ E, τ ≤ |f x - y| := by sorry
      exact controlledChains
    ·
      -- label: A gap from the last reachable point of a short-step chain
      -- claim: $\mathrm{span}\le K\,\mathrm{mesh}\Rightarrow\forall L>K,\ x<y\in A,\ \exists(u,v)\subseteq [x,y]\setminus A:\ v-u\ge(y-x)/L$
      have proportionalGaps : ∀ (A : Set ℝ) (K L : ℝ),
          (0 < K ∧ K < L ∧ (∀ (a : ℕ → ℝ) (m : ℕ) (δ : ℝ), 0 < δ →
            (∀ j ≤ m, a j ∈ A) → (∀ j < m, |a (j+1) - a j| ≤ δ) →
            |a m - a 0| ≤ K * δ)) →
          (∀ x ∈ A, ∀ y ∈ A, x < y →
              ∃ u v : ℝ, x ≤ u ∧ u < v ∧ v ≤ y ∧ y - x ≤ L * (v-u) ∧
                ∀ z : ℝ, u < z → z < v → z ∉ A) := by sorry
      exact proportionalGaps
    ·
      -- label: Bounded infinite sets with a proportional gap on each chord
      -- claim: $A\text{ infinite and bounded},\ \inf_{x<y\in A}\frac{\text{largest gap in }[x,y]}{y-x}>0\Rightarrow \mathrm{Erdos120For}(A)$
      have gappedCase : ∀ A : Set ℝ,
          (A.Infinite ∧ (∃ M : ℝ, ∀ z ∈ A, |z| ≤ M) ∧
            ∃ L : ℝ, 0 < L ∧ (∀ x ∈ A, ∀ y ∈ A, x < y →
              ∃ u v : ℝ, x ≤ u ∧ u < v ∧ v ≤ y ∧ y - x ≤ L * (v-u) ∧
                ∀ z : ℝ, u < z → z < v → z ∉ A)) →
          Erdos120For A := by sorry
      exact gappedCase
  obtain ⟨obstruct,gaps,remaining⟩ := pieces
  intro A hA
  by_cases hc : (∀ K : ℝ, 0 < K →
        ∃ (x : ℕ → ℝ) (m : ℕ) (δ : ℝ), 0 < δ ∧
          (∀ j ≤ m, x j ∈ A) ∧ (∀ j < m, |x (j+1) - x j| ≤ δ) ∧
          K * δ < |x m - x 0|)
  · obtain ⟨E,hcE,_,hμ,hf⟩ := obstruct (fun _ => A) (fun _ x y => |x-y|)
      (fun _ x y => |x-y|) 1 ⟨zero_lt_one,fun _ => hc⟩
    have hm : 0 < volume E := (bot_le : (0 : ENNReal) ≤ ENNReal.ofReal (1-1)).trans_lt hμ
    refine ⟨E,hcE.measurableSet,hm,?_⟩
    intro a b ha him
    have ha' := abs_pos.mpr ha
    let L := max |a| |a|⁻¹
    have hlo : |a|⁻¹ ≤ L := le_max_right _ _
    have hhi : |a| ≤ L := le_max_left _ _
    obtain ⟨F,τ,hτ,hF,hgap⟩ := hf 0 L (ha'.trans_le hhi)
    obtain ⟨x,hx,hfar⟩ := hgap (fun u => a * u + b) (by
      intro i hi j hj
      rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
      constructor
      · exact mul_le_mul_of_nonneg_right hhi (abs_nonneg _)
      · calc
          |i-j| = |a|⁻¹ * (|a| * |i-j|) := by rw [inv_mul_cancel_left₀ ha'.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right hlo (mul_nonneg ha'.le (abs_nonneg _)))
    have hle := hfar _ (him ⟨x,hF x hx,rfl⟩)
    simp only [sub_self, abs_zero] at hle
    exact hτ.not_ge hle
  · obtain ⟨K,h⟩ := not_forall.mp hc
    obtain ⟨hK,hs⟩ := Classical.not_imp.mp h
    have bound : ∀ (a : ℕ → ℝ) (m : ℕ) (δ : ℝ), 0 < δ →
        (∀ j ≤ m, a j ∈ A) → (∀ j < m, |a (j+1) - a j| ≤ δ) →
        |a m - a 0| ≤ K * δ := by
      intro a m δ hd hin hstep
      exact le_of_not_gt fun hgt => hs ⟨a,m,δ,hd,hin,hstep,hgt⟩
    by_cases hb : ∃ M : ℝ, ∀ z ∈ A, |z| ≤ M
    · exact remaining A ⟨hA,hb,K+1,by linarith,gaps A K (K+1) ⟨hK,by linarith,bound⟩⟩
    · refine ⟨Icc (0 : ℝ) 1,measurableSet_Icc,by rw [Real.volume_Icc]; norm_num,?_⟩
      intro a b ha him
      apply hb
      refine ⟨(1+|b|)/|a|,?_⟩
      intro z hz
      have hz' : a*z+b ∈ Icc (0 : ℝ) 1 := him ⟨z,hz,rfl⟩
      apply (le_div_iff₀ (abs_pos.mpr ha)).mpr
      rw [mul_comm,← abs_mul,abs_le]
      exact ⟨by linarith [hz'.1,le_abs_self b],by linarith [hz'.2,neg_le_abs b]⟩
