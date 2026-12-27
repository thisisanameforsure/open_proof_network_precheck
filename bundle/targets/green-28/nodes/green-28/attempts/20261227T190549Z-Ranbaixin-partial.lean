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
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Green's Open Problem 28 — imported from google-deepmind/formal-conjectures (FormalConjectures/GreensOpenProblems/28.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Green28

theorem Opn.green_28 :
    ∀ (X Y : PMF ℤ), -- marginals, independence is built into indepSum
    X.support.Finite ∧ Y.support.Finite ∧ IsUniformOnSupport (indepSum X Y) →
      IsUniformOnSupport X ∧ IsUniformOnSupport Y := by
  -- approach: Compare common offsets at the extremes of the sum, then bound the mass beyond the first split using the next diagonal. Flatness on the restricted family remains open. Compare Hasanbegović (2611.14596) and Twin Heterodox (2612.03716).
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ (X Y : PMF ℤ), X.support.Finite ∧ Y.support.Finite ∧
    IsUniformOnSupport (indepSum X Y) →
    (IsUniformOnSupport X ∧ IsUniformOnSupport Y) ∨
    ∃ (A B : Finset ℤ) (a b : ℤ → ℝ) (x y d : ℤ) (u v e : ℤ),
    (∀ i, i ∈ A ↔ i ∈ X.support) ∧ (∀ j, j ∈ B ↔ j ∈ Y.support) ∧
    (∀ i, a i = (X i).toReal) ∧ (∀ j, b j = (Y j).toReal) ∧
    ((x ∈ A ∧ y ∈ B ∧ x + d ∈ A ∧ y + d ∈ B ∧ 0 < d ∧
      (∀ i ∈ A, x ≤ i ∧ 0 < a i ∧ (i < x + d → a i = a x)) ∧
      (∀ j ∈ B, y ≤ j ∧ 0 < b j ∧ (j < y + d → b j = b y)) ∧
      a (x + d) * b y + a x * b (y + d) = a x * b y) ∧
    u ∈ A ∧ v ∈ B ∧ (∀ i ∈ A, i ≤ u) ∧ (∀ j ∈ B, j ≤ v) ∧
    0 < e ∧ d ≠ e ∧ u-x ≠ v-y ∧ d+e ≤ min (u-x) (v-y) ∧
    u-e ∈ A ∧ v-e ∈ B ∧
    (∀ r : ℤ, 0 < r → x+r ∈ A → y+r ∈ B →
      d ≤ r ∧ r+e ≤ min (u-x) (v-y) ∧ u-r ∉ A ∧ v-r ∉ B) ∧
    (∀ s : ℤ, 0 < s → u-s ∈ A → v-s ∈ B →
      e ≤ s ∧ d+s ≤ min (u-x) (v-y) ∧ x+s ∉ A ∧ y+s ∉ B) ∧
    (v-y < u-x → max (A.filter (fun i => x < i ∧ y+(i-x) ∈ B)).card
        (A.filter (fun i => i < u ∧ v-(u-i) ∈ B)).card <
        (A.filter (fun i => x+u-i ∉ A)).card) ∧
    (u-x < v-y → max (B.filter (fun j => y < j ∧ x+(j-y) ∈ A)).card
        (B.filter (fun j => j < v ∧ u-(v-j) ∈ A)).card <
        (B.filter (fun j => y+v-j ∉ B)).card) ∧
    ((∀ i ∈ A, x+u-i ∉ A → ∀ k ∈ A, x+u-k ∉ A → i = k) →
      d+e = u-x ∧ d+e < v-y ∧ a (x+d) < a x ∧
      (∀ i ∈ A, i ≠ x+d → a i = a x) ∧
      b (y+d) = b (v-e) ∧ b (y+d) < b y)) ∧ (∀ i ∈ A, ∀ j ∈ B,
       ∑ p ∈ (A.product B).filter (fun p => p.1 + p.2 = i+j), a p.1 * b p.2 = a x * b y)) ∧
      (∀ (A B : Finset ℤ) (a b : ℤ → ℝ) (x y d : ℤ),
    (x ∈ A ∧ y ∈ B ∧ x + d ∈ A ∧ y + d ∈ B ∧ 0 < d ∧
      (∀ i ∈ A, x ≤ i ∧ 0 < a i ∧ (i < x + d → a i = a x)) ∧
      (∀ j ∈ B, y ≤ j ∧ 0 < b j ∧ (j < y + d → b j = b y)) ∧
      a (x + d) * b y + a x * b (y + d) = a x * b y) ∧
    (∑ p ∈ (A.product B).filter (fun p => p.1 + p.2 = x+y+2*d), a p.1 * b p.2) = a x * b y →
    ∃ z : ℝ, z = (∑ i ∈ A.filter (fun i => x+d < i ∧ x+y+2*d-i ∈ B), a i * b y) +
        (∑ j ∈ B.filter (fun j => y+d < j ∧ x+y+2*d-j ∈ A), a x * b j) ∧
      z + a (x+d) * b (y+d) = a x * b y ∧
      3 * (a x * b y) ≤ 4 * z ∧ max (a (x+d) * b y) (a x * b (y+d)) < z) ∧
      (∀ (A B : Finset ℤ) (a b : ℤ → ℝ) (x y d : ℤ) (u v e : ℤ),
    ((x ∈ A ∧ y ∈ B ∧ x + d ∈ A ∧ y + d ∈ B ∧ 0 < d ∧
      (∀ i ∈ A, x ≤ i ∧ 0 < a i ∧ (i < x + d → a i = a x)) ∧
      (∀ j ∈ B, y ≤ j ∧ 0 < b j ∧ (j < y + d → b j = b y)) ∧
      a (x + d) * b y + a x * b (y + d) = a x * b y) ∧
    u ∈ A ∧ v ∈ B ∧ (∀ i ∈ A, i ≤ u) ∧ (∀ j ∈ B, j ≤ v) ∧
    0 < e ∧ d ≠ e ∧ u-x ≠ v-y ∧ d+e ≤ min (u-x) (v-y) ∧
    u-e ∈ A ∧ v-e ∈ B ∧
    (∀ r : ℤ, 0 < r → x+r ∈ A → y+r ∈ B →
      d ≤ r ∧ r+e ≤ min (u-x) (v-y) ∧ u-r ∉ A ∧ v-r ∉ B) ∧
    (∀ s : ℤ, 0 < s → u-s ∈ A → v-s ∈ B →
      e ≤ s ∧ d+s ≤ min (u-x) (v-y) ∧ x+s ∉ A ∧ y+s ∉ B) ∧
    (v-y < u-x → max (A.filter (fun i => x < i ∧ y+(i-x) ∈ B)).card
        (A.filter (fun i => i < u ∧ v-(u-i) ∈ B)).card <
        (A.filter (fun i => x+u-i ∉ A)).card) ∧
    (u-x < v-y → max (B.filter (fun j => y < j ∧ x+(j-y) ∈ A)).card
        (B.filter (fun j => j < v ∧ u-(v-j) ∈ A)).card <
        (B.filter (fun j => y+v-j ∉ B)).card) ∧
    ((∀ i ∈ A, x+u-i ∉ A → ∀ k ∈ A, x+u-k ∉ A → i = k) →
      d+e = u-x ∧ d+e < v-y ∧ a (x+d) < a x ∧
      (∀ i ∈ A, i ≠ x+d → a i = a x) ∧
      b (y+d) = b (v-e) ∧ b (y+d) < b y)) ∧ (∃ z : ℝ, z = (∑ i ∈ A.filter (fun i => x+d < i ∧ x+y+2*d-i ∈ B), a i * b y) +
        (∑ j ∈ B.filter (fun j => y+d < j ∧ x+y+2*d-j ∈ A), a x * b j) ∧
      z + a (x+d) * b (y+d) = a x * b y ∧
      3 * (a x * b y) ≤ 4 * z ∧ max (a (x+d) * b y) (a x * b (y+d)) < z) →
    ∃ i ∈ A, ∃ j ∈ B, ∑ p ∈ (A.product B).filter (fun p => p.1 + p.2 = i+j),
      a p.1 * b p.2 ≠ a x * b y) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: Endpoint gaps, missing reflections and unpaired labels
      -- claim: $\neg U \Rightarrow \exists A,B,a,b,d,e:\ d\ne e,\ w_A\ne w_B,\ \forall r\in D_{\rm low},\ r+e\le\min(w_A,w_B),\ \{u-r\}\cap A=\{v-r\}\cap B=\varnothing,\ N_{\rm wide}>\max(|D_{\rm low}|,|D_{\rm high}|)$
      have endpointOffsets : ∀ (X Y : PMF ℤ), X.support.Finite ∧ Y.support.Finite ∧
          IsUniformOnSupport (indepSum X Y) →
          (IsUniformOnSupport X ∧ IsUniformOnSupport Y) ∨
          ∃ (A B : Finset ℤ) (a b : ℤ → ℝ) (x y d : ℤ) (u v e : ℤ),
          (∀ i, i ∈ A ↔ i ∈ X.support) ∧ (∀ j, j ∈ B ↔ j ∈ Y.support) ∧
          (∀ i, a i = (X i).toReal) ∧ (∀ j, b j = (Y j).toReal) ∧
          ((x ∈ A ∧ y ∈ B ∧ x + d ∈ A ∧ y + d ∈ B ∧ 0 < d ∧
            (∀ i ∈ A, x ≤ i ∧ 0 < a i ∧ (i < x + d → a i = a x)) ∧
            (∀ j ∈ B, y ≤ j ∧ 0 < b j ∧ (j < y + d → b j = b y)) ∧
            a (x + d) * b y + a x * b (y + d) = a x * b y) ∧
          u ∈ A ∧ v ∈ B ∧ (∀ i ∈ A, i ≤ u) ∧ (∀ j ∈ B, j ≤ v) ∧
          0 < e ∧ d ≠ e ∧ u-x ≠ v-y ∧ d+e ≤ min (u-x) (v-y) ∧
          u-e ∈ A ∧ v-e ∈ B ∧
          (∀ r : ℤ, 0 < r → x+r ∈ A → y+r ∈ B →
            d ≤ r ∧ r+e ≤ min (u-x) (v-y) ∧ u-r ∉ A ∧ v-r ∉ B) ∧
          (∀ s : ℤ, 0 < s → u-s ∈ A → v-s ∈ B →
            e ≤ s ∧ d+s ≤ min (u-x) (v-y) ∧ x+s ∉ A ∧ y+s ∉ B) ∧
          (v-y < u-x → max (A.filter (fun i => x < i ∧ y+(i-x) ∈ B)).card
              (A.filter (fun i => i < u ∧ v-(u-i) ∈ B)).card <
              (A.filter (fun i => x+u-i ∉ A)).card) ∧
          (u-x < v-y → max (B.filter (fun j => y < j ∧ x+(j-y) ∈ A)).card
              (B.filter (fun j => j < v ∧ u-(v-j) ∈ A)).card <
              (B.filter (fun j => y+v-j ∉ B)).card) ∧
          ((∀ i ∈ A, x+u-i ∉ A → ∀ k ∈ A, x+u-k ∉ A → i = k) →
            d+e = u-x ∧ d+e < v-y ∧ a (x+d) < a x ∧
            (∀ i ∈ A, i ≠ x+d → a i = a x) ∧
            b (y+d) = b (v-e) ∧ b (y+d) < b y)) ∧ (∀ i ∈ A, ∀ j ∈ B,
             ∑ p ∈ (A.product B).filter (fun p => p.1 + p.2 = i+j), a p.1 * b p.2 = a x * b y) := by sorry
      exact endpointOffsets
    ·
      -- label: Sharp mass required at twice the first shared displacement
      -- claim: $u+v=W,\ S(2d)=W\ \Longrightarrow\ z=W-uv/W\ge 3W/4,\quad z>\max(u,v)$
      have secondBandMass : ∀ (A B : Finset ℤ) (a b : ℤ → ℝ) (x y d : ℤ),
          (x ∈ A ∧ y ∈ B ∧ x + d ∈ A ∧ y + d ∈ B ∧ 0 < d ∧
            (∀ i ∈ A, x ≤ i ∧ 0 < a i ∧ (i < x + d → a i = a x)) ∧
            (∀ j ∈ B, y ≤ j ∧ 0 < b j ∧ (j < y + d → b j = b y)) ∧
            a (x + d) * b y + a x * b (y + d) = a x * b y) ∧
          (∑ p ∈ (A.product B).filter (fun p => p.1 + p.2 = x+y+2*d), a p.1 * b p.2) = a x * b y →
          ∃ z : ℝ, z = (∑ i ∈ A.filter (fun i => x+d < i ∧ x+y+2*d-i ∈ B), a i * b y) +
              (∑ j ∈ B.filter (fun j => y+d < j ∧ x+y+2*d-j ∈ A), a x * b j) ∧
            z + a (x+d) * b (y+d) = a x * b y ∧
            3 * (a x * b y) ≤ 4 * z ∧ max (a (x+d) * b y) (a x * b (y+d)) < z := by sorry
      exact secondBandMass
    ·
      -- label: Exclude flat convolution after the offset and mass tests
      -- claim: $\text{Endpoint and second-band tests}\ \Longrightarrow\ \exists i\in A,\ j\in B:\ S(i+j)\ne a_x b_y$
      have excludeRemainingWeights : ∀ (A B : Finset ℤ) (a b : ℤ → ℝ) (x y d : ℤ) (u v e : ℤ),
          ((x ∈ A ∧ y ∈ B ∧ x + d ∈ A ∧ y + d ∈ B ∧ 0 < d ∧
            (∀ i ∈ A, x ≤ i ∧ 0 < a i ∧ (i < x + d → a i = a x)) ∧
            (∀ j ∈ B, y ≤ j ∧ 0 < b j ∧ (j < y + d → b j = b y)) ∧
            a (x + d) * b y + a x * b (y + d) = a x * b y) ∧
          u ∈ A ∧ v ∈ B ∧ (∀ i ∈ A, i ≤ u) ∧ (∀ j ∈ B, j ≤ v) ∧
          0 < e ∧ d ≠ e ∧ u-x ≠ v-y ∧ d+e ≤ min (u-x) (v-y) ∧
          u-e ∈ A ∧ v-e ∈ B ∧
          (∀ r : ℤ, 0 < r → x+r ∈ A → y+r ∈ B →
            d ≤ r ∧ r+e ≤ min (u-x) (v-y) ∧ u-r ∉ A ∧ v-r ∉ B) ∧
          (∀ s : ℤ, 0 < s → u-s ∈ A → v-s ∈ B →
            e ≤ s ∧ d+s ≤ min (u-x) (v-y) ∧ x+s ∉ A ∧ y+s ∉ B) ∧
          (v-y < u-x → max (A.filter (fun i => x < i ∧ y+(i-x) ∈ B)).card
              (A.filter (fun i => i < u ∧ v-(u-i) ∈ B)).card <
              (A.filter (fun i => x+u-i ∉ A)).card) ∧
          (u-x < v-y → max (B.filter (fun j => y < j ∧ x+(j-y) ∈ A)).card
              (B.filter (fun j => j < v ∧ u-(v-j) ∈ A)).card <
              (B.filter (fun j => y+v-j ∉ B)).card) ∧
          ((∀ i ∈ A, x+u-i ∉ A → ∀ k ∈ A, x+u-k ∉ A → i = k) →
            d+e = u-x ∧ d+e < v-y ∧ a (x+d) < a x ∧
            (∀ i ∈ A, i ≠ x+d → a i = a x) ∧
            b (y+d) = b (v-e) ∧ b (y+d) < b y)) ∧ (∃ z : ℝ, z = (∑ i ∈ A.filter (fun i => x+d < i ∧ x+y+2*d-i ∈ B), a i * b y) +
              (∑ j ∈ B.filter (fun j => y+d < j ∧ x+y+2*d-j ∈ A), a x * b j) ∧
            z + a (x+d) * b (y+d) = a x * b y ∧
            3 * (a x * b y) ≤ 4 * z ∧ max (a (x+d) * b y) (a x * b (y+d)) < z) →
          ∃ i ∈ A, ∃ j ∈ B, ∑ p ∈ (A.product B).filter (fun p => p.1 + p.2 = i+j),
            a p.1 * b p.2 ≠ a x * b y := by sorry
      exact excludeRemainingWeights
  obtain ⟨obstruction,replenish,noFit⟩ := pieces
  intro X Y h
  rcases obstruction X Y h with done |
    ⟨A,B,a,b,x,y,d,u,v,e,_,_,_,_,conditions,uniform⟩
  · exact done
  have hdiag : (∑ p ∈ (A.product B).filter (fun p => p.1 + p.2 = x+y+2*d),
      a p.1 * b p.2) = a x * b y := by
    rw [show x+y+2*d = (x+d)+(y+d) by omega]
    exact uniform _ conditions.1.2.2.1 _ conditions.1.2.2.2.1
  have hz := replenish A B a b x y d ⟨conditions.1,hdiag⟩
  obtain ⟨i,hi,j,hj,hbad⟩ := noFit A B a b x y d u v e ⟨conditions,hz⟩
  exact (hbad (uniform i hi j hj)).elim
