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

/-! The Manickam–Miklós–Singhi conjecture (1988) — imported from google-deepmind/formal-conjectures (FormalConjectures/Paper/ManickamMiklosSinghiConjecture.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Finset
open ManickamMiklosSinghiConjecture

theorem Opn.manickam_miklos_singhi_conjecture :
    ∀ (n k : ℕ), 1 ≤ k → 4 * k ≤ n → ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
      (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x := by
  -- approach: Reduce to 4k < n < 5k with k at least three. For the complement step (compare Iarovikova, Kupavskii and Tian, arXiv:2612.08455, Prop. 6), retain the count of ordered disjoint nonnegative pairs as a quantitative surplus. Start the multiples of k at n=k. For k=2 use a separate matching argument.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ (n k : ℕ) (x : Fin n → ℝ) (S : Finset (Fin n)) (G : Finset (Finset (Fin n))), 1 ≤ k → 2*k ≤ n →
    (∀ y : Fin (n-k) → ℝ, ∑ i, y i = 0 →
      (n-k-1).choose (k-1) ≤ nonnegSubsetCount (n-k) k y) →
    ∑ i, x i = 0 → S.card = k → ∑ i ∈ S, x i < 0 →
    (∀ T : Finset (Fin n), T.card = k → 0 ≤ ∑ i ∈ T, x i → T ∈ G) →
    (n-k-1).choose (k-1) ≤ (G.filter (fun T => Disjoint S T)).card) ∧
      (∀ (n k : ℕ) (G : Finset (Finset (Fin n))), 1 ≤ k → 2*k ≤ n →
    G ⊆ (univ : Finset (Fin n)).powersetCard k →
    (∀ S ∈ (univ : Finset (Fin n)).powersetCard k, S ∉ G →
      (n-k-1).choose (k-1) ≤ (G.filter (fun T => Disjoint S T)).card) →
    k * n.choose k * (n-k).choose k +
      (n-k) * (∑ S ∈ G, (G.filter (fun T => Disjoint S T)).card) ≤
        n * G.card * (n-k).choose k) ∧
      (∀ (n : ℕ) (x : Fin n → ℝ), 8 ≤ n → (∑ i, x i) = 0 → n-1 ≤ nonnegSubsetCount n 2 x) ∧
      (∀ (n k : ℕ) (x : Fin n → ℝ), 3 ≤ k → 4*k < n → n < 5*k →
    ∑ i, x i = 0 → (n-1).choose (k-1) ≤ nonnegSubsetCount n k x) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      -- label: A zero-sum bound on a negative set’s complement
      -- claim: $\mathcal G\supseteq\{T\in{[n]\choose k}:x(T)\ge 0\},\ {\rm MMS}(n-k,k),\ x(S)<0\ \Longrightarrow\ d_{\mathcal G}(S)\ge {n-k-1\choose k-1}$
      have complementTransfer : ∀ (n k : ℕ) (x : Fin n → ℝ) (S : Finset (Fin n)) (G : Finset (Finset (Fin n))), 1 ≤ k → 2*k ≤ n →
          (∀ y : Fin (n-k) → ℝ, ∑ i, y i = 0 →
            (n-k-1).choose (k-1) ≤ nonnegSubsetCount (n-k) k y) →
          ∑ i, x i = 0 → S.card = k → ∑ i ∈ S, x i < 0 →
          (∀ T : Finset (Fin n), T.card = k → 0 ≤ ∑ i ∈ T, x i → T ∈ G) →
          (n-k-1).choose (k-1) ≤ (G.filter (fun T => Disjoint S T)).card := by sorry
      exact complementTransfer
    ·
      -- label: A disjoint-pair surplus for uniform families
      -- claim: $d_{\mathcal G}(S)\ge {n-k-1\choose k-1}\ (S\notin\mathcal G)\ \Longrightarrow\ {n-k\choose k}(n|\mathcal G|-k{n\choose k})\ge(n-k)\sum_{S\in\mathcal G}d_{\mathcal G}(S)$
      have disjointSurplus : ∀ (n k : ℕ) (G : Finset (Finset (Fin n))), 1 ≤ k → 2*k ≤ n →
          G ⊆ (univ : Finset (Fin n)).powersetCard k →
          (∀ S ∈ (univ : Finset (Fin n)).powersetCard k, S ∉ G →
            (n-k-1).choose (k-1) ≤ (G.filter (fun T => Disjoint S T)).card) →
          k * n.choose k * (n-k).choose k +
            (n-k) * (∑ S ∈ G, (G.filter (fun T => Disjoint S T)).card) ≤
              n * G.card * (n-k).choose k := by sorry
      exact disjointSurplus
    ·
      -- label: The nonnegative pair bound by Hall’s theorem
      -- claim: $n\ge8,\ \sum x_i=0\ \Longrightarrow\ |\{\{i,j\}:i\ne j,\ x_i+x_j\ge0\}|\ge n-1$
      have nonnegativePairs : ∀ (n : ℕ) (x : Fin n → ℝ), 8 ≤ n → (∑ i, x i) = 0 → n-1 ≤ nonnegSubsetCount n 2 x := by sorry
      exact nonnegativePairs
    ·
      -- label: The strict strip for subset sizes at least three
      -- claim: $k\ge3,\ 4k<n<5k,\ \sum x_i=0\ \Longrightarrow\ N_+(x,k)\ge{n-1\choose k-1}$
      have middleStrip : ∀ (n k : ℕ) (x : Fin n → ℝ), 3 ≤ k → 4*k < n → n < 5*k →
          ∑ i, x i = 0 → (n-1).choose (k-1) ≤ nonnegSubsetCount n k x := by sorry
      exact middleStrip
  obtain ⟨transfer, count, pairs, strip⟩ := pieces
  intro n k hk hn
  have posk : 0 < k := hk
  have id : ∀ m : ℕ, k ≤ m → m * (m-1).choose (k-1) = m.choose k * k := by
    intro m hm
    have h := Nat.add_one_mul_choose_eq (m-1) (k-1)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.sub_add_cancel hk] at h
    exact h
  have main : ∀ m : ℕ, m = k ∨ m = 2*k ∨ m = 3*k ∨ 4*k ≤ m →
      ∀ x : Fin m → ℝ, ∑ i, x i = 0 → (m-1).choose (k-1) ≤ nonnegSubsetCount m k x := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hp x hx
      by_cases base : m = k
      · subst m
        rw [Nat.choose_self]
        change 0 < _
        exact card_pos.mpr ⟨univ,
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.rfl, by simp⟩, le_of_eq hx.symm⟩⟩
      by_cases small : 4*k < m ∧ m < 5*k
      · by_cases two : k = 2
        · subst k
          simpa using pairs m x (by omega) hx
        · exact strip m k x (by omega) small.1 small.2 hx
      have hm : 2*k ≤ m := by omega
      have lower : ∀ y : Fin (m-k) → ℝ, ∑ i, y i = 0 →
          (m-k-1).choose (k-1) ≤ nonnegSubsetCount (m-k) k y :=
        ih (m-k) (by omega) (by omega)
      let G := ((univ : Finset (Fin m)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)
      have h := count m k G hk hm (filter_subset _ _) (by
        intro S hs bad
        have neg : ∑ i ∈ S, x i < 0 := lt_of_not_ge fun h => bad (mem_filter.mpr ⟨hs, h⟩)
        exact transfer m k x S G hk hm lower hx (mem_powersetCard.mp hs).2 neg
          (fun T ht hxT => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩, hxT⟩))
      have hd : 0 < (m-k).choose k := Nat.choose_pos (by omega)
      have le : k * m.choose k ≤ m * G.card :=
        Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans h) hd
      rw [mul_comm k, ← id m (by omega)] at le
      exact Nat.le_of_mul_le_mul_left le (by omega)
  exact main n (by omega)
