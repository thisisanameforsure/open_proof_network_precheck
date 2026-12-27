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

/-! Ben Green's Open Problem 70 — imported from google-deepmind/formal-conjectures (FormalConjectures/GreensOpenProblems/70.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open scoped Finset
open Green70

theorem Opn.green_70 :
    ∀ k ℓ : ℕ, ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
      n₀ ≤ #P → HasCollinear k P ∨ HasMutuallyVisible ℓ P := by
  -- approach: Use the island induction of Kominers (2612.01532, §§1–2). Peel extreme points to upgrade the blocked-point count to a hereditary triple bound. It remains to find a sparse island or view. For the boundary use minimum height as in Kára, Pór and Wood (2005).
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ (k ℓ : ℕ) (P : Finset (ℝ × ℝ)), k ≤ 3 ∨ ℓ ≤ 3 → max k ℓ ≤ P.card →
    HasCollinear k P ∨ HasMutuallyVisible ℓ P) ∧
      (∀ (P : Finset (ℝ × ℝ)) (m : ℕ), 1 ≤ m → (∀ U : Finset (ℝ × ℝ), (U ⊆ P ∧ ∀ x ∈ P, x ∈ convexHull ℝ (U : Set (ℝ × ℝ)) → x ∈ U) →
      U.card = m → ∀ p ∈ P, p ∉ U → ∃ q ∈ U, ¬ Visible P p q) →
    ∀ W : Finset (ℝ × ℝ), (W ⊆ P ∧ ∀ x ∈ P, x ∈ convexHull ℝ (W : Set (ℝ × ℝ)) → x ∈ W) →
      (∑ j ∈ Finset.range W.card, j / m) ≤ {T : Finset (ℝ × ℝ) | T ⊆ W ∧ T.card = 3 ∧ Collinear ℝ (T : Set (ℝ × ℝ))}.ncard ∧
      ∀ p ∈ P, p ∉ W → W.card / m ≤ {q : ℝ × ℝ | q ∈ W ∧ ¬ Visible P p q}.ncard) ∧
      (∀ (k m : ℕ), 4 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ), n₀ ≤ P.card →
    ¬ HasCollinear k P → ∃ W : Finset (ℝ × ℝ), (W ⊆ P ∧ ∀ x ∈ P, x ∈ convexHull ℝ (W : Set (ℝ × ℝ)) → x ∈ W) ∧ 2*m ≤ W.card ∧
      (8*m*{T : Finset (ℝ × ℝ) | T ⊆ W ∧ T.card = 3 ∧ Collinear ℝ (T : Set (ℝ × ℝ))}.ncard < W.card^2 ∨
      ∃ p ∈ P, p ∉ W ∧ 2*m*{q : ℝ × ℝ | q ∈ W ∧ ¬ Visible P p q}.ncard < W.card)) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: Visible triangles and the small-parameter boundary
      -- claim: $\min(k,\ell)\le 3,\ |P|\ge\max(k,\ell)\ \Longrightarrow\ P\text{ has a } k\text{-line or a visible }\ell\text{-clique}$
      have visibilityBoundary : ∀ (k ℓ : ℕ) (P : Finset (ℝ × ℝ)), k ≤ 3 ∨ ℓ ≤ 3 → max k ℓ ≤ P.card →
          HasCollinear k P ∨ HasMutuallyVisible ℓ P := by sorry
      exact visibilityBoundary
    ·
      -- label: Hereditary bounds for blockers and collinear triples
      -- claim: $\text{All external views of }m\text{-islands blocked}\ \Longrightarrow\ T(W)\ge\sum_{0\le j<|W|}\lfloor j/m\rfloor,\ b(p,W)\ge\lfloor |W|/m\rfloor$
      have islandObstructions : ∀ (P : Finset (ℝ × ℝ)) (m : ℕ), 1 ≤ m → (∀ U : Finset (ℝ × ℝ), (U ⊆ P ∧ ∀ x ∈ P, x ∈ convexHull ℝ (U : Set (ℝ × ℝ)) → x ∈ U) →
            U.card = m → ∀ p ∈ P, p ∉ U → ∃ q ∈ U, ¬ Visible P p q) →
          ∀ W : Finset (ℝ × ℝ), (W ⊆ P ∧ ∀ x ∈ P, x ∈ convexHull ℝ (W : Set (ℝ × ℝ)) → x ∈ W) →
            (∑ j ∈ Finset.range W.card, j / m) ≤ {T : Finset (ℝ × ℝ) | T ⊆ W ∧ T.card = 3 ∧ Collinear ℝ (T : Set (ℝ × ℝ))}.ncard ∧
            ∀ p ∈ P, p ∉ W → W.card / m ≤ {q : ℝ × ℝ | q ∈ W ∧ ¬ Visible P p q}.ncard := by sorry
      exact islandObstructions
    ·
      -- label: A sparse view or few triples in a large island
      -- claim: $\text{Large sets without a }k\text{-line contain an island }|W|\ge2m\text{ with }8m T(W)<|W|^2\text{ or }2m b(p,W)<|W|$
      have islandSparsity : ∀ (k m : ℕ), 4 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ), n₀ ≤ P.card →
          ¬ HasCollinear k P → ∃ W : Finset (ℝ × ℝ), (W ⊆ P ∧ ∀ x ∈ P, x ∈ convexHull ℝ (W : Set (ℝ × ℝ)) → x ∈ W) ∧ 2*m ≤ W.card ∧
            (8*m*{T : Finset (ℝ × ℝ) | T ⊆ W ∧ T.card = 3 ∧ Collinear ℝ (T : Set (ℝ × ℝ))}.ncard < W.card^2 ∨
            ∃ p ∈ P, p ∉ W ∧ 2*m*{q : ℝ × ℝ | q ∈ W ∧ ¬ Visible P p q}.ncard < W.card) := by sorry
      exact islandSparsity
  obtain ⟨boundary, obstruction, sparse⟩ := pieces
  classical
  have floorHalf (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) : n ≤ 2*m*(n/m) := by
    have h := Nat.mod_add_div n m
    have ht := Nat.mod_lt n hm
    have hlo : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
    have hx := Nat.mul_le_mul_left m hlo
    rw [Nat.mul_one] at hx
    rw [mul_assoc]
    omega
  have dense (m n : ℕ) (hm : 1 ≤ m) (hn : 2*m ≤ n) :
      n^2 ≤ 8*m*(∑ j ∈ Finset.range n, j/m) := by
    have square (t : ℕ) : (∑ j ∈ Finset.range t, (2*j + 1)) = t^2 := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have eq : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hs : n^2 ≤ 4*m*(∑ j ∈ Finset.range n, j/m) + m*(2*m) := by
      rw [← square n, Finset.mul_sum,
        show m*(2*m) = (∑ j ∈ Finset.range n, if j < m then 2*m else 0) by
          rw [← Finset.sum_filter, eq, Finset.sum_const, Finset.card_range, smul_eq_mul]]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : j < m
      · rw [if_pos h]
        omega
      · rw [if_neg h, Nat.add_zero]
        have hx : 1 ≤ j/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using le_of_not_gt h)
        have hh := Nat.mul_le_mul_left m hx
        have e := Nat.mod_add_div j m
        have t := Nat.mod_lt j hm
        rw [Nat.mul_one] at hh
        rw [mul_assoc]
        omega
    have hh := Nat.mul_le_mul hn hn
    rw [← pow_two, ← pow_two] at hh
    nlinarith
  intro k ℓ
  induction ℓ with
  | zero =>
    exact ⟨max k 0, fun P hn => boundary k 0 P (Or.inr (by decide)) hn⟩
  | succ ℓ ih =>
    by_cases low : k ≤ 3 ∨ ℓ+1 ≤ 3
    · exact ⟨max k (ℓ+1), fun P hn => boundary k (ℓ+1) P low hn⟩
    obtain ⟨m₀, ih⟩ := ih
    let m := max 1 m₀
    have hm : 1 ≤ m := le_max_left _ _
    obtain ⟨n₀, hlarge⟩ := sparse k m (by omega) hm
    refine ⟨n₀, ?_⟩
    intro P hn
    by_cases hc : HasCollinear k P
    · exact Or.inl hc
    right
    by_contra bad
    have blocked : ∀ U : Finset (ℝ × ℝ),
        (U ⊆ P ∧ ∀ x ∈ P, x ∈ convexHull ℝ (U : Set (ℝ × ℝ)) → x ∈ U) →
        U.card = m → ∀ p ∈ P, p ∉ U → ∃ q ∈ U, ¬ Visible P p q := by
      intro U hu hcard p hp hpu
      by_contra all
      have hnc : ¬ HasCollinear k U := by
        rintro ⟨T, hT, ht, hl⟩
        exact hc ⟨T, hT.trans hu.1, ht, hl⟩
      have hgood : ∀ q ∈ U, Visible P p q :=
        fun q hq => Classical.byContradiction fun h => all ⟨q, hq, h⟩
      obtain ⟨T, ht, hsize, hcl⟩ :=
        (ih U (by rw [hcard]; exact le_max_right _ _)).resolve_left hnc
      apply bad
      refine ⟨insert p T, Finset.insert_subset hp (ht.trans hu.1),
        (Finset.card_insert_of_notMem (fun h => hpu (ht h))).trans (by rw [hsize]), ?_⟩
      rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨?_, ?_⟩
      · intro u hu' v hv' huv x hx hx'
        have xin : x ∈ convexHull ℝ (U : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ _).openSegment_subset (subset_convexHull ℝ _ (ht hu'))
            (subset_convexHull ℝ _ (ht hv')) hx'
        exact hcl hu' hv' huv x (hu.2 x hx xin) hx'
      · intro u hu' _
        have seen := hgood u (ht hu')
        refine ⟨seen, ?_⟩
        intro w hw
        rw [openSegment_symm]
        exact seen w hw
    obtain ⟨W, hw, hsize, deficit⟩ := hlarge P hn hc
    obtain ⟨t, b⟩ := obstruction P m hm blocked W hw
    rcases deficit with lowT | ⟨p, hp, hout, lowB⟩
    · exact lowT.not_ge ((dense m _ hm hsize).trans (Nat.mul_le_mul_left _ t))
    · exact lowB.not_ge ((floorHalf m W.card hm (by omega)).trans
        (Nat.mul_le_mul_left _ (b p hp hout)))
