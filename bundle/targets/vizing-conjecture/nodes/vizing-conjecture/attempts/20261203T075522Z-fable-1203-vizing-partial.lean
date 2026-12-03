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
import Defs.CombinatoricsSimpleGraphDomination

/-! Vizing's conjecture (1968) — imported from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/VizingConjecture.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open SimpleGraph

private theorem Opn.viz_dom_mono {α : Type} [Fintype α] [DecidableEq α] (G G' : SimpleGraph α) (h : G ≤ G') :
    G'.dominationNumber ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := SimpleGraph.exists_isNDominatingSet_dominationNumber G
  rw [← hcard]
  apply SimpleGraph.dominationNumber_le_of_isDominating
  intro v
  rcases hD v with hv | ⟨w, hw, hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨w, hw, h hadj⟩

private theorem Opn.viz_box_mono {α β : Type} (G G' : SimpleGraph α) (H H' : SimpleGraph β)
    (hG : G ≤ G') (hH : H ≤ H') : G.boxProd H ≤ G'.boxProd H' := by
  intro x y hxy
  rw [SimpleGraph.boxProd_adj] at hxy ⊢
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hG h1, h2⟩
  · exact Or.inr ⟨hH h1, h2⟩

private theorem Opn.viz_exists_max {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ∃ G' : SimpleGraph α, G ≤ G' ∧ G'.dominationNumber = G.dominationNumber ∧
      ∀ G'' : SimpleGraph α, G' < G'' → G''.dominationNumber < G'.dominationNumber := by
  classical
  let S : Set (SimpleGraph α) := {K | G ≤ K ∧ K.dominationNumber = G.dominationNumber}
  have hS : S.Finite := Set.toFinite S
  have hG : G ∈ S := ⟨le_refl G, rfl⟩
  obtain ⟨M, hGM, hM⟩ := hS.exists_le_maximal hG
  refine ⟨M, hGM, hM.prop.2, ?_⟩
  intro G'' hlt
  have hle : G''.dominationNumber ≤ M.dominationNumber := Opn.viz_dom_mono M G'' hlt.le
  rcases Nat.lt_or_ge G''.dominationNumber M.dominationNumber with h | h
  · exact h
  · exfalso
    have hmem : G'' ∈ S := ⟨le_trans hM.prop.1 hlt.le, by rw [← hM.prop.2]; exact le_antisymm hle h⟩
    exact absurd (hM.le_of_ge hmem hlt.le) (not_le_of_gt hlt)

private theorem Opn.viz_swap_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    (H.boxProd G).dominationNumber ≤ (G.boxProd H).dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := SimpleGraph.exists_isNDominatingSet_dominationNumber (G.boxProd H)
  rw [← hcard, ← Finset.card_map (Equiv.prodComm α β).toEmbedding (s := D)]
  apply SimpleGraph.dominationNumber_le_of_isDominating
  rintro ⟨b, a⟩
  rcases hD (a, b) with hv | ⟨⟨a', b'⟩, hw, hadj⟩
  · left
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨(a, b), Finset.mem_coe.mp hv, rfl⟩)
  · right
    refine ⟨(b', a'), Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨(a', b'), Finset.mem_coe.mp hw, rfl⟩), ?_⟩
    rw [SimpleGraph.boxProd_adj] at hadj ⊢
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩

theorem Opn.vizing_conjecture :
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (G : SimpleGraph α) (H : SimpleGraph β),
      G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  -- annex: 15b276a5855ebaafc32b665d1007de9266a1e203bb1d9ff9b48a6958bd52e025
  -- approach: one-sided weighted catching certificates on graphs that are edge-maximal for their domination number; what is left is the pairs in which neither factor has a certificate of value its domination number
  -- licence: CC-BY-4.0
  -- label: weighted catching certificate bound
  -- claim: $\Bigl(\sum_{T} w(T)\Bigr)\,\gamma(H) \le N\,\gamma(G \,\square\, H) \text{ whenever } \sum_{T \text{ caught by } B} w(T) \le N\,|B| \text{ for every } B \subseteq V(G)$
  -- Here B catches T when B meets T or every vertex of T has a neighbour in B. The weights w are
  -- natural numbers on the subsets of V(G) and N is a common denominator.
  have cert : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (G : SimpleGraph α) (H : SimpleGraph β) (w : Finset α → ℕ) (N : ℕ),
      (∀ (B : Finset α) (F : Finset (Finset α)),
        (∀ T ∈ F, (∃ t ∈ T, t ∈ B) ∨ ∀ t ∈ T, ∃ b ∈ B, G.Adj t b) →
        ∑ T ∈ F, w T ≤ N * B.card) →
      (∑ T : Finset α, w T) * H.dominationNumber ≤ N * (G □ H).dominationNumber :=
    no_implicit_lambda% sorry
  -- label: pairs with no catching certificate
  -- claim: $G \text{ has a certificate of value } \gamma(G), \text{ or } H \text{ has one of value } \gamma(H), \text{ or } \gamma(G)\,\gamma(H) \le \gamma(G \,\square\, H); \text{ for } G, H \text{ each edge-maximal for its domination number}$
  -- Edge-maximal: every graph on the same vertices with strictly more edges has a smaller
  -- domination number. A certificate of value gamma is weights w and a denominator N > 0 meeting
  -- the catching condition above with total weight at least N times gamma.
  have residual : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (G : SimpleGraph α) (H : SimpleGraph β),
      (∀ G' : SimpleGraph α, G < G' → G'.dominationNumber < G.dominationNumber) →
      (∀ H' : SimpleGraph β, H < H' → H'.dominationNumber < H.dominationNumber) →
      (∃ (w : Finset α → ℕ) (N : ℕ), 0 < N ∧
        (∀ (B : Finset α) (F : Finset (Finset α)),
          (∀ T ∈ F, (∃ t ∈ T, t ∈ B) ∨ ∀ t ∈ T, ∃ b ∈ B, G.Adj t b) →
          ∑ T ∈ F, w T ≤ N * B.card) ∧
        N * G.dominationNumber ≤ ∑ T : Finset α, w T) ∨
      (∃ (w : Finset β → ℕ) (N : ℕ), 0 < N ∧
        (∀ (B : Finset β) (F : Finset (Finset β)),
          (∀ T ∈ F, (∃ t ∈ T, t ∈ B) ∨ ∀ t ∈ T, ∃ b ∈ B, H.Adj t b) →
          ∑ T ∈ F, w T ≤ N * B.card) ∧
        N * H.dominationNumber ≤ ∑ T : Finset β, w T) ∨
      G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber :=
    no_implicit_lambda% sorry
  intro α β _ _ _ _ G H
  obtain ⟨G', hGG', hγG, hGmax⟩ := Opn.viz_exists_max G
  obtain ⟨H', hHH', hγH, hHmax⟩ := Opn.viz_exists_max H
  have key : G'.dominationNumber * H'.dominationNumber ≤ (G'.boxProd H').dominationNumber := by
    rcases residual G' H' hGmax hHmax with ⟨w, N, hN, hFR, hval⟩ | ⟨w, N, hN, hFR, hval⟩ | h
    · have h1 := cert G' H' w N hFR
      refine Nat.le_of_mul_le_mul_left ?_ hN
      calc N * (G'.dominationNumber * H'.dominationNumber)
          = (N * G'.dominationNumber) * H'.dominationNumber := by ring
        _ ≤ (∑ T : Finset α, w T) * H'.dominationNumber := Nat.mul_le_mul_right _ hval
        _ ≤ N * (G'.boxProd H').dominationNumber := h1
    · have h1 := cert H' G' w N hFR
      refine Nat.le_of_mul_le_mul_left ?_ hN
      calc N * (G'.dominationNumber * H'.dominationNumber)
          = (N * H'.dominationNumber) * G'.dominationNumber := by ring
        _ ≤ (∑ T : Finset β, w T) * G'.dominationNumber := Nat.mul_le_mul_right _ hval
        _ ≤ N * (H'.boxProd G').dominationNumber := h1
        _ ≤ N * (G'.boxProd H').dominationNumber := Nat.mul_le_mul_left _ (Opn.viz_swap_le G' H')
    · exact h
  calc G.dominationNumber * H.dominationNumber
      = G'.dominationNumber * H'.dominationNumber := by rw [hγG, hγH]
    _ ≤ (G'.boxProd H').dominationNumber := key
    _ ≤ (G.boxProd H).dominationNumber :=
        Opn.viz_dom_mono (G.boxProd H) (G'.boxProd H') (Opn.viz_box_mono G G' H H' hGG' hHH')
