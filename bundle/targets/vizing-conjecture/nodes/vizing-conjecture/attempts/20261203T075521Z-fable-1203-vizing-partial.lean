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

private theorem Opn.viz_rel_min {α : Type} [DecidableEq α] (G : SimpleGraph α) (S : Finset α) :
    ∃ X : Finset α, (∀ s ∈ S, s ∈ X ∨ ∃ x ∈ X, G.Adj s x) ∧
      ∀ Y : Finset α, (∀ s ∈ S, s ∈ Y ∨ ∃ x ∈ Y, G.Adj s x) → X.card ≤ Y.card := by
  classical
  have hex : ∃ m : ℕ, ∃ X : Finset α, (∀ s ∈ S, s ∈ X ∨ ∃ x ∈ X, G.Adj s x) ∧ X.card = m :=
    ⟨S.card, S, fun s hs => Or.inl hs, rfl⟩
  obtain ⟨X, hX, hXc⟩ := Nat.find_spec hex
  refine ⟨X, hX, fun Y hY => ?_⟩
  rw [hXc]
  exact Nat.find_min' hex ⟨Y, hY, rfl⟩

private theorem Opn.viz_rel_split {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (S₁ S₂ : Finset α) (D : Finset (α × β))
    (hfar : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, ∀ x : α,
      ¬ ((x = s₁ ∨ G.Adj s₁ x) ∧ (x = s₂ ∨ G.Adj s₂ x)))
    (hD : ∀ s ∈ S₁ ∪ S₂, ∀ b : β, (s, b) ∈ D ∨ ∃ p ∈ D, (G.boxProd H).Adj (s, b) p) :
    ∃ D₁ D₂ : Finset (α × β), D₁.card + D₂.card ≤ D.card ∧
      (∀ s ∈ S₁, ∀ b : β, (s, b) ∈ D₁ ∨ ∃ p ∈ D₁, (G.boxProd H).Adj (s, b) p) ∧
      (∀ s ∈ S₂, ∀ b : β, (s, b) ∈ D₂ ∨ ∃ p ∈ D₂, (G.boxProd H).Adj (s, b) p) := by
  classical
  have near : ∀ (T : Finset α), T ⊆ S₁ ∪ S₂ → ∀ s ∈ T, ∀ b : β,
      (s, b) ∈ D.filter (fun p => ∃ t ∈ T, p.1 = t ∨ G.Adj t p.1) ∨
      ∃ p ∈ D.filter (fun p => ∃ t ∈ T, p.1 = t ∨ G.Adj t p.1), (G.boxProd H).Adj (s, b) p := by
    intro T hT s hs b
    rcases hD s (hT hs) b with h | ⟨p, hp, hadj⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨h, s, hs, Or.inl rfl⟩)
    · refine Or.inr ⟨p, Finset.mem_filter.mpr ⟨hp, s, hs, ?_⟩, hadj⟩
      rw [SimpleGraph.boxProd_adj] at hadj
      rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inr h1
      · exact Or.inl h2.symm
  refine ⟨D.filter (fun p => ∃ t ∈ S₁, p.1 = t ∨ G.Adj t p.1),
    D.filter (fun p => ∃ t ∈ S₂, p.1 = t ∨ G.Adj t p.1), ?_,
    near S₁ Finset.subset_union_left, near S₂ Finset.subset_union_right⟩
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, t₁, ht₁, h₁⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, t₂, ht₂, h₂⟩ := Finset.mem_filter.mp hp2
    exact hfar t₁ ht₁ t₂ ht₂ p.1 ⟨h₁, h₂⟩

theorem Opn.vizing_conjecture :
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (G : SimpleGraph α) (H : SimpleGraph β),
      G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  -- annex: 15b276a5855ebaafc32b665d1007de9266a1e203bb1d9ff9b48a6958bd52e025
  -- approach: prove the relative statement (dominate only the cylinder over a vertex set S, with dominators from anywhere in G) by induction on S; S equal to all of G is the conjecture, and the relative statement is equivalent to the conjecture but, unlike it, passes to subsets of S
  -- licence: CC-BY-4.0
  -- label: target set inducing disjoint cliques
  -- claim: $|D| \ge \gamma_G(S)\,\gamma(H) \text{ for every } D \text{ dominating } S \times V(H) \text{ in } G \,\square\, H, \text{ when } G[S] \text{ is a disjoint union of cliques}$
  -- Here gamma_G(S) is the least number of vertices of G, taken anywhere in G, whose closed
  -- neighbourhoods cover S; the statement carries it as any k such that every such set has at least k
  -- vertices.
  have cluster : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (G : SimpleGraph α) (H : SimpleGraph β) (S : Finset α) (k : ℕ) (D : Finset (α × β)),
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c) →
      (∀ X : Finset α, (∀ s ∈ S, s ∈ X ∨ ∃ x ∈ X, G.Adj s x) → k ≤ X.card) →
      (∀ s ∈ S, ∀ b : β, (s, b) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (s, b) p) →
      k * H.dominationNumber ≤ D.card :=
    no_implicit_lambda% sorry
  -- label: target set needing at most two dominators
  -- claim: $|D| \ge k\,\gamma(H) \text{ for every } D \text{ dominating } S \times V(H) \text{ in } G \,\square\, H, \text{ when } k \le 2 \text{ and } k \le \gamma_G(S)$
  -- The case k = 2 says: if no single vertex of G dominates S, a set dominating the cylinder over S
  -- has at least twice the domination number of H.
  have small : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (G : SimpleGraph α) (H : SimpleGraph β) (S : Finset α) (k : ℕ) (D : Finset (α × β)),
      k ≤ 2 →
      (∀ X : Finset α, (∀ s ∈ S, s ∈ X ∨ ∃ x ∈ X, G.Adj s x) → k ≤ X.card) →
      (∀ s ∈ S, ∀ b : β, (s, b) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (s, b) p) →
      k * H.dominationNumber ≤ D.card :=
    no_implicit_lambda% sorry
  -- label: critical connected target sets
  -- claim: $|D| \ge \gamma_G(S)\,\gamma(H) \text{ for every } D \text{ dominating } S \times V(H) \text{ in } G \,\square\, H, \text{ when } \gamma_G(S) \ge 3,\ \gamma_G(S \setminus \{s\}) < \gamma_G(S) \text{ for every } s \in S,\ G[S] \text{ has an induced path on three vertices, and } S \text{ is connected at distance at most } 2 \text{ in } G$
  -- The hypotheses say that S is critical for gamma_G, is not a disjoint union of cliques, and has no
  -- partition into two nonempty parts such that no vertex of G lies in the closed neighbourhoods of both.
  have core : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (G : SimpleGraph α) (H : SimpleGraph β) (S : Finset α) (k : ℕ) (D : Finset (α × β)),
      3 ≤ k →
      (∀ X : Finset α, (∀ s ∈ S, s ∈ X ∨ ∃ x ∈ X, G.Adj s x) → k ≤ X.card) →
      (∀ s ∈ S, ∃ X : Finset α, (∀ t ∈ S.erase s, t ∈ X ∨ ∃ x ∈ X, G.Adj t x) ∧ X.card < k) →
      (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c) →
      (∀ S₁ S₂ : Finset α, S₁.Nonempty → S₂.Nonempty → S₁ ∪ S₂ = S → Disjoint S₁ S₂ →
        ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ x : α, (x = s₁ ∨ G.Adj s₁ x) ∧ (x = s₂ ∨ G.Adj s₂ x)) →
      (∀ s ∈ S, ∀ b : β, (s, b) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (s, b) p) →
      k * H.dominationNumber ≤ D.card :=
    no_implicit_lambda% sorry
  intro α β _ _ _ _ G H
  have main : ∀ (n : ℕ) (S : Finset α), S.card = n → ∀ (k : ℕ) (D : Finset (α × β)),
      (∀ X : Finset α, (∀ s ∈ S, s ∈ X ∨ ∃ x ∈ X, G.Adj s x) → k ≤ X.card) →
      (∀ s ∈ S, ∀ b : β, (s, b) ∈ D ∨ ∃ p ∈ D, (G.boxProd H).Adj (s, b) p) →
      k * H.dominationNumber ≤ D.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hSn k D hLB hCyl
      by_cases hk : k ≤ 2
      · exact small G H S k D hk hLB hCyl
      by_cases hcl : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c
      · exact cluster G H S k D hcl hLB hCyl
      by_cases hns : ∀ S₁ S₂ : Finset α, S₁.Nonempty → S₂.Nonempty → S₁ ∪ S₂ = S → Disjoint S₁ S₂ →
          ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ x : α, (x = s₁ ∨ G.Adj s₁ x) ∧ (x = s₂ ∨ G.Adj s₂ x)
      · by_cases hcrit : ∀ s ∈ S, ∃ X : Finset α,
            (∀ t ∈ S.erase s, t ∈ X ∨ ∃ x ∈ X, G.Adj t x) ∧ X.card < k
        · have hP3 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c := by
            by_contra hno
            apply hcl
            intro a ha b hb c hc hab hbc hac
            by_contra hnac
            exact hno ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hnac⟩
          exact core G H S k D (by omega) hLB hcrit hP3 hns hCyl
        · -- some vertex of S can be dropped without lowering the bound: induct
          have hex : ∃ s ∈ S, ∀ X : Finset α,
              (∀ t ∈ S.erase s, t ∈ X ∨ ∃ x ∈ X, G.Adj t x) → k ≤ X.card := by
            by_contra hno
            apply hcrit
            intro s hs
            by_contra hnox
            apply hno
            refine ⟨s, hs, fun X hX => ?_⟩
            by_contra hlt
            exact hnox ⟨X, hX, by omega⟩
          obtain ⟨s, hs, hLB'⟩ := hex
          have hlt : (S.erase s).card < n := by
            rw [← hSn]; exact Finset.card_erase_lt_of_mem hs
          exact ih _ hlt (S.erase s) rfl k D hLB'
            (fun t ht b => hCyl t (Finset.mem_of_mem_erase ht) b)
      · -- S splits into two parts at distance at least three: add the two bounds
        have hsp : ∃ S₁ S₂ : Finset α, S₁.Nonempty ∧ S₂.Nonempty ∧ S₁ ∪ S₂ = S ∧ Disjoint S₁ S₂ ∧
            ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, ∀ x : α,
              ¬ ((x = s₁ ∨ G.Adj s₁ x) ∧ (x = s₂ ∨ G.Adj s₂ x)) := by
          by_contra hno
          apply hns
          intro S₁ S₂ h1 h2 hU hdisj
          by_contra hnone
          apply hno
          refine ⟨S₁, S₂, h1, h2, hU, hdisj, fun s₁ hs₁ s₂ hs₂ x hx => ?_⟩
          exact hnone ⟨s₁, hs₁, s₂, hs₂, x, hx⟩
        obtain ⟨S₁, S₂, h1, h2, hU, hdisj, hfar⟩ := hsp
        obtain ⟨D₁, D₂, hcard, hC1, hC2⟩ :=
          Opn.viz_rel_split G H S₁ S₂ D hfar (by rw [hU]; exact hCyl)
        obtain ⟨X₁, hX₁, hmin₁⟩ := Opn.viz_rel_min G S₁
        obtain ⟨X₂, hX₂, hmin₂⟩ := Opn.viz_rel_min G S₂
        have hcardS : S₁.card + S₂.card = n := by
          rw [← hSn, ← hU, Finset.card_union_of_disjoint hdisj]
        have hlt₁ : S₁.card < n := by
          have := Finset.card_pos.mpr h2; omega
        have hlt₂ : S₂.card < n := by
          have := Finset.card_pos.mpr h1; omega
        have hb₁ := ih _ hlt₁ S₁ rfl X₁.card D₁ hmin₁ hC1
        have hb₂ := ih _ hlt₂ S₂ rfl X₂.card D₂ hmin₂ hC2
        have hk12 : k ≤ X₁.card + X₂.card := by
          refine le_trans (hLB (X₁ ∪ X₂) ?_) (Finset.card_union_le _ _)
          intro s hs
          rw [← hU] at hs
          rcases Finset.mem_union.mp hs with h | h
          · rcases hX₁ s h with h' | ⟨x, hx, hadj⟩
            · exact Or.inl (Finset.mem_union_left _ h')
            · exact Or.inr ⟨x, Finset.mem_union_left _ hx, hadj⟩
          · rcases hX₂ s h with h' | ⟨x, hx, hadj⟩
            · exact Or.inl (Finset.mem_union_right _ h')
            · exact Or.inr ⟨x, Finset.mem_union_right _ hx, hadj⟩
        calc k * H.dominationNumber
            ≤ (X₁.card + X₂.card) * H.dominationNumber := Nat.mul_le_mul_right _ hk12
          _ = X₁.card * H.dominationNumber + X₂.card * H.dominationNumber := by ring
          _ ≤ D₁.card + D₂.card := Nat.add_le_add hb₁ hb₂
          _ ≤ D.card := hcard
  obtain ⟨D, hD, hcard⟩ := SimpleGraph.exists_isNDominatingSet_dominationNumber (G.boxProd H)
  rw [← hcard]
  refine main _ Finset.univ rfl G.dominationNumber D ?_ ?_
  · intro X hX
    apply SimpleGraph.dominationNumber_le_of_isDominating
    intro v
    rcases hX v (Finset.mem_univ v) with h | ⟨x, hx, hadj⟩
    · exact Or.inl (Finset.mem_coe.mpr h)
    · exact Or.inr ⟨x, Finset.mem_coe.mpr hx, hadj⟩
  · intro s _ b
    rcases hD (s, b) with h | ⟨p, hp, hadj⟩
    · exact Or.inl (Finset.mem_coe.mp h)
    · exact Or.inr ⟨p, Finset.mem_coe.mp hp, hadj⟩
