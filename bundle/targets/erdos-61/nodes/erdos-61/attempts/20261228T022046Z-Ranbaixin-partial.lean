/-
Copyright 2025 The Formal Conjectures Authors.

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

/-! Erdős problem 61: The Erdős–Hajnal Conjecture states that there is a constant $c(H) > 0$ for each $H$ such that we can take $f(n) = n^{c(H)}$ in the above formulation. — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/61.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter
open SimpleGraph
open Real
open Erdos61

theorem Opn.erdos_61 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) := by
  -- approach: Use substitution (Alon, Pach and Solymosi 2001, Thm 1.1). Count transversals to force a large fibre for an induced copy of the quotient. Induct on pattern size and transfer an integral threshold to a real exponent. The prime case is open. Codex (GPT-6) assisted.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ (U V : Type) [Fintype U] [Fintype V] (H : SimpleGraph U) (G : SimpleGraph V)
    (M : Set U) (r : U) (m q : ℕ),
    r ∈ M → 0 < m → 0 < q →
    (∀ x, x ∉ M → ∀ y ∈ M, H.Adj x y ↔ H.Adj x r) →
    m ^ (Nat.card {x : U // x ∉ M ∨ x = r} + 1) * q ≤ Fintype.card V →
    (∀ a : Fin m ↪ V, ∃ f : {x : U // x ∉ M ∨ x = r} ↪ Fin m, ∀ x y,
      H.Adj x.val y.val ↔ G.Adj (a (f x)) (a (f y))) →
    (∀ a : Fin q ↪ V, ∃ f : ↥M ↪ Fin q, ∀ x y,
      H.Adj x.val y.val ↔ G.Adj (a (f x)) (a (f y))) →
    ∃ f : U ↪ V, ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) ∧
      (∀ (U : Type) [Fintype U] (H : SimpleGraph U),
    (¬ ∃ (M : Set U) (r y z : U), r ∈ M ∧ y ∈ M ∧ y ≠ r ∧ z ∉ M ∧
      ∀ x, x ∉ M → ∀ a ∈ M, H.Adj x a ↔ H.Adj x r) →
    ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
      2 ≤ t → t ^ d ≤ Fintype.card V →
      (∀ (k : ℕ) (u : Fin k ↪ V),
            ((∀ i j, i ≠ j → G.Adj (u i) (u j)) ∨
              (∀ i j, i ≠ j → ¬ G.Adj (u i) (u j))) → k ≤ t) →
      ∃ f : U ↪ V, ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) := by
    refine ⟨?_, ?_⟩
    ·
      -- label: Forcing substitution from two finite embedding thresholds
      -- claim: $M\text{ a module of }H,\ r\in M,\ m,q>0,\ A=(V(H)\setminus M)\cup\{r\},\ |G|\ge m^{|A|+1}q,\ \forall S\in\binom{V(G)}m\ H[A]\le_{\rm ind}G[S],\ \forall T\in\binom{V(G)}q\ H[M]\le_{\rm ind}G[T]\ \Longrightarrow H\le_{\rm ind}G$
      have moduleExtension : ∀ (U V : Type) [Fintype U] [Fintype V] (H : SimpleGraph U) (G : SimpleGraph V)
          (M : Set U) (r : U) (m q : ℕ),
          r ∈ M → 0 < m → 0 < q →
          (∀ x, x ∉ M → ∀ y ∈ M, H.Adj x y ↔ H.Adj x r) →
          m ^ (Nat.card {x : U // x ∉ M ∨ x = r} + 1) * q ≤ Fintype.card V →
          (∀ a : Fin m ↪ V, ∃ f : {x : U // x ∉ M ∨ x = r} ↪ Fin m, ∀ x y,
            H.Adj x.val y.val ↔ G.Adj (a (f x)) (a (f y))) →
          (∀ a : Fin q ↪ V, ∃ f : ↥M ↪ Fin q, ∀ x y,
            H.Adj x.val y.val ↔ G.Adj (a (f x)) (a (f y))) →
          ∃ f : U ↪ V, ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y) := by sorry
      exact moduleExtension
    ·
      -- label: Polynomial thresholds for prime patterns
      -- claim: $\forall H\text{ with no proper module of size }\ge 2,\ \exists d\in\mathbb N,\ \forall G,\ \forall t\ge 2,\ |G|\ge t^d,\ \max(\alpha(G),\omega(G))\le t\ \Longrightarrow H\le_{\rm ind}G$
      have primePatterns : ∀ (U : Type) [Fintype U] (H : SimpleGraph U),
          (¬ ∃ (M : Set U) (r y z : U), r ∈ M ∧ y ∈ M ∧ y ≠ r ∧ z ∉ M ∧
            ∀ x, x ∉ M → ∀ a ∈ M, H.Adj x a ↔ H.Adj x r) →
          ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
            2 ≤ t → t ^ d ≤ Fintype.card V →
            (∀ (k : ℕ) (u : Fin k ↪ V),
                  ((∀ i j, i ≠ j → G.Adj (u i) (u j)) ∨
                    (∀ i j, i ≠ j → ¬ G.Adj (u i) (u j))) → k ≤ t) →
            ∃ f : U ↪ V, ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y) := by sorry
      exact primePatterns
  classical
  obtain ⟨sub, prime⟩ := pieces
  let Good := fun {U : Type} (H : SimpleGraph U) =>
    ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
      2 ≤ t → t ^ d ≤ Fintype.card V →
      (∀ (k : ℕ) (u : Fin k ↪ V),
            ((∀ i j, i ≠ j → G.Adj (u i) (u j)) ∨
              (∀ i j, i ≠ j → ¬ G.Adj (u i) (u j))) → k ≤ t) →
      ∃ f : U ↪ V, ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)
  have reduce : ∀ s : ℕ, ∀ (U : Type) [Fintype U] (H : SimpleGraph U),
      Fintype.card U = s → Good H := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro U inst H hn
      by_cases hp : ¬ ∃ (M : Set U) (r y z : U), r ∈ M ∧ y ∈ M ∧ y ≠ r ∧ z ∉ M ∧
          ∀ x, x ∉ M → ∀ a ∈ M, H.Adj x a ↔ H.Adj x r
      · exact prime U H hp
      obtain ⟨M,r,y,z,hr,hy,ne,hz,hm⟩ := not_not.mp hp
      let A := {x : U // x ∉ M ∨ x = r}
      have ha : Fintype.card A < s := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := y) (p := fun x : U => x ∉ M ∨ x = r)
          (by simp [hy, ne])
      have hb : Fintype.card ↥M < s := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := z) (p := fun x : U => x ∈ M) hz
      obtain ⟨d, hd⟩ := ih _ ha A (H.comap Subtype.val) rfl
      obtain ⟨e, he⟩ := ih _ hb ↥M (H.comap Subtype.val) rfl
      refine ⟨d * (Nat.card A + 1) + e, ?_⟩
      intro V instV G t ht hcard small
      have htp : 0 < t := by omega
      have rest : ∀ (l : ℕ) (a : Fin l ↪ V) (k : ℕ) (u : Fin k ↪ Fin l),
          ((∀ i j, i ≠ j → (G.comap a).Adj (u i) (u j)) ∨
            (∀ i j, i ≠ j → ¬ (G.comap a).Adj (u i) (u j))) → k ≤ t :=
        fun _ a k u => small k (u.trans a)
      apply sub U V H G M r (t ^ d) (t ^ e) hr (pow_pos htp _) (pow_pos htp _) hm
      · rw [pow_add, pow_mul] at hcard
        exact hcard
      · exact fun a => hd _ (G.comap a) t ht (by simp) (rest _ a)
      · exact fun a => he _ (G.comap a) t ht (by simp) (rest _ a)
  intro α _ _ H
  let U := Fin (Fintype.card α)
  let e : α ≃ U := Fintype.equivFin α
  obtain ⟨d,hd⟩ := reduce _ U (H.comap e.symm) rfl
  have hpos : 0 < ((d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨((d + 1 : ℕ) : ℝ)⁻¹, inv_pos.mpr hpos, ?_⟩
  filter_upwards [eventually_gt_atTop ((2 : ℕ) ^ (d+1))] with n hn
  intro G hfree
  by_contra! hbad
  let t := max 2 (max G.indepNum G.cliqueNum)
  have ht : 2 ≤ t := le_max_left _ _
  have hlt : (t : ℝ) < (n : ℝ) ^ (((d + 1 : ℕ) : ℝ)⁻¹) := by
    have h2 : (2 : ℝ) < (n : ℝ) ^ (((d + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Real.lt_rpow_inv_iff_of_pos (by norm_num) (by positivity) hpos, Real.rpow_natCast]
      exact_mod_cast hn
    simpa only [t, Nat.cast_max, Nat.cast_ofNat] using max_lt h2 (max_lt hbad.1 hbad.2)
  rw [Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) hpos, Real.rpow_natCast] at hlt
  have ht' : t ^ (d+1) < n := by exact_mod_cast hlt
  have hb : t ^ d ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)) ht'.le
  have small : ∀ (k : ℕ) (u : Fin k ↪ Fin n),
      ((∀ i j, i ≠ j → G.Adj (u i) (u j)) ∨
        (∀ i j, i ≠ j → ¬ G.Adj (u i) (u j))) → k ≤ t := by
    intro k u hu
    let S := Finset.univ.map u
    have hs : S.card = k := by simp [S]
    rcases hu with hc|hi
    · have hc' : G.IsClique (S : Set (Fin n)) := by
        intro x hx y hy hxy
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
        exact hc i j (fun h => hxy (congrArg u h))
      have bound : S.card ≤ G.cliqueNum := SimpleGraph.IsClique.card_le_cliqueNum (tc := hc')
      rw [← hs]
      exact le_trans bound ((le_max_right _ _).trans (le_max_right _ _))
    · have hi' : G.IsIndepSet (S : Set (Fin n)) := by
        intro x hx y hy hxy
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
        exact hi i j (fun h => hxy (congrArg u h))
      have bound : S.card ≤ G.indepNum := SimpleGraph.IsIndepSet.card_le_indepNum hi'
      rw [← hs]
      exact le_trans bound ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨f,hf⟩ := hd _ G t ht hb small
  apply hfree
  refine ⟨e.toEmbedding.trans f, SimpleGraph.ext ?_⟩
  funext x y
  apply propext
  change H.Adj x y ↔ G.Adj (f (e x)) (f (e y))
  simpa only [SimpleGraph.comap_adj, Equiv.symm_apply_apply] using hf (e x) (e y)
