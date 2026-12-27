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
import Defs.CombinatoricsHypergraphBasic
import Defs.CombinatoricsHypergraphFinite
import Defs.CombinatoricsHypergraphUniform
import Defs.CombinatoricsSetFamilyPropertyB
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local
import Defs.TopologyCardinalInvariants
import Defs.TopologyDiscrete
import Defs.TopologyHomogeneous

/-! Conjectures around homogeneous topological spaces — imported from google-deepmind/formal-conjectures (FormalConjectures/Paper/Homogenous.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open TopologicalSpace Topology Filter Set
open scoped Cardinal
open Homogeneous

theorem Opn.monolithicSpace_exists_nhds_generated_countable :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      Nonempty X → MonolithicSpace X → ∃ x : X, (𝓝 x).IsCountablyGenerated := by
  -- approach: Seek a closed G-delta of countable tightness. A chain argument for the countable case of Arhangelskii's theorem (Carlson, arXiv:2007.14326, Thm 5.2) gives a smaller G-delta in a countable closure. A network there yields countable character at every point of the smaller set.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ (X : Type) (_ : TopologicalSpace X) (D G : Set X) (x : X),
        T2Space X → CompactSpace X → MonolithicSpace X → D.Countable →
        IsGδ G → G ⊆ closure D → x ∈ G → (𝓝 x).IsCountablyGenerated) ∧
      (∀ (X : Type) (_ : TopologicalSpace X) (F : Set X),
        T2Space X → CompactSpace X → F.Nonempty → IsClosed F → IsGδ F →
        (∀ S : Set X, S ⊆ F → ∀ x ∈ F, x ∈ closure S →
          ∃ T : Set X, T ⊆ S ∧ T.Countable ∧ x ∈ closure T) →
        ∃ D G : Set X, D.Countable ∧ D ⊆ F ∧ G.Nonempty ∧ IsClosed G ∧
          IsGδ G ∧ G ⊆ F ∧ G ⊆ closure D) ∧
      (∀ (X : Type) (_ : TopologicalSpace X),
        T2Space X → CompactSpace X → Nonempty X → MonolithicSpace X →
        ∃ F : Set X, F.Nonempty ∧ IsClosed F ∧ IsGδ F ∧
        (∀ S : Set X, S ⊆ F → ∀ x ∈ F, x ∈ closure S →
          ∃ T : Set X, T ⊆ S ∧ T.Countable ∧ x ∈ closure T)) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: Ambient countable character from a countable closure
      -- claim: $X\ \text{compact Hausdorff monolithic},\ |D|\le\aleph_0,\ G\in G_\delta(X),\ x\in G\subseteq\overline D\ \Longrightarrow\ \chi(x,X)\le\aleph_0$
      have networkCharacter : ∀ (X : Type) (_ : TopologicalSpace X) (D G : Set X) (x : X),
              T2Space X → CompactSpace X → MonolithicSpace X → D.Countable →
              IsGδ G → G ⊆ closure D → x ∈ G → (𝓝 x).IsCountablyGenerated := by sorry
      exact networkCharacter
    ·
      -- label: A subseparable closed G-delta under countable tightness
      -- claim: $X\ \text{compact Hausdorff},\ \varnothing\ne F\in G_\delta(X),\ F=\overline F,\ t(F)\le\aleph_0\ \Longrightarrow\ \exists D\in[F]^{\le\aleph_0},\ \exists G\in G_\delta(X),\ \varnothing\ne G=\overline G\subseteq F\cap\overline D$
      have tightCore : ∀ (X : Type) (_ : TopologicalSpace X) (F : Set X),
              T2Space X → CompactSpace X → F.Nonempty → IsClosed F → IsGδ F →
              (∀ S : Set X, S ⊆ F → ∀ x ∈ F, x ∈ closure S →
                ∃ T : Set X, T ⊆ S ∧ T.Countable ∧ x ∈ closure T) →
              ∃ D G : Set X, D.Countable ∧ D ⊆ F ∧ G.Nonempty ∧ IsClosed G ∧
                IsGδ G ∧ G ⊆ F ∧ G ⊆ closure D := by sorry
      exact tightCore
    ·
      -- label: A nonempty closed G-delta with countable tightness
      -- claim: $\varnothing\ne X\ \text{compact Hausdorff monolithic}\ \Longrightarrow\ \exists F\in G_\delta(X),\ \varnothing\ne F=\overline F,\ t(F)\le\aleph_0$
      have tightPiece : ∀ (X : Type) (_ : TopologicalSpace X),
              T2Space X → CompactSpace X → Nonempty X → MonolithicSpace X →
              ∃ F : Set X, F.Nonempty ∧ IsClosed F ∧ IsGδ F ∧
              (∀ S : Set X, S ⊆ F → ∀ x ∈ F, x ∈ closure S →
                ∃ T : Set X, T ⊆ S ∧ T.Countable ∧ x ∈ closure T) := by sorry
      exact tightPiece
  intro X t haus compact ne mono
  obtain ⟨character, core, piece⟩ := pieces
  obtain ⟨F, nf, cf, gf, tight⟩ := piece X t haus compact ne mono
  obtain ⟨D, G, dc, _, ⟨x, xg⟩, _, gg, _, gd⟩ := core X t F haus compact nf cf gf tight
  exact ⟨x, character X t D G x haus compact mono dc gg gd xg⟩
