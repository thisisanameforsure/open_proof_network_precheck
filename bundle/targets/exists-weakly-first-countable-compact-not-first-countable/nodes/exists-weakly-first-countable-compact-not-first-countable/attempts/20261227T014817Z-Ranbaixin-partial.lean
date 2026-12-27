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
import Defs.NumberTheoryPrimitive

/-! Conjectures about Weakly First Countable spaces — imported from google-deepmind/formal-conjectures (FormalConjectures/Paper/WeaklyFirstCountable.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open TopologicalSpace Topology Filter
open scoped Cardinal
open WeaklyFirstCountable

theorem Opn.existsWeaklyFirstCountableCompactNotFirstCountable :
    ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
        ¬ FirstCountableTopology X := by
  -- approach: Look for a two-stage sequential closure obstruction. In a Hausdorff space a weak base detects sequence convergence. Idempotence of sequential closure then forces the weak base to be a genuine base.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ (X : Type) (_ : TopologicalSpace X) (V : X → ℕ → Set X), T2Space X →
        (∀ x, Antitone (V x) ∧ ∀ k, x ∈ V x k) →
        (∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k, V x k ⊆ O) →
        ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) ↔
          ∀ k, ∀ᶠ n in atTop, u n ∈ V x k) ∧
      (∀ (X : Type) (_ : TopologicalSpace X) (V : X → ℕ → Set X),
        (∀ x, Antitone (V x) ∧ ∀ k, x ∈ V x k) →
        (∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k, V x k ⊆ O) →
        (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) ↔
          ∀ k, ∀ᶠ n in atTop, u n ∈ V x k) →
        (FirstCountableTopology X ↔ ∀ S : Set X, seqClosure (seqClosure S) ⊆ seqClosure S)) ∧
      (∃ (X : Type) (_ : TopologicalSpace X), WeaklyFirstCountableTopology X ∧
          CompactSpace X ∧ T2Space X ∧ ∃ (S : Set X) (x : X), x ∈ seqClosure (seqClosure S) ∧ x ∉ seqClosure S) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: A Hausdorff weak base detects sequence convergence
      -- claim: $X\text{ Hausdorff}, V\text{ decreasing weak base}\implies(u_n\to x\iff\forall k,\ \forall^\infty n,\ u_n\in V_k(x))$
      have weakConvergence : ∀ (X : Type) (_ : TopologicalSpace X) (V : X → ℕ → Set X), T2Space X →
              (∀ x, Antitone (V x) ∧ ∀ k, x ∈ V x k) →
              (∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k, V x k ⊆ O) →
              ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) ↔
                ∀ k, ∀ᶠ n in atTop, u n ∈ V x k := by sorry
      exact weakConvergence
    ·
      -- label: Detecting first countability by two sequential closures
      -- claim: $V\text{ a sequence-detecting weak base}\implies(X\text{ first countable}\iff\forall S,\ \operatorname{scl}^2 S\subseteq\operatorname{scl} S)$
      have twoStageTest : ∀ (X : Type) (_ : TopologicalSpace X) (V : X → ℕ → Set X),
              (∀ x, Antitone (V x) ∧ ∀ k, x ∈ V x k) →
              (∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k, V x k ⊆ O) →
              (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) ↔
                ∀ k, ∀ᶠ n in atTop, u n ∈ V x k) →
              (FirstCountableTopology X ↔ ∀ S : Set X, seqClosure (seqClosure S) ⊆ seqClosure S) := by sorry
      exact twoStageTest
    ·
      -- label: A compact weak base with a second-stage sequence limit
      -- claim: $\exists X\text{ compact Hausdorff weakly first countable},\ \exists S,\ \exists x\in\operatorname{scl}^2 S\setminus\operatorname{scl} S$
      have compactObstruction : ∃ (X : Type) (_ : TopologicalSpace X), WeaklyFirstCountableTopology X ∧
                CompactSpace X ∧ T2Space X ∧ ∃ (S : Set X) (x : X), x ∈ seqClosure (seqClosure S) ∧ x ∉ seqClosure S := by sorry
      exact compactObstruction
  obtain ⟨seqTest, criterion, X, τ, weak, compact, haus, S, x, hx, hno⟩ := pieces
  obtain ⟨V,hv,op⟩ := weak.nhds_countable_weak_basis
  refine ⟨X, τ, weak, compact, haus, ?_⟩
  intro first
  exact hno (((criterion X τ V hv op (seqTest X τ V haus hv op)).mp first) S hx)
