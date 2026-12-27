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
import Defs.AlgebraOrderGroupPointwiseInterval
import Defs.CombinatoricsAdditiveVCDim
import Defs.CombinatoricsSetFamilyVCDim
import Defs.DataSetDensity
import Defs.DataSetInterval
import Defs.Local
import Defs.OrderIntervalFinsetBasic
import Defs.OrderIntervalFinsetNat

/-! Toronto spaces — imported from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/Toronto.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Cardinal
open Toronto

theorem Opn.of_t2_of_torontoSpace (X : Type*) [TopologicalSpace X] [T2Space X] [TorontoSpace X] :
    DiscreteTopology X := by
  -- approach: Follow Brian, The Toronto problem, Theorem 2.4 and Proposition 2.6 (doi:10.1016/j.topol.2013.11.009). Obtain density directly via the closure of the isolated set, count full subspaces by continuous restrictions there, and leave the equal-powers case without cardinal arithmetic assumptions.
  -- licence: CDLA-Permissive-2.0
  have pieces : (Dense {x : X | IsOpen ({x} : Set X)} ∧
        (#{x : X | IsOpen ({x} : Set X)} = #X → DiscreteTopology X)) ∧
      (∀ I : Set X, (∀ x, x ∈ I ↔ IsOpen ({x} : Set X)) → Dense I →
        (2 : Cardinal) ^ (#I) = (2 : Cardinal) ^ (#X)) ∧
      (∀ I : Set X, (∀ x, x ∈ I ↔ IsOpen ({x} : Set X)) → Dense I →
        (2 : Cardinal) ^ (#I) = (2 : Cardinal) ^ (#X) → #I = #X) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: Isolated points are dense and control discreteness
      -- claim: $I=\{x\in X:\{x\}\text{ open}\}\Longrightarrow\overline I=X\ \land\ (|I|=|X|\Longrightarrow X\text{ discrete})$
      have isolatedDensity : Dense {x : X | IsOpen ({x} : Set X)} ∧
              (#{x : X | IsOpen ({x} : Set X)} = #X → DiscreteTopology X) := by sorry
      exact isolatedDensity
    ·
      -- label: Counting full copies from restrictions to isolated points
      -- claim: $I=\{x\in X:\{x\}\text{ open}\},\ \overline I=X\Longrightarrow 2^{|I|}=2^{|X|}$
      have isolatedPowers : ∀ I : Set X, (∀ x, x ∈ I ↔ IsOpen ({x} : Set X)) → Dense I →
              (2 : Cardinal) ^ (#I) = (2 : Cardinal) ^ (#X) := by sorry
      exact isolatedPowers
    ·
      -- label: The isolated layer when both powers agree
      -- claim: $I=\{x\in X:\{x\}\text{ open}\},\ \overline I=X,\ 2^{|I|}=2^{|X|}\Longrightarrow |I|=|X|$
      have equalPowersCase : ∀ I : Set X, (∀ x, x ∈ I ↔ IsOpen ({x} : Set X)) → Dense I →
              (2 : Cardinal) ^ (#I) = (2 : Cardinal) ^ (#X) → #I = #X := by sorry
      exact equalPowersCase
  let I : Set X := {x | IsOpen ({x} : Set X)}
  have hI : ∀ x, x ∈ I ↔ IsOpen ({x} : Set X) := fun _ => Iff.rfl
  obtain ⟨⟨dense, discreteness⟩, powers, finalCase⟩ := pieces
  exact discreteness (finalCase I hI dense (powers I hI dense))
