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
import Defs.AlgebraWeylAlgebra
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsAdditiveVCDim
import Defs.CombinatoricsSetFamilyVCDim
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.CombinatoricsStableMarriage
import Defs.CombinatoricsStableMarriageUnbalanced
import Defs.DataSetDensity
import Defs.DataSetInterval
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local
import Defs.OrderIntervalFinsetBasic
import Defs.OrderIntervalFinsetNat

/-! The Irving–Leather conjecture on stable matchings — imported from google-deepmind/formal-conjectures (FormalConjectures/Paper/IrvingLeatherStableMatchings.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter
open scoped Topology
open IrvingLeather

theorem Opn.irving_leather_pow_two (k : ℕ) :
    maxStableMatchings (2 ^ k) = irvingLeatherCount k := by
  -- approach: Double an opposite-rank Latin table. A low-quarter match forces all matches into the lower half. Exchange the sides for the upper half. Three overlapping windows now exhaust the stable set and give the exact recurrence. Only the universal upper bound remains.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∃ p : StableMarriage.Profile (2^k),
        StableMarriage.numStableMatchings p = irvingLeatherCount k) ∧
      (∀ p : StableMarriage.Profile (2^k),
        StableMarriage.numStableMatchings p ≤ irvingLeatherCount k) := by
    refine ⟨?_, ?_⟩
    ·
      -- label: Exact realization of the Irving-Leather recurrence
      -- claim: $\forall k\ge 0,\ \exists p\ \text{of size }2^k,\quad |\mathrm{Stable}(p)|=a_k$
      have dyadicConstruction : ∃ p : StableMarriage.Profile (2^k),
              StableMarriage.numStableMatchings p = irvingLeatherCount k := by sorry
      exact dyadicConstruction
    ·
      -- label: Upper bound for all profiles of dyadic size
      -- claim: $\forall k\ge 0,\ \forall p\ \text{of size }2^k,\quad |\mathrm{Stable}(p)|\le a_k$
      have allProfilesUpper : ∀ p : StableMarriage.Profile (2^k),
              StableMarriage.numStableMatchings p ≤ irvingLeatherCount k := by sorry
      exact allProfilesUpper
  obtain ⟨p,hp⟩ := pieces.1
  unfold maxStableMatchings
  exact le_antisymm (Finset.sup_le fun q _ => pieces.2 q)
    (le_trans hp.ge (Finset.le_sup (f := StableMarriage.numStableMatchings) (Finset.mem_univ p)))
