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
  -- approach: Build Latin rank tables with opposite preferences. Each of three overlapping rank windows contains two smaller markets. Count their intersections, propagate a ratio inequality, and realize the lower bound on Fin. The universal upper bound remains open.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ j : ℕ, ∃ p : StableMarriage.Profile (2^j),
        irvingLeatherCount j ≤ StableMarriage.numStableMatchings p) ∧
      (∀ j : ℕ, ∀ p : StableMarriage.Profile (2^j),
        StableMarriage.numStableMatchings p ≤ irvingLeatherCount j) := by
    refine ⟨?_, ?_⟩
    ·
      -- label: Latin rank construction for the Irving-Leather lower bound
      -- claim: $\forall k\ge 0,\ \exists p\ \text{of size }2^k,\quad a_k\le |\mathrm{Stable}(p)|$
      have dyadicConstruction : ∀ j : ℕ, ∃ p : StableMarriage.Profile (2^j),
              irvingLeatherCount j ≤ StableMarriage.numStableMatchings p := by sorry
      exact dyadicConstruction
    ·
      -- label: Upper bound for all profiles of dyadic size
      -- claim: $\forall k\ge 0,\ \forall p\ \text{of size }2^k,\quad |\mathrm{Stable}(p)|\le a_k$
      have allProfilesUpper : ∀ j : ℕ, ∀ p : StableMarriage.Profile (2^j),
              StableMarriage.numStableMatchings p ≤ irvingLeatherCount j := by sorry
      exact allProfilesUpper
  obtain ⟨p,hp⟩ := pieces.1 k
  unfold maxStableMatchings
  exact le_antisymm (Finset.sup_le fun q _ => pieces.2 k q)
    (hp.trans (Finset.le_sup (f := StableMarriage.numStableMatchings) (Finset.mem_univ p)))
