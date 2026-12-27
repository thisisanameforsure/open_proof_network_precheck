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

theorem Opn.irving_leather_growth_rate :
    ∃ c : ℝ,
      Tendsto (fun n : ℕ ↦ Real.rpow (maxStableMatchings (n + 1) : ℝ)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 c) ∧
      Tendsto (fun k : ℕ ↦ Real.rpow (irvingLeatherCount k : ℝ)
        (1 / (2 : ℝ) ^ k)) atTop (𝓝 c) := by
  -- approach: Sandwich the dyadic growth constant using the recurrence. Transfer the two root limits by finite integer comparisons, using whole copies of a dyadic block and bounding the lost remainder.
  -- licence: CDLA-Permissive-2.0
  have pieces : ((∀ k : ℕ, 1 ≤ irvingLeatherCount k) ∧
        ∃ c : ℝ, Tendsto (fun k : ℕ => (irvingLeatherCount k : ℝ) ^
          (1 / (2 : ℝ)^k)) atTop (𝓝 c) ∧
          Tendsto (fun k : ℕ => (3 * (irvingLeatherCount k : ℝ)) ^
            (1 / (2 : ℝ)^k)) atTop (𝓝 c)) ∧
      (∀ (a M : ℕ → ℕ) (c : ℝ), (∀ k, 1 ≤ a k) →
        Tendsto (fun k : ℕ => (a k : ℝ) ^ (1 / (2:ℝ)^k)) atTop (𝓝 c) →
        Tendsto (fun k : ℕ => (3 * (a k : ℝ)) ^ (1 / (2:ℝ)^k)) atTop (𝓝 c) →
        (∀ n k : ℕ, a k ^ ((n+1)/2^k) ≤ M (n+1) ∧
          M (n+1) ^ (2^k) ≤ (3 * a k) ^ (n+1)) →
        Tendsto (fun n : ℕ => (M (n+1) : ℝ) ^ (1 / ((n:ℝ)+1))) atTop (𝓝 c)) ∧
      (∀ n k : ℕ, irvingLeatherCount k ^ ((n+1)/2^k) ≤ maxStableMatchings (n+1) ∧
          maxStableMatchings (n+1) ^ (2^k) ≤ (3 * irvingLeatherCount k) ^ (n+1)) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: Two-sided convergence for the Irving–Leather recurrence
      -- claim: $1\le a_k,\quad \exists c,\quad a_k^{1/2^k}\uparrow c,\quad (3a_k)^{1/2^k}\downarrow c$
      have dyadicLimit : (∀ k : ℕ, 1 ≤ irvingLeatherCount k) ∧
              ∃ c : ℝ, Tendsto (fun k : ℕ => (irvingLeatherCount k : ℝ) ^
                (1 / (2 : ℝ)^k)) atTop (𝓝 c) ∧
                Tendsto (fun k : ℕ => (3 * (irvingLeatherCount k : ℝ)) ^
                  (1 / (2 : ℝ)^k)) atTop (𝓝 c) := by sorry
      exact dyadicLimit
    ·
      -- label: Block replication with a bounded remainder
      -- claim: $a_k^{\lfloor N/2^k\rfloor}\le M_N,\ M_N^{2^k}\le(3a_k)^N,\quad a_k^{1/2^k},(3a_k)^{1/2^k}\to c\implies M_N^{1/N}\to c$
      have blockTransfer : ∀ (a M : ℕ → ℕ) (c : ℝ), (∀ k, 1 ≤ a k) →
              Tendsto (fun k : ℕ => (a k : ℝ) ^ (1 / (2:ℝ)^k)) atTop (𝓝 c) →
              Tendsto (fun k : ℕ => (3 * (a k : ℝ)) ^ (1 / (2:ℝ)^k)) atTop (𝓝 c) →
              (∀ n k : ℕ, a k ^ ((n+1)/2^k) ≤ M (n+1) ∧
                M (n+1) ^ (2^k) ≤ (3 * a k) ^ (n+1)) →
              Tendsto (fun n : ℕ => (M (n+1) : ℝ) ^ (1 / ((n:ℝ)+1))) atTop (𝓝 c) := by sorry
      exact blockTransfer
    ·
      -- label: Integer block comparisons for extremal markets
      -- claim: $\forall N\ge1,\ k\ge0,\quad a_k^{\lfloor N/2^k\rfloor}\le M(N),\quad M(N)^{2^k}\le (3a_k)^N$
      have marketBounds : ∀ n k : ℕ, irvingLeatherCount k ^ ((n+1)/2^k) ≤ maxStableMatchings (n+1) ∧
                maxStableMatchings (n+1) ^ (2^k) ≤ (3 * irvingLeatherCount k) ^ (n+1) := by sorry
      exact marketBounds
  obtain ⟨⟨pos, c, hl, hu⟩, transfer, comp⟩ := pieces
  exact ⟨c, transfer irvingLeatherCount maxStableMatchings c pos hl hu comp, hl⟩
