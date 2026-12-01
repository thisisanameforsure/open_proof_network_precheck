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
import Defs.AnalysisEquidistributionModOne
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local
import Defs.NumberTheoryPisotNumber

/-! Bugeaud Collection of Conjectures and Open Questions: Pisot orbits on the Cantor set — imported from google-deepmind/formal-conjectures (FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Bugeaud61

theorem Opn.problem_10_61 (α : ℝ) (hα : IsPisot α) (hα2 : 2 < α) :
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1) := by
  -- approach: Prove the coefficient-seven case by a finite digit certificate and the large cubic family by trace bounds.
  -- licence: CC-BY-4.0
  -- label: Orbit gaps at seven and for large cubic coefficients
  -- claim: $\text{For each }m\in\{7\}\cup\{100,101,\ldots\},\text{ there exists a cubic Pisot root of }X^3-mX^2-1\text{ in }(m,m+1).\ \text{Every orbit at any positive root }a>2\text{ misses the closed interval }J_m\text{ at all times, where }J_7=[499/1000,501/1000]\text{ and }J_m=[2/5,3/5]\text{ for }m\ge100.$
  have cubic_cases : ((∃ β : ℝ, 7 < β ∧ β < 8 ∧ β ^ 3 = 7 * β ^ 2 + 1 ∧
        (minpoly ℚ β).natDegree = 3 ∧ IsPisot β) ∧
      (∀ a : ℝ, 2 < a → a ^ 3 = 7 * a ^ 2 + 1 →
        ∀ ξ ∈ pisotCantorSet a,
          (∀ n : ℕ, Int.fract (ξ * a ^ n) ∉ Set.Icc (499 / 1000) (501 / 1000)) ∧
          ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * a ^ (n + 1)))) ∧
      (∀ k : ℕ,
        (∃ β : ℝ, ((k + 100 : ℕ) : ℝ) < β ∧ β < ((k + 100 : ℕ) : ℝ) + 1 ∧
          β ^ 3 = ((k + 100 : ℕ) : ℝ) * β ^ 2 + 1 ∧
          (minpoly ℚ β).natDegree = 3 ∧ IsPisot β) ∧
        (∀ a : ℝ, 2 < a → a ^ 3 = ((k + 100 : ℕ) : ℝ) * a ^ 2 + 1 →
          ∀ ξ ∈ pisotCantorSet a,
            (∀ n : ℕ, Int.fract (ξ * a ^ n) ∉ Set.Icc (2 / 5) (3 / 5)) ∧
            ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * a ^ (n + 1)))) := by
    sorry
  -- label: Non-equidistribution outside the proved cubic cases
  -- claim: $\forall a>2\text{ Pisot},\ (\nexists m\in\{7\}\cup\{100,101,\ldots\},\ a^3=ma^2+1)\Rightarrow\forall\xi\in C(a),\ (\xi a^n)_{n\geq1}\text{ is not equidistributed}$
  have remaining : ∀ a : ℝ, IsPisot a → 2 < a →
      a ^ 3 ≠ 7 * a ^ 2 + 1 →
      (¬ ∃ k : ℕ, a ^ 3 = ((k + 100 : ℕ) : ℝ) * a ^ 2 + 1) →
      ∀ ξ ∈ pisotCantorSet a, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * a ^ (n + 1)) := by
    sorry
  by_cases hseven : α ^ 3 = 7 * α ^ 2 + 1
  · intro ξ hξ
    exact (cubic_cases.1.2 α hα2 hseven ξ hξ).2
  · by_cases hlarge : ∃ k : ℕ, α ^ 3 = ((k + 100 : ℕ) : ℝ) * α ^ 2 + 1
    · obtain ⟨k, hk⟩ := hlarge
      intro ξ hξ
      exact ((cubic_cases.2 k).2 α hα2 hk ξ hξ).2
    · exact remaining α hα hα2 hseven hlarge
