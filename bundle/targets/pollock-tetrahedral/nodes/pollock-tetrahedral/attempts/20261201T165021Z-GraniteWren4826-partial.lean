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
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Pollock's (tetrahedral numbers) conjecture — imported from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/PollocksConjecture.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open scoped BigOperators
open PollocksConjecture

-- approach: Count four-term exceptions in a terminal interval and certify the finite initial range by bitsets.
-- licence: Apache-2.0
theorem Opn.pollock_tetrahedral (N : ℕ) :
    ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i) := by
  -- label: Pigeonhole criterion for shifted tetrahedral numbers
  -- claim: $E_4([a,b])=k\ \wedge\ \{n-T_s,\ldots,n-T_{s+k}\}\subseteq[a,b]\ \Longrightarrow\ n\in 5T$
  have h_criterion : ∀ lo hi start : ℕ, lo ≤ hi → hi ≤ N →
      N ≤ hi + tetrahedral start →
      lo + tetrahedral (start + (Set.Icc lo hi ∩ NotSumOfFourTetrahedral).ncard) ≤ N →
      ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i) := sorry
  -- label: Certified initial range for five summands
  -- claim: $0\leq n\leq 343867\ \Longrightarrow\ n\in 5T$
  have h_initial : N ≤ 343867 → ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i) := sorry
  -- label: Four-term exception count above the certified range
  -- claim: $\forall n\geq 343868:\ T_{E_4([343868,n])}\leq n-343868$
  -- Here E₄(I) counts the elements of I that are not a sum of four tetrahedral numbers.
  have h_sparse : 343868 ≤ N →
      343868 + tetrahedral ((Set.Icc 343868 N ∩ NotSumOfFourTetrahedral).ncard) ≤ N := sorry
  by_cases hn : N ≤ 343867
  · exact h_initial hn
  · have hcut : 343868 ≤ N := by omega
    exact h_criterion 343868 N 0 hcut le_rfl
      (by simp [tetrahedral]) (by simpa using h_sparse hcut)
