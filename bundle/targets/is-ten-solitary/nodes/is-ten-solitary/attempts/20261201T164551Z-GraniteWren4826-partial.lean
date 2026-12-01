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

/-! Solitary Numbers — imported from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/SolitaryNumber.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open ArithmeticFunction.sigma
open SolitaryNumber

theorem Opn.is_ten_solitary :
    IsSolitary 10 := by
  -- approach: Apply Ward's structural reduction to separate the remaining possible friends of ten.
  -- licence: Apache-2.0
  -- label: Ward's structural restrictions on friends of ten
  -- claim: $I(n)=9/5 \Longrightarrow n=10 \lor (n\text{ odd square},\ \gcd(n,6)=1,\ 5\mid n,\ \omega(n)\ge6)$
  have ward : ∀ n : ℕ, Friendly n 10 → n = 10 ∨
      (Odd n ∧ IsSquare n ∧ Nat.Coprime n 6 ∧ 5 ∣ n ∧ 6 ≤ n.primeFactors.card) := sorry
  -- label: Exclude the remaining candidates
  -- claim: $(n\text{ odd square},\ \gcd(n,6)=1,\ 5\mid n,\ \omega(n)\ge6) \Longrightarrow I(n)\ne9/5$
  have residual : ∀ n : ℕ, Odd n → IsSquare n → Nat.Coprime n 6 → 5 ∣ n →
      6 ≤ n.primeFactors.card → Friendly n 10 = False := sorry
  refine ⟨by decide, fun n hf => ?_⟩
  obtain he | ⟨hodd, hs, hc, h5, h6⟩ := ward n hf
  · exact he
  · exact False.elim ((residual n hodd hs hc h5 h6) ▸ hf)
