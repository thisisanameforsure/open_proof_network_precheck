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
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsStableMarriage
import Defs.CombinatoricsStableMarriageUnbalanced

/-! Pittel's second-moment conjecture for nearly balanced markets — imported from google-deepmind/formal-conjectures (FormalConjectures/Arxiv/1701.08900/SecondMoment.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter
open scoped Topology
open StableMarriage.Unbalanced

private theorem profileAverage (n m : ℕ) (g : Profile n m → ℝ) :
    (∫ p, g p ∂(uniformProfile n m).toMeasure) =
      (∑ p, g p) / (Nat.card (Profile n m) : ℝ) := by
  let _ : MeasurableSingletonClass (Profile n m) := ⟨fun _ => trivial⟩
  rw [PMF.integral_eq_sum, Nat.card_eq_fintype_card, div_eq_inv_mul, Finset.mul_sum]
  simp only [uniformProfile, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

private theorem incidenceForm (n m C : ℕ)
    (h : Nat.card (Profile n m) *
      Nat.card (Σ p : Profile n m, {μ : Matching n m // IsStable p μ} ×
        {ν : Matching n m // IsStable p ν}) ≤
      C * (Nat.card (Σ p : Profile n m, {μ : Matching n m // IsStable p μ})) ^ 2) :
    secondMomentNumStableMatchings n m ≤
      C * (expectedNumStableMatchings n m) ^ 2 := by
  classical
  have hp : 0 < (Nat.card (Profile n m) : ℝ) := by
    exact_mod_cast Nat.card_pos
  have h1 : Nat.card (Σ p : Profile n m, {μ : Matching n m // IsStable p μ}) =
      ∑ p : Profile n m, numStableMatchings p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    rfl
  have h2 : Nat.card (Σ p : Profile n m, {μ : Matching n m // IsStable p μ} ×
      {ν : Matching n m // IsStable p ν}) =
      ∑ p : Profile n m, numStableMatchings p ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_prod, numStableMatchings, pow_two]
  rw [h1, h2] at h
  rw [secondMomentNumStableMatchings, expectedNumStableMatchings, profileAverage, profileAverage]
  field_simp
  rw [mul_comm (Nat.card (Profile n m))] at h
  exact_mod_cast h

theorem Opn.second_moment (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (hd_limit : Tendsto (fun n ↦ (d n : ℝ) / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      secondMomentNumStableMatchings n (n + d n) ≤
        C * (expectedNumStableMatchings n (n + d n)) ^ 2 := by
  -- approach: Count stable incidences and ordered pairs over a common profile, then cancel the uniform mass.
  -- licence: CDLA-Permissive-2.0
  -- label: Pair-incidence bound for nearly balanced markets
  -- claim: $\exists C\in\mathbb N_{>0},\ \forall n\gg1,\ |P|\,|I\times_P I|\le C|I|^2$
  -- P is the set of profiles for n firms and n+d(n) workers.
  -- I consists of profiles with one marked stable matching. The
  -- fibre product counts ordered pairs, including equal matchings.
  have counts : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Nat.card (Profile n (n + d n)) *
        Nat.card (Σ p : Profile n (n + d n),
          {μ : Matching n (n + d n) // IsStable p μ} ×
          {ν : Matching n (n + d n) // IsStable p ν}) ≤
        C * (Nat.card (Σ p : Profile n (n + d n),
          {μ : Matching n (n + d n) // IsStable p μ})) ^ 2 := by sorry
  obtain ⟨C, hC, h⟩ := counts
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  filter_upwards [h] with n hn
  exact incidenceForm n (n + d n) C hn
