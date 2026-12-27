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

/-! Lennon–Pittel conjecture on random stable matchings — imported from google-deepmind/formal-conjectures (FormalConjectures/Paper/LennonPittelStableMatchings.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter
open scoped Topology

theorem Opn.lennon_pittel_conjecture (ε : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n) (hε_antitone : Antitone ε) (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    Tendsto
      (fun n ↦
        (StableMarriage.uniformProfile n).toMeasure
          {p | (StableMarriage.numStableMatchings p : ℝ) ≥
            ε n * StableMarriage.expectedNumStableMatchings n})
      atTop (𝓝 1) := by
  -- approach: Convert the survival probability at reciprocal thresholds to a pure integer census. A monotone diagonal transfer then needs only fixed-cutoff bounds on that census.
  -- licence: CDLA-Permissive-2.0
  revert ε
  have pieces : (∀ n k : ℕ, 0 < k →
        (StableMarriage.uniformProfile n).toMeasure
          {p | (StableMarriage.numStableMatchings p : ℝ) ≥ (1 / (k : ℝ)) * StableMarriage.expectedNumStableMatchings n} =
        (Nat.card {p : StableMarriage.Profile n //
          (∑ q : StableMarriage.Profile n, StableMarriage.numStableMatchings q) ≤
          k * StableMarriage.numStableMatchings p * Nat.card (StableMarriage.Profile n)} : ENNReal) /
          (Nat.card (StableMarriage.Profile n) : ENNReal)) ∧
      (∀ (F : ℕ → ℝ → ENNReal), (∀ n, Antitone (F n)) → (∀ n t, F n t ≤ 1) →
        (∀ y : ENNReal, y < 1 → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, y < F n (1 / (k : ℝ))) →
        ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → Tendsto (fun n => F n (ε n)) atTop (𝓝 1)) ∧
      (∀ y : ENNReal, y < 1 → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, y <
        (Nat.card {p : StableMarriage.Profile n //
          (∑ q : StableMarriage.Profile n, StableMarriage.numStableMatchings q) ≤
          k * StableMarriage.numStableMatchings p * Nat.card (StableMarriage.Profile n)} : ENNReal) /
          (Nat.card (StableMarriage.Profile n) : ENNReal)) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: Exact integer tail formula for stable matching counts
      -- claim: $\Pr(X_n\ge \mathbb E X_n/k)=\#\{p:kX_n(p)|P_n|\ge\sum_{q\in P_n}X_n(q)\}/|P_n|\quad(k\ge1)$
      have integerTail : ∀ n k : ℕ, 0 < k →
              (StableMarriage.uniformProfile n).toMeasure
                {p | (StableMarriage.numStableMatchings p : ℝ) ≥ (1 / (k : ℝ)) * StableMarriage.expectedNumStableMatchings n} =
              (Nat.card {p : StableMarriage.Profile n //
                (∑ q : StableMarriage.Profile n, StableMarriage.numStableMatchings q) ≤
                k * StableMarriage.numStableMatchings p * Nat.card (StableMarriage.Profile n)} : ENNReal) /
                (Nat.card (StableMarriage.Profile n) : ENNReal) := by sorry
      exact integerTail
    ·
      -- label: From fixed reciprocal cutoffs to moving thresholds
      -- claim: $F_n\text{ antitone},\ F_n\le1,\ \forall y<1\ \exists k\ge1\ \forall^\infty n,\ F_n(1/k)>y\implies F_n(\varepsilon_n)\to1\ (\varepsilon_n\to0)$
      have tailTransfer : ∀ (F : ℕ → ℝ → ENNReal), (∀ n, Antitone (F n)) → (∀ n t, F n t ≤ 1) →
              (∀ y : ENNReal, y < 1 → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, y < F n (1 / (k : ℝ))) →
              ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → Tendsto (fun n => F n (ε n)) atTop (𝓝 1) := by sorry
      exact tailTransfer
    ·
      -- label: Fixed-cutoff lower bound for large profiles
      -- claim: $\forall y<1\ \exists k\ge1\ \forall^\infty n,\ \#\{p:kX_n(p)|P_n|\ge\sum_{q\in P_n}X_n(q)\}>y|P_n|$
      have profileCensus : ∀ y : ENNReal, y < 1 → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, y <
              (Nat.card {p : StableMarriage.Profile n //
                (∑ q : StableMarriage.Profile n, StableMarriage.numStableMatchings q) ≤
                k * StableMarriage.numStableMatchings p * Nat.card (StableMarriage.Profile n)} : ENNReal) /
                (Nat.card (StableMarriage.Profile n) : ENNReal) := by sorry
      exact profileCensus
  intro ε _ _ he
  let F := fun (n : ℕ) (t : ℝ) => (StableMarriage.uniformProfile n).toMeasure
    {p | (StableMarriage.numStableMatchings p : ℝ) ≥ t * StableMarriage.expectedNumStableMatchings n}
  refine pieces.2.1 F ?_ ?_ ?_ ε he
  · intro n a b hab
    have hE : 0 ≤ StableMarriage.expectedNumStableMatchings n := by
      unfold StableMarriage.expectedNumStableMatchings
      exact MeasureTheory.integral_nonneg fun _ => Nat.cast_nonneg _
    apply MeasureTheory.measure_mono
    exact fun _ h => le_trans (mul_le_mul_of_nonneg_right hab hE) h
  · intro n t
    exact MeasureTheory.prob_le_one
  · intro y hy
    obtain ⟨k, hk, hs⟩ := pieces.2.2 y hy
    refine ⟨k,hk,?_⟩
    filter_upwards [hs] with n hn
    dsimp [F]
    rwa [pieces.1 n k hk]
