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

/-! Convergence of the Flint Hills and Cookson Hills series — imported from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/FlintCooksonHills.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it. Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

theorem Opn.flint_hills_series_converges :
    Summable (fun n : ℕ =>
      1 / ((((n + 1) : ℝ)^3) * (Real.sin (n + 1)^2))) := by
  -- approach: Test convergence on sets that eventually avoid every fixed shift. The small sine indices have this separation, and the complementary series has a summable square bound.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) + 1) * Real.sin ((n : ℝ) + 1)^2 < 1 →
        1 ≤ (((n+d : ℕ) : ℝ) + 1) * Real.sin (((n+d : ℕ) : ℝ) + 1)^2) ∧
      (∀ (g : ℕ → ℝ), (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) + 1) * g n ^ 2 < 1 →
        1 ≤ (((n+d : ℕ) : ℝ) + 1) * g (n+d)^2) →
      (Summable (fun n : ℕ => 1 / (((n : ℝ)+1)^3 * g n ^ 2)) ↔
      (∀ S : Set ℕ, (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in Filter.atTop, n ∈ S → n+d ∉ S) →
        Summable (S.indicator (fun n : ℕ => 1 / (((n : ℝ)+1)^3 * g n ^ 2)))))) ∧
      (∀ S : Set ℕ, (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in Filter.atTop, n ∈ S → n+d ∉ S) →
        Summable (S.indicator (fun n : ℕ => 1 / (((n : ℝ)+1)^3 * Real.sin ((n : ℝ) + 1) ^ 2)))) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: Shift separation of small sine values
      -- claim: $E=\{n:(n+1)\sin^2(n+1)<1\}\implies \forall d\ge1,\ \#\{n\in E:n+d\in E\}<\infty$
      have separation : ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in Filter.atTop,
              ((n : ℝ) + 1) * Real.sin ((n : ℝ) + 1)^2 < 1 →
              1 ≤ (((n+d : ℕ) : ℝ) + 1) * Real.sin (((n+d : ℕ) : ℝ) + 1)^2 := by sorry
      exact separation
    ·
      -- label: A sparse testing criterion for singular weighted series
      -- claim: $\mathrm{Thin}(\{n:(n+1)g_n^2<1\})\implies(\sum_n a_n<\infty\iff\forall S\ \mathrm{thin},\ \sum_{n\in S}a_n<\infty),\quad a_n=1/((n+1)^3g_n^2)$
      have sparseTest : ∀ (g : ℕ → ℝ), (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in Filter.atTop,
              ((n : ℝ) + 1) * g n ^ 2 < 1 →
              1 ≤ (((n+d : ℕ) : ℝ) + 1) * g (n+d)^2) →
            (Summable (fun n : ℕ => 1 / (((n : ℝ)+1)^3 * g n ^ 2)) ↔
            (∀ S : Set ℕ, (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in Filter.atTop, n ∈ S → n+d ∉ S) →
              Summable (S.indicator (fun n : ℕ => 1 / (((n : ℝ)+1)^3 * g n ^ 2))))) := by sorry
      exact sparseTest
    ·
      -- label: Flint Hills series on sets with vanishing shift overlaps
      -- claim: $\forall S\subseteq\mathbb N,\ (\forall d>0,\#\{n\in S:n+d\in S\}<\infty)\implies \sum_{n\in S}1/((n+1)^3\sin^2(n+1))<\infty$
      have spikes : ∀ S : Set ℕ, (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in Filter.atTop, n ∈ S → n+d ∉ S) →
              Summable (S.indicator (fun n : ℕ => 1 / (((n : ℝ)+1)^3 * Real.sin ((n : ℝ) + 1) ^ 2))) := by sorry
      exact spikes
  exact (pieces.2.1 (fun n => Real.sin ((n : ℝ)+1)) pieces.1).mpr pieces.2.2
