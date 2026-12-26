/-
Copyright 2025 The Formal Conjectures Authors.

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
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local
import Defs.NumberTheoryLacunary

/-! Erdős problem 996: Does there exists a positive constant `C` such that for all `f ∈ L²[0,1]` and all lacunary sequences `n`, if `‖f - fₖ‖₂ = O(1 / log log log k ^ C)`, then for almost every `x`, `lim  — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/996.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real
open Erdos996

private theorem splitSum (u : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range n, u k =
      (∑ k ∈ range ((n + 1) / 2), u (2 * k)) +
      (∑ k ∈ range (n / 2), u (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd n with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 + 1 by omega,
          sum_range_succ, show 2 * ((n + 1) / 2) = n by omega,
          show (n + 1) / 2 = n / 2 by omega]
      ring
    · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 by omega]
      conv_rhs =>
        rhs
        rw [show (n + 1) / 2 = n / 2 + 1 by omega, sum_range_succ,
          show 2 * (n / 2) + 1 = n by omega]
      ring

private theorem joinMeans (u : ℕ → ℂ) (z : ℂ)
    (he : Tendsto (fun n : ℕ => (∑ k ∈ range n, u (2 * k)) / n) atTop (𝓝 z))
    (ho : Tendsto (fun n : ℕ => (∑ k ∈ range n, u (2 * k + 1)) / n) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, u k) / n) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp he ε hε)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ho ε hε)
  refine eventually_atTop.2 ⟨2 * (a+b+1), ?_⟩
  intro n hn
  let i := (n+1)/2
  let j := n/2
  have hi : 0 < i := by dsimp [i]; omega
  have hj : 0 < j := by dsimp [j]; omega
  have hp : 0 < n := by omega
  have hi' := ha i (by dsimp [i]; omega)
  have hj' := hb j (by dsimp [j]; omega)
  have heq : (n : ℂ) = (i:ℂ) + (j:ℂ) := by
    exact_mod_cast (show n = i+j by dsimp [i,j]; omega)
  have heq' : (n : ℝ) = (i:ℝ) + (j:ℝ) := by
    exact_mod_cast (show n = i+j by dsimp [i,j]; omega)
  rw [dist_eq_norm, div_sub' (show (i : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hi.ne'), norm_div,
    Complex.norm_natCast, div_lt_iff₀ (show (0:ℝ) < i by positivity)] at hi'
  rw [dist_eq_norm, div_sub' (show (j : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hj.ne'), norm_div,
    Complex.norm_natCast, div_lt_iff₀ (show (0:ℝ) < j by positivity)] at hj'
  rw [dist_eq_norm, div_sub' (show (n : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne'), norm_div,
    Complex.norm_natCast, div_lt_iff₀ (show (0:ℝ) < n by positivity)]
  rw [splitSum, heq, add_mul, add_sub_add_comm, heq', mul_add]
  exact lt_of_le_of_lt (norm_add_le _ _) (add_lt_add hi' hj')

private theorem thinOut (P : (ℕ → ℕ) → Prop)
    (combine : ∀ n : ℕ → ℕ, P (fun k => n (2*k)) →
      P (fun k => n (2*k+1)) → P n)
    (seed : ∀ n : ℕ → ℕ, (∀ᶠ k in atTop, 2 * (n k : ℝ) < n (k+1)) → P n)
    (n : ℕ → ℕ) (hn : IsLacunary n) : P n := by
  have aux : ∀ m : ℕ, ∀ c : ℝ, 1 < c → 2 ≤ c ^ (2 ^ m : ℕ) →
      ∀ r : ℕ → ℕ, (∀ᶠ k in atTop, c * r k < (r (k+1) : ℝ)) → P r := by
    intro m
    induction m with
    | zero =>
      intro c hc h r hr
      simp only [pow_zero, pow_one] at h
      apply seed
      filter_upwards [hr] with k hk
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity)) hk
    | succ m ih =>
      intro c hc h r hr
      have cpos : 0 < c := by linarith
      have hh : 2 ≤ (c ^ 2) ^ (2 ^ m : ℕ) := by
        rw [← pow_mul, mul_comm, ← pow_succ]
        exact h
      have he : ∀ j : ℕ, P (fun k => r (2*k+j)) := by
        intro j
        apply ih (c^2) (one_lt_pow₀ hc (by decide)) hh
        obtain ⟨K,hK⟩ := eventually_atTop.1 hr
        refine eventually_atTop.2 ⟨K, ?_⟩
        intro k hk
        rw [show 2*(k+1)+j = (2*k+j+1)+1 by omega, sq, mul_assoc]
        exact lt_trans (mul_lt_mul_of_pos_left (hK (2*k+j) (by omega)) cpos)
          (hK (2*k+j+1) (by omega))
      exact combine r (he 0) (he 1)
  obtain ⟨c, hc, h⟩ := hn
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2:ℝ) hc
  exact aux m c hc (hm.le.trans (pow_le_pow_right₀ hc.le m.lt_two_pow_self.le)) n h

theorem Opn.erdos_996 :
    ∃ (C : ℝ), 0 < C ∧ ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
    (fun k => 1 / (log (log (log k))) ^ C)
    →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
    (𝓝 (∫ t, f t ∂haarAddCircle)) := by
  -- approach: Square the eventual gap by parity thinning, then recombine the two Cesaro limits on a common full-measure set.
  -- licence: CDLA-Permissive-2.0
  -- label: Fourier criterion for eventual gaps above two
  -- claim: $\exists C>0,\ \forall f,n,\ (n_{k+1}>2n_k\text{ eventually})\land \|f-S_k f\|_2=O((\log\log\log k)^{-C})\Rightarrow A_N(f,n)\to\int f\ \mathrm{a.e.}$
  -- A_N averages the first N dilates of f. The same C works
  -- for every square-integrable f and every indicated sequence.
  have doubling : ∃ (C : ℝ), 0 < C ∧ ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
      (∀ᶠ k in atTop, 2 * (n k : ℝ) < n (k + 1)) →
      (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
      (fun k => 1 / (log (log (log k))) ^ C) →
      ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
        (𝓝 (∫ t, f t ∂haarAddCircle)) := by sorry
  obtain ⟨C, hC, gap⟩ := doubling
  refine ⟨C, hC, ?_⟩
  intro f n hn hf
  let P := fun r : ℕ → ℕ => ∀ᵐ x,
    Tendsto (fun N => (∑ k ∈ range N, f (r k • x)) / N) atTop
      (𝓝 (∫ t, f t ∂haarAddCircle))
  refine thinOut P ?_ (fun r h => gap f r h hf) n hn
  intro r he ho
  unfold P at *
  filter_upwards [he, ho] with x hx hy
  exact joinMeans (fun k => f (r k • x)) _ hx hy
