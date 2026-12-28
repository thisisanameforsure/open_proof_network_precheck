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
import Defs.CombinatoricsHypergraphBasic
import Defs.CombinatoricsHypergraphFinite
import Defs.CombinatoricsSetFamilyPropertyB
import Nodes.«variant-6d8b8f65».Context

open Filter Asymptotics

open Finset
open Fin.NatCast
open scoped BigOperators

/- Adaptation of the independent Formal Conjectures implementation contributed by
miraleung in google-deepmind/formal-conjectures PR 8879, commit
4fa87842fd518030eb1dda94baedefd0639b502d (Apache-2.0, original notice above).
Construction due to Qiyuan Gu, https://hexagonmath.org/2611.01428v1.
OPN adaptation and the new one-cycle count by Haowei Li,
https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex.
We use the explicit graph at each prescribed size, include the boundary cases,
and retain only the input lemmas used for the finite induced-subgraph bound. -/

private noncomputable def Erdos1075.Lemma45.psi (x : ℝ) : ℝ :=
  if x ≤ 1 then x - x ^ 2 / 2 else 1 / 2

private lemma Erdos1075.Lemma45.psi_le_half (x : ℝ) : Erdos1075.Lemma45.psi x ≤ 1 / 2 := by
  unfold Erdos1075.Lemma45.psi
  split_ifs with h
  · nlinarith [sq_nonneg (1 - x)]
  · exact le_rfl

private lemma Erdos1075.Lemma45.psi_sub_psi_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Erdos1075.Lemma45.psi x - Erdos1075.Lemma45.psi y ≤ x * (1 - y) ^ 2 := by
  by_cases hy1 : y ≤ 1
  · by_cases hx1 : x ≤ 1
    · unfold Erdos1075.Lemma45.psi
      rw [if_pos hx1, if_pos hy1]
      have hid : x * (1 - y) ^ 2 - (x - x ^ 2 / 2) + (y - y ^ 2 / 2) =
          ((x - 2 * y + y ^ 2) ^ 2 + y * (1 - y) ^ 2 * (2 - y)) / 2 := by
        ring
      have hpos : 0 ≤ ((x - 2 * y + y ^ 2) ^ 2 + y * (1 - y) ^ 2 * (2 - y)) / 2 := by
        have h2y : 0 ≤ 2 - y := by linarith
        positivity
      linarith
    · unfold Erdos1075.Lemma45.psi
      rw [if_neg hx1, if_pos hy1]
      have hxgt : 1 < x := lt_of_not_ge hx1
      have hid : 1 / 2 - (y - y ^ 2 / 2) = (1 - y) ^ 2 / 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg (1 - y)]
  · have hygt : 1 < y := lt_of_not_ge hy1
    have hpsiy : Erdos1075.Lemma45.psi y = 1 / 2 := by
      unfold Erdos1075.Lemma45.psi
      rw [if_neg hy1]
    rw [hpsiy]
    have h1 : Erdos1075.Lemma45.psi x - 1 / 2 ≤ 0 := by linarith [Erdos1075.Lemma45.psi_le_half x]
    have h2 : 0 ≤ x * (1 - y) ^ 2 := by positivity
    linarith

private lemma Erdos1075.Lemma45.sum_Ico_psi_telescope (x : ℕ → ℝ) {j N : ℕ} (hjN : j ≤ N) :
    ∑ i ∈ Finset.Ico j N, (Erdos1075.Lemma45.psi (x i) - Erdos1075.Lemma45.psi (x (i + 1))) = Erdos1075.Lemma45.psi (x j) - Erdos1075.Lemma45.psi (x N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega)]
    rw [ih (by omega)]
    ring

private lemma Erdos1075.Lemma45.lemma4 {N : ℕ} (_hN : 1 ≤ N) {x : ℕ → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxN : x N = 0)
    (hsum : 1 / 2 ≤ ∑ i ∈ Finset.range N, x i) :
    2 / 9 ≤ ∑ i ∈ Finset.range N, x i * (1 - x (i + 1)) ^ 2 := by
  by_cases hex : ∃ j ∈ Finset.range N, 1 / 3 ≤ x j
  · rcases hex with ⟨j, hjmem, hj⟩
    have hjN : j ≤ N := (Finset.mem_range.mp hjmem).le
    have hsub : Finset.Ico j N ⊆ Finset.range N := by
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    have h1 : ∑ i ∈ Finset.Ico j N, x i * (1 - x (i + 1)) ^ 2 ≤
        ∑ i ∈ Finset.range N, x i * (1 - x (i + 1)) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro i _ _
      exact mul_nonneg (hx0 i) (sq_nonneg _)
    have h2 : ∑ i ∈ Finset.Ico j N, (Erdos1075.Lemma45.psi (x i) - Erdos1075.Lemma45.psi (x (i + 1))) ≤
        ∑ i ∈ Finset.Ico j N, x i * (1 - x (i + 1)) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact Erdos1075.Lemma45.psi_sub_psi_le (hx0 i) (hx0 (i + 1))
    rw [Erdos1075.Lemma45.sum_Ico_psi_telescope x hjN, hxN] at h2
    have hpsi0 : Erdos1075.Lemma45.psi 0 = 0 := by
      unfold Erdos1075.Lemma45.psi
      norm_num
    have hpsij : 2 / 9 ≤ Erdos1075.Lemma45.psi (x j) := by
      unfold Erdos1075.Lemma45.psi
      split_ifs with hx1
      · nlinarith [sq_nonneg (x j - 2 / 3)]
      · norm_num
    linarith
  · push Not at hex
    have hle : ∑ i ∈ Finset.range N, (4 / 9 : ℝ) * x i ≤
        ∑ i ∈ Finset.range N, x i * (1 - x (i + 1)) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hxi1 : x (i + 1) < 1 / 3 := by
        by_cases hlt : i + 1 < N
        · exact hex (i + 1) (Finset.mem_range.mpr hlt)
        · have heq : i + 1 = N := by omega
          rw [heq, hxN]
          norm_num
      have hsq : (4 / 9 : ℝ) ≤ (1 - x (i + 1)) ^ 2 := by
        have h0 : 0 ≤ x (i + 1) := hx0 (i + 1)
        nlinarith [sq_nonneg (1 / 3 - x (i + 1))]
      nlinarith [hx0 i]
    have hmul : (2 / 9 : ℝ) ≤ ∑ i ∈ Finset.range N, (4 / 9 : ℝ) * x i := by
      rw [← Finset.mul_sum]
      linarith
    linarith

private lemma Erdos1075.Lemma45.sum_range_two_mul (L : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * L), f k = ∑ i ∈ Finset.range L, (f (2 * i) + f (2 * i + 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma Erdos1075.Lemma45.p1_identity {L : ℕ} {a b : ℕ → ℝ} {c D A B : ℝ}
    (hA : A = ∑ i ∈ Finset.range L, a i) (hsum : A + B + c + D = 1) :
    ∑ i ∈ Finset.range L, a i * (b i + c) * (B - b i + D) =
      A * (1 - A) ^ 2 / 4 -
        ∑ i ∈ Finset.range L, a i * (b i - (B + D - c) / 2) ^ 2 := by
  have h1 : ∀ i, a i * (b i + c) * (B - b i + D) =
      a i * ((1 - A) ^ 2 / 4) - a i * (b i - (B + D - c) / 2) ^ 2 := by
    intro i
    have hBcD : B + c + D = 1 - A := by linarith
    calc
      a i * (b i + c) * (B - b i + D)
          = a i * ((b i + c) * (B - b i + D)) := by ring
      _ = a i * ((B + c + D) ^ 2 / 4 - (b i - (B + D - c) / 2) ^ 2) := by
          congr 1
          ring
      _ = a i * ((1 - A) ^ 2 / 4) - a i * (b i - (B + D - c) / 2) ^ 2 := by
          rw [hBcD]
          ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hA]
  ring

private lemma Erdos1075.Lemma45.p2_identity {L : ℕ} {a b : ℕ → ℝ} {c D A B : ℝ}
    (hB : B = ∑ i ∈ Finset.range L, b i) (hsum : A + B + c + D = 1) :
    ∑ i ∈ Finset.range L, b i * (a (i + 1) + c) * (A - a (i + 1) + D) =
      B * (1 - B) ^ 2 / 4 -
        ∑ i ∈ Finset.range L, b i * (a (i + 1) - (A + D - c) / 2) ^ 2 := by
  have h1 : ∀ i, b i * (a (i + 1) + c) * (A - a (i + 1) + D) =
      b i * ((1 - B) ^ 2 / 4) - b i * (a (i + 1) - (A + D - c) / 2) ^ 2 := by
    intro i
    have hAcD : A + c + D = 1 - B := by linarith
    calc
      b i * (a (i + 1) + c) * (A - a (i + 1) + D)
          = b i * ((a (i + 1) + c) * (A - a (i + 1) + D)) := by ring
      _ = b i * ((A + c + D) ^ 2 / 4 - (a (i + 1) - (A + D - c) / 2) ^ 2) := by
          congr 1
          ring
      _ = b i * ((1 - B) ^ 2 / 4) - b i * (a (i + 1) - (A + D - c) / 2) ^ 2 := by
          rw [hAcD]
          ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hB]
  ring

private lemma Erdos1075.Lemma45.poly_ineq_sm {S m : ℝ} (hS : 0 ≤ S) (hm : 0 ≤ m) :
    (S + m) ^ 3 / 10 ≤ (S + m) * S ^ 2 / 3 + 2 * m ^ 3 / 9 := by
  have hid : 90 * ((S + m) * S ^ 2 / 3 + 2 * m ^ 3 / 9 - (S + m) ^ 3 / 10) =
      21 * (S - 3 * m / 5) ^ 2 * (S + 6 * m / 5) +
        3 * m * (S - 18 * m / 25) ^ 2 + 233 * m ^ 3 / 625 := by
    ring
  have hpos : 0 ≤ 21 * (S - 3 * m / 5) ^ 2 * (S + 6 * m / 5) +
      3 * m * (S - 18 * m / 25) ^ 2 + 233 * m ^ 3 / 625 := by
    positivity
  linarith

private lemma Erdos1075.Lemma45.term_bound_even {M s α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 ≤ a) (hM : M ≤ s * α * β ^ 2) :
    M * ((a / α) * (1 - b / β) ^ 2) ≤ s * (a * (b - β) ^ 2) := by
  have hid : (a / α) * (1 - b / β) ^ 2 = a * (b - β) ^ 2 / (α * β ^ 2) := by
    field_simp [hα.ne', hβ.ne']
    ring
  rw [hid]
  have hnonneg : 0 ≤ a * (b - β) ^ 2 / (α * β ^ 2) := by positivity
  calc
    M * (a * (b - β) ^ 2 / (α * β ^ 2))
        ≤ (s * α * β ^ 2) * (a * (b - β) ^ 2 / (α * β ^ 2)) :=
          mul_le_mul_of_nonneg_right hM hnonneg
    _ = s * (a * (b - β) ^ 2) := by
          field_simp [hα.ne', hβ.ne']

private lemma Erdos1075.Lemma45.lemma5 {L : ℕ} (hL : 1 ≤ L) {a b : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (haL : a L = 0)
    {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    {A B : ℝ} (hA : A = ∑ i ∈ Finset.range L, a i) (hB : B = ∑ i ∈ Finset.range L, b i)
    (hsum : A + B + c + D = 1)
    {P1 P2 : ℝ}
    (hP1 : P1 = ∑ i ∈ Finset.range L, a i * (b i + c) * (B - b i + D))
    (hP2 : P2 = ∑ i ∈ Finset.range L, b i * (a (i + 1) + c) * (A - a (i + 1) + D))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    s * P1 + (1 - s) * P2 ≤ 1 / 27 - s * (1 - s) * D ^ 3 / 10 := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hA0 : 0 ≤ A := hA ▸ Finset.sum_nonneg (fun i _ => ha i)
  have hB0 : 0 ≤ B := hB ▸ Finset.sum_nonneg (fun i _ => hb i)
  have hAle : A ≤ 1 - D := by linarith
  have hBle : B ≤ 1 - D := by linarith
  have hD1 : D ≤ 1 := by linarith
  set δA : ℝ := A - 1 / 3
  set δB : ℝ := B - 1 / 3
  set S : ℝ := |δA| + |δB|
  set α : ℝ := (A + D - c) / 2
  set β : ℝ := (B + D - c) / 2
  set E1 : ℝ := ∑ i ∈ Finset.range L, a i * (b i - β) ^ 2
  set E2 : ℝ := ∑ i ∈ Finset.range L, b i * (a (i + 1) - α) ^ 2
  set E : ℝ := s * E1 + (1 - s) * E2
  set Δ : ℝ := 1 / 27 - s * P1 - (1 - s) * P2
  have hE1_nonneg : 0 ≤ E1 := Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _))
  have hE2_nonneg : 0 ≤ E2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hb i) (sq_nonneg _))
  have hE_nonneg : 0 ≤ E := by positivity
  have hS0 : 0 ≤ S := by positivity
  have hp1 : P1 = A * (1 - A) ^ 2 / 4 - E1 := hP1 ▸ Erdos1075.Lemma45.p1_identity hA hsum
  have hp2 : P2 = B * (1 - B) ^ 2 / 4 - E2 := hP2 ▸ Erdos1075.Lemma45.p2_identity hB hsum
  have hΔ_id : Δ = s * δA ^ 2 * (4 / 3 - A) / 4 + (1 - s) * δB ^ 2 * (4 / 3 - B) / 4 + E := by
    rw [show Δ = 1 / 27 - s * P1 - (1 - s) * P2 by rfl, hp1, hp2]
    have hδA : A = δA + 1 / 3 := by ring
    have hδB : B = δB + 1 / 3 := by ring
    ring
  have h43A : D / 3 ≤ (4 / 3 - A) / 4 := by linarith
  have h43B : D / 3 ≤ (4 / 3 - B) / 4 := by linarith
  have hΔ_ge1 : D / 3 * (s * δA ^ 2 + (1 - s) * δB ^ 2) + E ≤ Δ := by
    have hA_term : s * δA ^ 2 * (D / 3) ≤ s * δA ^ 2 * ((4 / 3 - A) / 4) := by
      refine mul_le_mul_of_nonneg_left h43A ?_
      positivity
    have hB_term : (1 - s) * δB ^ 2 * (D / 3) ≤ (1 - s) * δB ^ 2 * ((4 / 3 - B) / 4) := by
      refine mul_le_mul_of_nonneg_left h43B ?_
      positivity
    have hring : s * δA ^ 2 * ((4 / 3 - A) / 4) + (1 - s) * δB ^ 2 * ((4 / 3 - B) / 4) + E = Δ := by
      rw [hΔ_id]
      ring
    linarith
  have hCS : s * (1 - s) * S ^ 2 ≤ s * δA ^ 2 + (1 - s) * δB ^ 2 := by
    have hsq : 0 ≤ (s * |δA| - (1 - s) * |δB|) ^ 2 := sq_nonneg _
    have h_abs : s * δA ^ 2 + (1 - s) * δB ^ 2 - s * (1 - s) * S ^ 2 =
        (s * |δA| - (1 - s) * |δB|) ^ 2 := by
      have hA2 : δA ^ 2 = |δA| ^ 2 := (sq_abs δA).symm
      have hB2 : δB ^ 2 = |δB| ^ 2 := (sq_abs δB).symm
      rw [hA2, hB2]
      change s * |δA| ^ 2 + (1 - s) * |δB| ^ 2 - s * (1 - s) * (|δA| + |δB|) ^ 2 = _
      ring
    linarith
  have hΔ_ge : s * (1 - s) * D * S ^ 2 / 3 + E ≤ Δ := by
    have hmul : D / 3 * (s * (1 - s) * S ^ 2) ≤ D / 3 * (s * δA ^ 2 + (1 - s) * δB ^ 2) :=
      mul_le_mul_of_nonneg_left hCS (by positivity)
    linarith
  suffices hgoal : s * (1 - s) * D ^ 3 / 10 ≤ Δ by
    dsimp only [Δ] at hgoal
    linarith only [hgoal]
  by_cases hSbig : 11 * D / 20 ≤ S
  · have hSsq : (11 * D / 20) ^ 2 ≤ S ^ 2 := by nlinarith
    have h121 : 121 / 1200 * (s * (1 - s) * D ^ 3) ≤ s * (1 - s) * D * S ^ 2 / 3 := by
      have hnonneg : 0 ≤ s * (1 - s) * D := by positivity
      calc
        121 / 1200 * (s * (1 - s) * D ^ 3)
            = s * (1 - s) * D * (11 * D / 20) ^ 2 / 3 := by ring
        _ ≤ s * (1 - s) * D * S ^ 2 / 3 := by
            have hle : s * (1 - s) * D * (11 * D / 20) ^ 2 ≤ s * (1 - s) * D * S ^ 2 :=
              mul_le_mul_of_nonneg_left hSsq hnonneg
            linarith
    have h10 : s * (1 - s) * D ^ 3 / 10 ≤ 121 / 1200 * (s * (1 - s) * D ^ 3) := by
      have hD3 : 0 ≤ s * (1 - s) * D ^ 3 := by positivity
      linarith
    linarith
  · push Not at hSbig
    have hDpos : 0 < D := by
      by_contra hDle
      have hD0 : D = 0 := by linarith
      rw [hD0] at hSbig
      linarith
    have hm0 : 0 ≤ D - S := by linarith
    have hDSpos : 0 < D - S := by linarith
    have h1abs : -δA ≤ |δA| := neg_le_abs δA
    have h2abs : -δB ≤ |δB| := neg_le_abs δB
    have h1nn : 0 ≤ |δA| := abs_nonneg δA
    have h2nn : 0 ≤ |δB| := abs_nonneg δB
    have hD_le_S : D ≤ 1 / 3 + S := by
      dsimp only [δA, δB, S] at h1abs h2abs ⊢
      linarith only [hsum, h1abs, h2abs, hc]
    have hD_ub : D ≤ 20 / 27 := by linarith only [hD_le_S, hSbig]
    have hAB_lb : 1 / 4 < A + B := by
      dsimp only [δA, δB, S] at h1abs h2abs ⊢
      linarith only [h1abs, h2abs, hSbig, hD_ub]
    have hα_id : α = D + δA + δB / 2 := by
      dsimp only [α, δA, δB]
      linarith only [hsum]
    have hβ_id : β = D + δA / 2 + δB := by
      dsimp only [β, δA, δB]
      linarith only [hsum]
    have hα_lb : D - S ≤ α := by
      dsimp only [S]
      linarith only [hα_id, h1abs, h2abs, h1nn, h2nn]
    have hβ_lb : D - S ≤ β := by
      dsimp only [S]
      linarith only [hβ_id, h1abs, h2abs, h1nn, h2nn]
    have hα_pos : 0 < α := by linarith
    have hβ_pos : 0 < β := by linarith
    have hα_ub : α ≤ 1 / 2 := by
      dsimp only [α]
      linarith
    have hβ_ub : β ≤ 1 / 2 := by
      dsimp only [β]
      linarith
    let x : ℕ → ℝ := fun k => if k % 2 = 0 then a (k / 2) / α else b (k / 2) / β
    have hx0 : ∀ k, 0 ≤ x k := by
      intro k
      dsimp [x]
      split_ifs
      · exact div_nonneg (ha _) hα_pos.le
      · exact div_nonneg (hb _) hβ_pos.le
    have hx2L : x (2 * L) = 0 := by
      dsimp [x]
      simp [haL]
    have hx_even : ∀ i, x (2 * i) = a i / α := by
      intro i
      dsimp [x]
      simp
    have hx_odd : ∀ i, x (2 * i + 1) = b i / β := by
      intro i
      dsimp [x]
      have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * i + 1) / 2 = i := by omega
      rw [if_neg hmod, hdiv]
    have hx_sum : 1 / 2 ≤ ∑ k ∈ Finset.range (2 * L), x k := by
      rw [Erdos1075.Lemma45.sum_range_two_mul]
      simp_rw [hx_even, hx_odd, Finset.sum_add_distrib, ← Finset.sum_div, ← hA, ← hB]
      have hA_ge : 2 * A ≤ A / α := by
        rw [le_div_iff₀ hα_pos]
        nlinarith only [hA0, hα_pos, hα_ub]
      have hB_ge : 2 * B ≤ B / β := by
        rw [le_div_iff₀ hβ_pos]
        nlinarith only [hB0, hβ_pos, hβ_ub]
      linarith only [hA_ge, hB_ge, hAB_lb]
    have hL4 : 2 / 9 ≤ ∑ k ∈ Finset.range (2 * L), x k * (1 - x (k + 1)) ^ 2 :=
      Erdos1075.Lemma45.lemma4 (by omega) hx0 hx2L hx_sum
    set M : ℝ := min (s * α * β ^ 2) ((1 - s) * β * α ^ 2)
    have hM_lb : s * (1 - s) * (D - S) ^ 3 ≤ M := by
      have h1 : s * (1 - s) * (D - S) ^ 3 ≤ s * α * β ^ 2 := by
        have hαβ : (D - S) ^ 3 ≤ α * β ^ 2 := by
          have hsq : (D - S) ^ 2 ≤ β ^ 2 := by nlinarith only [hDSpos, hβ_lb]
          nlinarith only [hDSpos, hα_lb, hsq]
        have hs1le : s * (1 - s) ≤ s := by nlinarith only [hs0, hs1]
        calc
          s * (1 - s) * (D - S) ^ 3 ≤ s * (D - S) ^ 3 :=
            mul_le_mul_of_nonneg_right hs1le (by positivity)
          _ ≤ s * (α * β ^ 2) := mul_le_mul_of_nonneg_left hαβ hs0
          _ = s * α * β ^ 2 := by ring
      have h2 : s * (1 - s) * (D - S) ^ 3 ≤ (1 - s) * β * α ^ 2 := by
        have hβα : (D - S) ^ 3 ≤ β * α ^ 2 := by
          have hsq : (D - S) ^ 2 ≤ α ^ 2 := by nlinarith only [hDSpos, hα_lb]
          nlinarith only [hDSpos, hβ_lb, hsq]
        have hsle : s * (1 - s) ≤ 1 - s := by nlinarith only [hs0, hs1]
        calc
          s * (1 - s) * (D - S) ^ 3 ≤ (1 - s) * (D - S) ^ 3 :=
            mul_le_mul_of_nonneg_right hsle (by positivity)
          _ ≤ (1 - s) * (β * α ^ 2) := mul_le_mul_of_nonneg_left hβα hs1
          _ = (1 - s) * β * α ^ 2 := by ring
      exact le_min h1 h2
    have hM0 : 0 ≤ M := le_trans (by positivity) hM_lb
    have hME : M * (∑ k ∈ Finset.range (2 * L), x k * (1 - x (k + 1)) ^ 2) ≤ E := by
      rw [Erdos1075.Lemma45.sum_range_two_mul, Finset.mul_sum]
      have hE_split : E = ∑ i ∈ Finset.range L,
          (s * (a i * (b i - β) ^ 2) + (1 - s) * (b i * (a (i + 1) - α) ^ 2)) := by
        dsimp only [E, E1, E2]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hE_split]
      refine Finset.sum_le_sum ?_
      intro i _
      have hev : x (2 * i) * (1 - x (2 * i + 1)) ^ 2 = (a i / α) * (1 - b i / β) ^ 2 := by
        rw [hx_even, hx_odd]
      have hod : x (2 * i + 1) * (1 - x (2 * i + 1 + 1)) ^ 2 =
          (b i / β) * (1 - a (i + 1) / α) ^ 2 := by
        have h2i2 : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
        rw [hx_odd, h2i2, hx_even]
      rw [hev, hod, mul_add]
      have hterm1 : M * ((a i / α) * (1 - b i / β) ^ 2) ≤ s * (a i * (b i - β) ^ 2) :=
        Erdos1075.Lemma45.term_bound_even hα_pos hβ_pos (ha i) (min_le_left _ _)
      have hterm2 : M * ((b i / β) * (1 - a (i + 1) / α) ^ 2) ≤
          (1 - s) * (b i * (a (i + 1) - α) ^ 2) :=
        Erdos1075.Lemma45.term_bound_even hβ_pos hα_pos (hb i) (min_le_right _ _)
      exact add_le_add hterm1 hterm2
    have hE_lb : 2 / 9 * s * (1 - s) * (D - S) ^ 3 ≤ E := by
      have h1 : 2 / 9 * (s * (1 - s) * (D - S) ^ 3) ≤ 2 / 9 * M := by linarith
      have h2 : M * (2 / 9) ≤ M * (∑ k ∈ Finset.range (2 * L), x k * (1 - x (k + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hL4 hM0
      linarith
    have hsm := Erdos1075.Lemma45.poly_ineq_sm hS0 hm0
    have hD_eq : S + (D - S) = D := by ring
    rw [hD_eq] at hsm
    have hmul_s : s * (1 - s) * (D ^ 3 / 10) ≤
        s * (1 - s) * (D * S ^ 2 / 3 + 2 * (D - S) ^ 3 / 9) :=
      mul_le_mul_of_nonneg_left hsm (by positivity)
    linarith

private def Erdos1075.Lemma6.Lemma5Hyp (L : ℕ) : Prop :=
  ∀ (a' b' : ℕ → ℝ) (c' D' s : ℝ),
    (∀ i, 0 ≤ a' i) → (∀ i, 0 ≤ b' i) → a' L = 0 → 0 ≤ c' → 0 ≤ D' →
    (∑ i ∈ range L, a' i) + (∑ i ∈ range L, b' i) + c' + D' = 1 →
    0 ≤ s → s ≤ 1 →
    s * (∑ i ∈ range L, a' i * (b' i + c') *
        ((∑ j ∈ range L, b' j) - b' i + D')) +
      (1 - s) * (∑ i ∈ range L, b' i * (a' (i + 1) + c') *
        ((∑ j ∈ range L, a' j) - a' (i + 1) + D')) ≤
      1 / 27 - s * (1 - s) * D' ^ 3 / 10

private lemma Erdos1075.Lemma6.am_gm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z) ^ 3 := by
  have h1 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by positivity
  linarith [show (x + y + z) ^ 3 - 27 * x * y * z =
      ((x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2)) / 2 +
        3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) by ring]

private lemma Erdos1075.Lemma6.qt_ineq1 {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    q * t ^ 3 / 27 ≤ ((q + t) / 4) ^ 4 := by
  have h : 0 ≤ (3 * q - t) ^ 2 * (3 * q ^ 2 + 14 * q * t + 27 * t ^ 2) := by positivity
  linarith [show 27 * (q + t) ^ 4 - 256 * (q * t ^ 3) =
      (3 * q - t) ^ 2 * (3 * q ^ 2 + 14 * q * t + 27 * t ^ 2) by ring]

private lemma Erdos1075.Lemma6.qt_ineq2 {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    q ^ 2 * t ^ 3 / 27 ≤ 4 * ((q + t) / 5) ^ 5 := by
  have h : 0 ≤ (3 * q - 2 * t) ^ 2 *
      (12 * q ^ 3 + 76 * q ^ 2 * t + 216 * q * t ^ 2 + 27 * t ^ 3) := by positivity
  linarith [show 108 * (q + t) ^ 5 - 3125 * (q ^ 2 * t ^ 3) =
      (3 * q - 2 * t) ^ 2 *
        (12 * q ^ 3 + 76 * q ^ 2 * t + 216 * q * t ^ 2 + 27 * t ^ 3) by ring]

private lemma Erdos1075.Lemma6.F_le_one {h : ℝ} (_hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (3125 / 256 : ℝ) * h * (1 - h) ^ 4 ≤ 1 := by
  have h1 : 0 ≤ 1 - h := by linarith
  have h2 : 0 ≤ 125 * (1 - h) ^ 3 + 75 * (h - 19 / 15) ^ 2 + 32 / 3 := by positivity
  have h3 : 0 ≤ (5 * h - 1) ^ 2 *
      (125 * (1 - h) ^ 3 + 75 * (h - 19 / 15) ^ 2 + 32 / 3) := mul_nonneg (sq_nonneg _) h2
  linarith [show 256 - 3125 * h * (1 - h) ^ 4 =
      (5 * h - 1) ^ 2 * (125 * (1 - h) ^ 3 + 75 * (h - 19 / 15) ^ 2 + 32 / 3) by ring]

private lemma Erdos1075.Lemma6.convex_end_le_one {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (1 - 27 / 40 : ℝ) * ((3125 / 256 : ℝ) * h * (1 - h) ^ 4) + (1 - h) ^ 5 ≤ 1 := by
  have h1 : 0 ≤ 1 - h := by linarith
  have h2 : (1 - 27 / 40 : ℝ) * (3125 / 256) ≤ 5 := by norm_num
  have h3 : (1 - 27 / 40 : ℝ) * ((3125 / 256 : ℝ) * h * (1 - h) ^ 4) ≤
      5 * h * (1 - h) ^ 4 := by
    nlinarith [mul_nonneg hh0 (pow_nonneg h1 4)]
  have h4 : 5 * h * (1 - h) ^ 4 + (1 - h) ^ 5 ≤ (h + (1 - h)) ^ 5 := by
    have : 0 ≤ h ^ 5 + 5 * h ^ 4 * (1 - h) + 10 * h ^ 3 * (1 - h) ^ 2 +
        10 * h ^ 2 * (1 - h) ^ 3 := by positivity
    linarith [show (h + (1 - h)) ^ 5 = h ^ 5 + 5 * h ^ 4 * (1 - h) +
        10 * h ^ 3 * (1 - h) ^ 2 + 10 * h ^ 2 * (1 - h) ^ 3 +
        5 * h * (1 - h) ^ 4 + (1 - h) ^ 5 by ring]
  linarith [show (h + (1 - h)) ^ 5 = (1 : ℝ) by ring]

private lemma Erdos1075.Lemma6.lemma6_end_aux {w z : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hz0 : 0 ≤ z) (hz14 : z ≤ 1 / 4) :
    ((3125 / 256 : ℝ) * w * (1 - w) ^ 4) * (1 - 27 * z / 10) + 4 * z * (1 - w) ^ 5 ≤ 1 := by
  set F := (3125 / 256 : ℝ) * w * (1 - w) ^ 4
  have hF : F ≤ 1 := Erdos1075.Lemma6.F_le_one hw hw1
  have hC : (1 - 27 / 40 : ℝ) * F + (1 - w) ^ 5 ≤ 1 := Erdos1075.Lemma6.convex_end_le_one hw hw1
  have hcomb : F * (1 - 27 * z / 10) + 4 * z * (1 - w) ^ 5 =
      (1 - 4 * z) * F + 4 * z * ((1 - 27 / 40) * F + (1 - w) ^ 5) := by ring
  rw [hcomb]
  have h_left : (1 - 4 * z) * F ≤ (1 - 4 * z) * 1 :=
    mul_le_mul_of_nonneg_left hF (by linarith)
  have h_right : 4 * z * ((1 - 27 / 40) * F + (1 - w) ^ 5) ≤ 4 * z * 1 :=
    mul_le_mul_of_nonneg_left hC (by linarith)
  linarith

private lemma Erdos1075.Lemma6.lemma6_poly {L : ℕ} (_hL : 1 ≤ L) (w u v c d₁ d₂ d₃ : ℝ) (a b : ℕ → ℝ)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (haL : a L = 0)
    (hsum : w + u + v + (∑ i ∈ range L, a i) + (∑ i ∈ range L, b i) + c +
      (d₁ + d₂ + d₃) = 1)
    (hL5 : Erdos1075.Lemma6.Lemma5Hyp L) :
    w * (u * (∑ i ∈ range L, a i * (b i + c) *
        ((∑ j ∈ range L, b j) - b i + (d₁ + d₂ + d₃))) +
      v * (∑ i ∈ range L, b i * (a (i + 1) + c) *
        ((∑ j ∈ range L, a j) - a (i + 1) + (d₁ + d₂ + d₃)))) +
      u * v * d₁ * d₂ * d₃ ≤ (5 : ℝ)⁻¹ ^ 5 := by
  set A := ∑ i ∈ range L, a i
  set B := ∑ i ∈ range L, b i
  set D := d₁ + d₂ + d₃
  set P1 := ∑ i ∈ range L, a i * (b i + c) * (B - b i + D)
  set P2 := ∑ i ∈ range L, b i * (a (i + 1) + c) * (A - a (i + 1) + D)
  have hA : 0 ≤ A := sum_nonneg fun i _ => ha i
  have hB : 0 ≤ B := sum_nonneg fun i _ => hb i
  have hD : 0 ≤ D := by positivity
  set q := u + v
  set t := A + B + c + D
  have hq_nonneg : 0 ≤ q := by positivity
  have ht_nonneg : 0 ≤ t := by positivity
  have hqt1 : w + q + t = 1 := by linarith
  by_cases hq0 : q = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq0)
    by_cases ht0 : t = 0
    · have hA0 : A = 0 := by linarith
      have hB0 : B = 0 := by linarith
      have hD0 : D = 0 := by linarith
      have hd₁0 : d₁ = 0 := by linarith
      have ha0 : ∀ i ∈ range L, a i = 0 := fun i hi =>
        (sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hA0 i hi
      have hb0 : ∀ i ∈ range L, b i = 0 := fun i hi =>
        (sum_eq_zero_iff_of_nonneg (fun j _ => hb j)).mp hB0 i hi
      have hP1 : P1 = 0 := sum_eq_zero fun i hi => by simp [ha0 i hi]
      have hP2 : P2 = 0 := sum_eq_zero fun i hi => by simp [hb0 i hi]
      rw [hP1, hP2, hd₁0]
      norm_num
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht0)
      set s := u / q
      set d := D / t
      set z := s * (1 - s) * d ^ 3
      have hs0 : 0 ≤ s := div_nonneg hu hq_nonneg
      have hs1 : s ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
      have h1s : 1 - s = v / q := by
        dsimp [s]
        field_simp
        linarith
      have hd0 : 0 ≤ d := div_nonneg hD ht_nonneg
      have hd1 : d ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
      have hs1s_le : s * (1 - s) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (s - 1 / 2)]
      have hz0 : 0 ≤ z := by positivity
      have hz14 : z ≤ 1 / 4 := by
        have hd3 : d ^ 3 ≤ 1 := pow_le_one₀ hd0 hd1
        nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
      have hsum_norm : (∑ i ∈ range L, a i / t) + (∑ i ∈ range L, b i / t) +
          c / t + D / t = 1 := by
        simp only [← sum_div]
        rw [← add_div, ← add_div, ← add_div]
        exact div_self ht_pos.ne'
      have hL5_app := hL5 (fun i => a i / t) (fun i => b i / t) (c / t) (D / t) s
        (fun i => div_nonneg (ha i) ht_nonneg)
        (fun i => div_nonneg (hb i) ht_nonneg)
        (by simp [haL]) (div_nonneg hc ht_nonneg) hd0 hsum_norm hs0 hs1
      have hP1_scale : ∑ i ∈ range L, (a i / t) * (b i / t + c / t) *
          ((∑ j ∈ range L, b j / t) - b i / t + D / t) = P1 / t ^ 3 := by
        have hB_div : (∑ j ∈ range L, b j / t) = B / t :=
          (Finset.sum_div (range L) b t).symm
        rw [hB_div]
        conv_rhs => dsimp only [P1]; rw [Finset.sum_div]
        refine sum_congr rfl fun i _ => ?_
        field_simp
      have hP2_scale : ∑ i ∈ range L, (b i / t) * (a (i + 1) / t + c / t) *
          ((∑ j ∈ range L, a j / t) - a (i + 1) / t + D / t) = P2 / t ^ 3 := by
        have hA_div : (∑ j ∈ range L, a j / t) = A / t :=
          (Finset.sum_div (range L) a t).symm
        rw [hA_div]
        conv_rhs => dsimp only [P2]; rw [Finset.sum_div]
        refine sum_congr rfl fun i _ => ?_
        field_simp
      rw [hP1_scale, hP2_scale] at hL5_app
      have huP1_vP2 : u * P1 + v * P2 ≤ q * t ^ 3 * (1 / 27 - z / 10) := by
        have hqt3 : 0 < q * t ^ 3 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hL5_app hqt3.le
        have hlhs : q * t ^ 3 * (s * (P1 / t ^ 3) + (1 - s) * (P2 / t ^ 3)) =
            u * P1 + v * P2 := by
          rw [h1s]
          dsimp [s]
          field_simp
        linarith
      have hd_prod : d₁ * d₂ * d₃ ≤ (t * d / 3) ^ 3 := by
        have htd : t * d = D := mul_div_cancel₀ D ht_pos.ne'
        rw [htd]
        have := Erdos1075.Lemma6.am_gm_three hd₁ hd₂ hd₃
        have hD3 : D ^ 3 / 27 = (D / 3) ^ 3 := by ring
        linarith
      have huv_eq : u * v = q ^ 2 * s * (1 - s) := by
        rw [h1s]
        dsimp [s]
        field_simp
      have hPTL_bound : w * (u * P1 + v * P2) + u * v * d₁ * d₂ * d₃ ≤
          w * q * t ^ 3 * (1 / 27 - z / 10) + q ^ 2 * s * (1 - s) * (t * d / 3) ^ 3 := by
        have h1 : w * (u * P1 + v * P2) ≤ w * (q * t ^ 3 * (1 / 27 - z / 10)) :=
          mul_le_mul_of_nonneg_left huP1_vP2 hw
        have h2 : u * v * (d₁ * d₂ * d₃) ≤ u * v * (t * d / 3) ^ 3 :=
          mul_le_mul_of_nonneg_left hd_prod (mul_nonneg hu hv)
        calc w * (u * P1 + v * P2) + u * v * d₁ * d₂ * d₃
            = w * (u * P1 + v * P2) + u * v * (d₁ * d₂ * d₃) := by ring
          _ ≤ w * (q * t ^ 3 * (1 / 27 - z / 10)) + u * v * (t * d / 3) ^ 3 :=
              add_le_add h1 h2
          _ = w * q * t ^ 3 * (1 / 27 - z / 10) +
                q ^ 2 * s * (1 - s) * (t * d / 3) ^ 3 := by
              rw [huv_eq, ← mul_assoc w (q * t ^ 3), ← mul_assoc w q (t ^ 3)]
      have hqt_1 : q * t ^ 3 / 27 ≤ ((1 - w) / 4) ^ 4 := by
        have h := Erdos1075.Lemma6.qt_ineq1 hq_nonneg ht_nonneg
        rwa [show q + t = 1 - w by linarith] at h
      have hqt_2 : q ^ 2 * t ^ 3 / 27 ≤ 4 * ((1 - w) / 5) ^ 5 := by
        have h := Erdos1075.Lemma6.qt_ineq2 hq_nonneg ht_nonneg
        rwa [show q + t = 1 - w by linarith] at h
      set F := (3125 / 256 : ℝ) * w * (1 - w) ^ 4
      have h1_27z : 0 ≤ 1 - 27 * z / 10 := by linarith
      have hterm1 : w * q * t ^ 3 * (1 / 27 - z / 10) ≤
          (5 : ℝ)⁻¹ ^ 5 * (F * (1 - 27 * z / 10)) := by
        have h_eq1 : w * q * t ^ 3 * (1 / 27 - z / 10) =
            w * (q * t ^ 3 / 27) * (1 - 27 * z / 10) := by ring
        have h_eq2 : w * ((1 - w) / 4) ^ 4 * (1 - 27 * z / 10) =
            (5 : ℝ)⁻¹ ^ 5 * (F * (1 - 27 * z / 10)) := by
          dsimp [F]; ring
        rw [h_eq1, ← h_eq2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqt_1 hw) h1_27z
      have hterm2 : q ^ 2 * s * (1 - s) * (t * d / 3) ^ 3 ≤
          (5 : ℝ)⁻¹ ^ 5 * (4 * z * (1 - w) ^ 5) := by
        have h_eq1 : q ^ 2 * s * (1 - s) * (t * d / 3) ^ 3 =
            z * (q ^ 2 * t ^ 3 / 27) := by
          dsimp [z]; ring
        have h_eq2 : z * (4 * ((1 - w) / 5) ^ 5) =
            (5 : ℝ)⁻¹ ^ 5 * (4 * z * (1 - w) ^ 5) := by ring
        rw [h_eq1, ← h_eq2]
        exact mul_le_mul_of_nonneg_left hqt_2 hz0
      have hw1 : w ≤ 1 := by
        calc w ≤ w + (q + t) := le_add_of_nonneg_right (add_nonneg hq_nonneg ht_nonneg)
          _ = w + q + t := (add_assoc w q t).symm
          _ = 1 := hqt1
      have h5_pos : (0 : ℝ) ≤ (5 : ℝ)⁻¹ ^ 5 := by positivity
      have h_end : F * (1 - 27 * z / 10) + 4 * z * (1 - w) ^ 5 ≤ 1 :=
        Erdos1075.Lemma6.lemma6_end_aux hw hw1 hz0 hz14
      have h_sum_terms : w * (u * P1 + v * P2) + u * v * d₁ * d₂ * d₃ ≤
          (5 : ℝ)⁻¹ ^ 5 * (F * (1 - 27 * z / 10) + 4 * z * (1 - w) ^ 5) := by
        have h12 := add_le_add hterm1 hterm2
        have h3 := hPTL_bound.trans h12
        exact h3.trans_eq (mul_add ((5 : ℝ)⁻¹ ^ 5) _ _).symm
      have h_rhs : (5 : ℝ)⁻¹ ^ 5 * (F * (1 - 27 * z / 10) + 4 * z * (1 - w) ^ 5) ≤
          (5 : ℝ)⁻¹ ^ 5 :=
        (mul_le_mul_of_nonneg_left h_end h5_pos).trans_eq (mul_one _)
      exact h_sum_terms.trans h_rhs

private lemma Erdos1075.Lemma6.exists_le_div_card {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∃ k : Fin n, a k ≤ (∑ i : Fin n, a i) / n := by
  have hne : (univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨k, _, hk⟩ := exists_min_image (univ : Finset (Fin n)) a hne
  refine ⟨k, ?_⟩
  have hsum : (n : ℝ) * a k ≤ ∑ i : Fin n, a i := by
    calc (n : ℝ) * a k = ∑ _i : Fin n, a k := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, a i := sum_le_sum fun i hi => hk i hi
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)

private lemma Erdos1075.Lemma6.deriv_bound_aux {w u v c B bk A' D P2_coeff : ℝ}
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hbk0 : 0 ≤ bk) (hbk : bk ≤ B) (hA' : 0 ≤ A') (hD : 0 ≤ D)
    (hsum : w + (u + v) + (A' + B + c + D) ≤ 1)
    (hP2 : P2_coeff ≤ B * (A' + c + D)) :
    w * (u * ((bk + c) * (B - bk + D)) + v * P2_coeff) ≤ 1 / 24 := by
  set t' := A' + B + c + D
  have ht' : 0 ≤ t' := by linarith
  have h_amgm2 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ z → x * y ≤ z ^ 2 / 4 := by
    intro x y z hx hy hxy
    have h1 : 4 * x * y ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have h2 : (x + y) ^ 2 ≤ z ^ 2 := by nlinarith
    linarith
  have hP1_coeff : (bk + c) * (B - bk + D) ≤ t' ^ 2 / 4 :=
    h_amgm2 (bk + c) (B - bk + D) t' (by linarith) (by linarith) (by dsimp [t']; linarith)
  have hP2_coeff : P2_coeff ≤ t' ^ 2 / 4 :=
    hP2.trans (h_amgm2 B (A' + c + D) t' hB (by linarith) (by dsimp [t']; linarith))
  have h1 : u * ((bk + c) * (B - bk + D)) + v * P2_coeff ≤ (u + v) * (t' ^ 2 / 4) := by
    have ha := mul_le_mul_of_nonneg_left hP1_coeff hu
    have hb := mul_le_mul_of_nonneg_left hP2_coeff hv
    linarith
  have h2 : w * (u + v) ≤ ((w + (u + v)) / 2) ^ 2 := by
    nlinarith [sq_nonneg (w - (u + v))]
  have h3 : (w + (u + v)) * t' ≤ 1 / 4 := by
    have := h_amgm2 (w + (u + v)) t' 1 (by linarith) ht' hsum
    linarith
  have h4 : w * (u + v) * (t' ^ 2 / 4) ≤ 1 / 256 := by
    have ht'2 : 0 ≤ t' ^ 2 / 4 := by positivity
    calc w * (u + v) * (t' ^ 2 / 4)
        ≤ ((w + (u + v)) / 2) ^ 2 * (t' ^ 2 / 4) := mul_le_mul_of_nonneg_right h2 ht'2
      _ = ((w + (u + v)) * t' / 4) ^ 2 := by ring
      _ ≤ ((1 / 4 : ℝ) / 4) ^ 2 := by
          have h_le : (w + (u + v)) * t' / 4 ≤ (1 / 4 : ℝ) / 4 := by linarith
          have h_nonneg : 0 ≤ (w + (u + v)) * t' / 4 :=
            div_nonneg (mul_nonneg (by linarith) ht') (by norm_num)
          nlinarith
      _ = 1 / 256 := by norm_num
  have h5 : w * (u * ((bk + c) * (B - bk + D)) + v * P2_coeff) ≤
      w * ((u + v) * (t' ^ 2 / 4)) := mul_le_mul_of_nonneg_left h1 hw
  linarith

private lemma Erdos1075.Lemma6.prop2_poly_bound {n : ℕ} [NeZero n] (hn : 2 ≤ n) (w u v c : ℝ) (d : Fin 3 → ℝ)
    (a b : Fin n → ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hd : ∀ j, 0 ≤ d j) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsum : w + u + v + (∑ i, a i) + (∑ i, b i) + c + (∑ j, d j) = 1)
    (hL5 : Erdos1075.Lemma6.Lemma5Hyp n) :
    let A := ∑ i, a i
    let B := ∑ i, b i
    let D := ∑ j, d j
    let P1_cyc := ∑ i : Fin n, a i * (b i + c) * (B - b i + D)
    let P2_cyc := ∑ i : Fin n, b i * (a (i + 1) + c) * (A - a (i + 1) + D)
    w * (u * P1_cyc + v * P2_cyc) + u * v * ∏ j, d j ≤
      (5 : ℝ)⁻¹ ^ 5 + 1 / (24 * (n : ℝ)) := by
  intro A B D P1_cyc P2_cyc
  have hn_pos : 0 < n := by omega
  have hA_nonneg : 0 ≤ A := sum_nonneg fun i _ => ha i
  have hB_nonneg : 0 ≤ B := sum_nonneg fun i _ => hb i
  have hD_nonneg : 0 ≤ D := sum_nonneg fun j _ => hd j
  have hA_le : A ≤ 1 := by linarith
  obtain ⟨k, hk⟩ := Erdos1075.Lemma6.exists_le_div_card hn_pos a
  have hak_nonneg : 0 ≤ a k := ha k
  have hak_le_n : a k ≤ 1 / (n : ℝ) := by
    calc a k ≤ A / n := hk
      _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hA_le (Nat.cast_nonneg n)
  have hak_le_half : a k ≤ 1 / 2 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  set r := 1 - a k
  have hr_pos : 0 < r := by linarith
  have hr_le : r ≤ 1 := by linarith
  set A' := ∑ i ∈ univ.erase k, a i
  have hA'_eq : A' = A - a k := by
    have := add_sum_erase (univ : Finset (Fin n)) a (mem_univ k)
    linarith
  have hA'_nonneg : 0 ≤ A' := sum_nonneg fun i _ => ha i
  set a_del : Fin n → ℝ := fun i => if i = k then 0 else a i
  have h_adel_sum : ∑ i : Fin n, a_del i = A' := by
    rw [← add_sum_erase (univ : Finset (Fin n)) a_del (mem_univ k)]
    simp only [a_del, ↓reduceIte, zero_add]
    refine sum_congr rfl fun i hi => ?_
    simp [(mem_erase.mp hi).1]
  
  let toFin : ℕ → Fin n := fun j => ⟨j % n, Nat.mod_lt j hn_pos⟩
  have h_toFin_val : ∀ j : Fin n, toFin j.val = j := fun j =>
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  set a' : ℕ → ℝ := fun j => if j = 0 ∨ n ≤ j then 0 else a (k + toFin j)
  set b' : ℕ → ℝ := fun j => if n ≤ j then 0 else b (k + toFin j)
  have ha'_nonneg : ∀ j, 0 ≤ a' j := fun j => by
    dsimp [a']; split_ifs <;> [exact le_refl 0; exact ha _]
  have hb'_nonneg : ∀ j, 0 ≤ b' j := fun j => by
    dsimp [b']; split_ifs <;> [exact le_refl 0; exact hb _]
  have ha'n : a' n = 0 := by dsimp [a']; simp
  have h_a'_sum : ∑ j ∈ range n, a' j = A' := by
    rw [← h_adel_sum]
    have h1 : ∑ j ∈ range n, a' j = ∑ j : Fin n, a_del (k + j) := by
      have h_eq : ∑ j : Fin n, a_del (k + j) = ∑ j : Fin n, a_del (k + toFin j.val) := by
        refine sum_congr rfl fun j _ => ?_
        rw [h_toFin_val]
      rw [h_eq, Fin.sum_univ_eq_sum_range (fun j => a_del (k + toFin j))]
      refine sum_congr rfl fun j hj => ?_
      have hjn : j < n := mem_range.mp hj
      have hj_not : ¬ (n ≤ j) := not_le.mpr hjn
      dsimp [a', a_del]
      by_cases hj0 : j = 0
      · simp [hj0, toFin]
      · have hkj : k + toFin j ≠ k := by
          intro h
          have h0 : toFin j = 0 := by
            have := congrArg (fun x => x - k) h
            simpa using this
          have hmod : j % n = 0 := by simpa [toFin, Fin.ext_iff] using h0
          rw [Nat.mod_eq_of_lt hjn] at hmod
          exact hj0 hmod
        simp [hj0, hj_not, hkj]
    rw [h1]
    exact Fintype.sum_equiv (Equiv.addLeft k) _ a_del fun _ => rfl
  have h_b'_sum : ∑ j ∈ range n, b' j = B := by
    have h1 : ∑ j ∈ range n, b' j = ∑ j : Fin n, b (k + j) := by
      have h_eq : ∑ j : Fin n, b (k + j) = ∑ j : Fin n, b (k + toFin j.val) := by
        refine sum_congr rfl fun j _ => ?_
        rw [h_toFin_val]
      rw [h_eq, Fin.sum_univ_eq_sum_range (fun j => b (k + toFin j))]
      refine sum_congr rfl fun j hj => ?_
      have hjn : j < n := mem_range.mp hj
      dsimp [b']
      simp [not_le.mpr hjn]
    rw [h1]
    exact Fintype.sum_equiv (Equiv.addLeft k) _ b fun _ => rfl
  set P1_del := ∑ i ∈ range n, a' i * (b' i + c) * (B - b' i + D)
  set P2_del := ∑ i ∈ range n, b' i * (a' (i + 1) + c) * (A' - a' (i + 1) + D)
  have hP1_del_eq : P1_del = ∑ i ∈ univ.erase k, a i * (b i + c) * (B - b i + D) := by
    have h_adel : ∑ i ∈ univ.erase k, a i * (b i + c) * (B - b i + D) =
        ∑ i : Fin n, a_del i * (b i + c) * (B - b i + D) := by
      rw [← add_sum_erase (univ : Finset (Fin n))
          (fun i => a_del i * (b i + c) * (B - b i + D)) (mem_univ k)]
      simp only [a_del, ↓reduceIte, zero_mul, zero_add]
      refine sum_congr rfl fun i hi => ?_
      simp [(mem_erase.mp hi).1]
    rw [h_adel]
    have h_shift : ∑ i : Fin n, a_del i * (b i + c) * (B - b i + D) =
        ∑ j : Fin n, a_del (k + j) * (b (k + j) + c) * (B - b (k + j) + D) :=
      (Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ => rfl).symm
    have h_eq : ∑ j : Fin n, a_del (k + j) * (b (k + j) + c) * (B - b (k + j) + D) =
        ∑ j : Fin n, a_del (k + toFin j.val) * (b (k + toFin j.val) + c) *
          (B - b (k + toFin j.val) + D) := by
      refine sum_congr rfl fun j _ => ?_
      rw [h_toFin_val]
    dsimp only [P1_del]
    rw [h_shift, h_eq, Fin.sum_univ_eq_sum_range (fun j =>
      a_del (k + toFin j) * (b (k + toFin j) + c) * (B - b (k + toFin j) + D))]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j < n := mem_range.mp hj
    have hj_not : ¬ (n ≤ j) := not_le.mpr hjn
    dsimp [a', b', a_del]
    by_cases hj0 : j = 0
    · simp [hj0, toFin]
    · have hkj : k + toFin j ≠ k := by
        intro h
        have h0 : toFin j = 0 := by
          have := congrArg (fun x => x - k) h
          simpa using this
        have hmod : j % n = 0 := by simpa [toFin, Fin.ext_iff] using h0
        rw [Nat.mod_eq_of_lt hjn] at hmod
        exact hj0 hmod
      simp [hj0, hj_not, hkj]
  have hP2_del_eq : P2_del =
      ∑ i : Fin n, b i * (a_del (i + 1) + c) * (A' - a_del (i + 1) + D) := by
    have h_shift : ∑ i : Fin n, b i * (a_del (i + 1) + c) * (A' - a_del (i + 1) + D) =
        ∑ j : Fin n, b (k + j) * (a_del (k + j + 1) + c) *
          (A' - a_del (k + j + 1) + D) :=
      (Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ => rfl).symm
    have h_eq : ∑ j : Fin n, b (k + j) * (a_del (k + j + 1) + c) *
          (A' - a_del (k + j + 1) + D) =
        ∑ j : Fin n, b (k + toFin j.val) * (a_del (k + toFin j.val + 1) + c) *
          (A' - a_del (k + toFin j.val + 1) + D) := by
      refine sum_congr rfl fun j _ => ?_
      rw [h_toFin_val]
    dsimp only [P2_del]
    rw [h_shift, h_eq, Fin.sum_univ_eq_sum_range (fun j =>
      b (k + toFin j) * (a_del (k + toFin j + 1) + c) *
        (A' - a_del (k + toFin j + 1) + D))]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j < n := mem_range.mp hj
    have hj_not : ¬ (n ≤ j) := not_le.mpr hjn
    have hb_eq : b' j = b (k + toFin j) := by dsimp [b']; simp [hj_not]
    have ha_eq : a' (j + 1) = a_del (k + toFin j + 1) := by
      dsimp [a', a_del]
      by_cases hj1 : j + 1 = n
      · have h_cast : toFin j + 1 = 0 := by
          ext; simp [toFin, Fin.val_add, Nat.mod_eq_of_lt hjn, hj1]
        have h_add : k + toFin j + 1 = k := by
          rw [add_assoc, h_cast, add_zero]
        simp [hj1, h_add]
      · have hj1_lt : j + 1 < n := lt_of_le_of_ne hjn (fun h => hj1 h)
        have hj1_not : ¬ (n ≤ j + 1) := not_le.mpr hj1_lt
        have hj1_ne0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
        have h_cast : toFin (j + 1) = toFin j + 1 := by
          ext
          simp [toFin, Fin.val_add, Nat.mod_eq_of_lt hjn, Nat.mod_eq_of_lt hj1_lt]
        have hkj : k + toFin j + 1 ≠ k := by
          intro h
          have h0 : toFin j + 1 = 0 := by
            have := congrArg (fun x => x - k) h
            simpa [add_assoc] using this
          have hval : (toFin j + 1).val = 0 := by simp [h0]
          rw [← h_cast] at hval
          simp only [toFin, Nat.mod_eq_of_lt hj1_lt] at hval
          exact hj1_ne0 hval
        have h_ne0 : toFin j + 1 ≠ 0 := fun h => hkj (by rw [add_assoc, h, add_zero])
        simp [hj1_not, add_assoc, h_cast, h_ne0]
    rw [hb_eq, ha_eq]
  
  have h_del_bound : w * (u * P1_del + v * P2_del) + u * v * ∏ j, d j ≤ (5 : ℝ)⁻¹ ^ 5 := by
    have hd_prod : ∏ j : Fin 3, d j = d 0 * d 1 * d 2 := by
      simp [Fin.prod_univ_three, mul_assoc]
    have hD_eq : D = d 0 + d 1 + d 2 := by
      dsimp [D]; simp [Fin.sum_univ_three, add_assoc]
    have hsum_scaled : w / r + u / r + v / r + (∑ j ∈ range n, a' j / r) +
        (∑ j ∈ range n, b' j / r) + c / r + (d 0 / r + d 1 / r + d 2 / r) = 1 := by
      simp only [← sum_div, h_a'_sum, h_b'_sum]
      have h_d_div : d 0 / r + d 1 / r + d 2 / r = D / r := by
        rw [← add_div, ← add_div, ← hD_eq]
      rw [h_d_div]
      have : w + u + v + A' + B + c + D = r := by linarith
      rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
      rw [this, div_self hr_pos.ne']
    have hL6 := Erdos1075.Lemma6.lemma6_poly (by omega : 1 ≤ n) (w / r) (u / r) (v / r) (c / r)
      (d 0 / r) (d 1 / r) (d 2 / r) (fun j => a' j / r) (fun j => b' j / r)
      (div_nonneg hw hr_pos.le) (div_nonneg hu hr_pos.le) (div_nonneg hv hr_pos.le)
      (div_nonneg hc hr_pos.le) (div_nonneg (hd 0) hr_pos.le)
      (div_nonneg (hd 1) hr_pos.le) (div_nonneg (hd 2) hr_pos.le)
      (fun j => div_nonneg (ha'_nonneg j) hr_pos.le)
      (fun j => div_nonneg (hb'_nonneg j) hr_pos.le)
      (by simp [ha'n]) hsum_scaled hL5
    have h_scale_eq : (w / r) * ((u / r) * (∑ i ∈ range n, (a' i / r) * (b' i / r + c / r) *
          ((∑ j ∈ range n, b' j / r) - b' i / r + (d 0 / r + d 1 / r + d 2 / r))) +
        (v / r) * (∑ i ∈ range n, (b' i / r) * (a' (i + 1) / r + c / r) *
          ((∑ j ∈ range n, a' j / r) - a' (i + 1) / r + (d 0 / r + d 1 / r + d 2 / r)))) +
        (u / r) * (v / r) * (d 0 / r) * (d 1 / r) * (d 2 / r) =
        (w * (u * P1_del + v * P2_del) + u * v * ∏ j, d j) / r ^ 5 := by
      have h_a'_div : ∑ j ∈ range n, a' j / r = A' / r := by rw [← Finset.sum_div, h_a'_sum]
      have h_b'_div : ∑ j ∈ range n, b' j / r = B / r := by rw [← Finset.sum_div, h_b'_sum]
      rw [h_a'_div, h_b'_div, hd_prod]
      have h1 : ∑ i ∈ range n, (a' i / r) * (b' i / r + c / r) *
          (B / r - b' i / r + (d 0 / r + d 1 / r + d 2 / r)) = P1_del / r ^ 3 := by
        conv_rhs => dsimp only [P1_del]; rw [Finset.sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [hD_eq]; field_simp
      have h2 : ∑ i ∈ range n, (b' i / r) * (a' (i + 1) / r + c / r) *
          (A' / r - a' (i + 1) / r + (d 0 / r + d 1 / r + d 2 / r)) = P2_del / r ^ 3 := by
        conv_rhs => dsimp only [P2_del]; rw [Finset.sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [hD_eq]; field_simp
      rw [h1, h2]
      field_simp
    rw [h_scale_eq, div_le_iff₀ (pow_pos hr_pos 5)] at hL6
    have hr5 : r ^ 5 ≤ 1 := pow_le_one₀ hr_pos.le hr_le
    nlinarith [show (0 : ℝ) ≤ (5 : ℝ)⁻¹ ^ 5 by positivity]
  
  have hP1_diff : P1_cyc - P1_del = a k * ((b k + c) * (B - b k + D)) := by
    rw [hP1_del_eq]
    have := add_sum_erase (univ : Finset (Fin n))
      (fun i => a i * (b i + c) * (B - b i + D)) (mem_univ k)
    linarith
  have hP2_diff : P2_cyc - P2_del = a k * (b (k - 1) * (A' + D) +
      ∑ i ∈ univ.erase (k - 1), b i * (a_del (i + 1) + c)) := by
    rw [hP2_del_eq]
    dsimp only [P2_cyc]
    rw [← sum_sub_distrib]
    have hsplit : ∑ i : Fin n, (b i * (a (i + 1) + c) * (A - a (i + 1) + D) -
        b i * (a_del (i + 1) + c) * (A' - a_del (i + 1) + D)) =
        (b (k - 1) * (a ((k - 1) + 1) + c) * (A - a ((k - 1) + 1) + D) -
          b (k - 1) * (a_del ((k - 1) + 1) + c) * (A' - a_del ((k - 1) + 1) + D)) +
        ∑ i ∈ univ.erase (k - 1),
          (b i * (a (i + 1) + c) * (A - a (i + 1) + D) -
            b i * (a_del (i + 1) + c) * (A' - a_del (i + 1) + D)) :=
      (add_sum_erase (univ : Finset (Fin n)) _ (mem_univ (k - 1))).symm
    rw [hsplit]
    have hk1 : (k - 1) + 1 = k := sub_add_cancel k 1
    have hterm_k1 : b (k - 1) * (a ((k - 1) + 1) + c) * (A - a ((k - 1) + 1) + D) -
        b (k - 1) * (a_del ((k - 1) + 1) + c) * (A' - a_del ((k - 1) + 1) + D) =
        a k * (b (k - 1) * (A' + D)) := by
      rw [hk1]
      simp only [a_del, ↓reduceIte]
      rw [hA'_eq]
      ring
    have hterm_other : ∑ i ∈ univ.erase (k - 1),
        (b i * (a (i + 1) + c) * (A - a (i + 1) + D) -
          b i * (a_del (i + 1) + c) * (A' - a_del (i + 1) + D)) =
        a k * ∑ i ∈ univ.erase (k - 1), b i * (a_del (i + 1) + c) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi1 : i + 1 ≠ k := by
        intro h
        exact (mem_erase.mp hi).1 (by rw [← h]; exact (add_sub_cancel_right i 1).symm)
      simp only [a_del, hi1, ↓reduceIte]
      rw [hA'_eq]
      ring
    rw [hterm_k1, hterm_other, ← mul_add]
  
  have hwqt' : w + (u + v) + (A' + B + c + D) ≤ 1 := by linarith
  have h_b_le_B : b k ≤ B := single_le_sum (fun i _ => hb i) (mem_univ k)
  have hP2_sum_le : b (k - 1) * (A' + D) +
      ∑ i ∈ univ.erase (k - 1), b i * (a_del (i + 1) + c) ≤ B * (A' + c + D) := by
    have h_each : ∀ i ∈ univ.erase (k - 1),
        b i * (a_del (i + 1) + c) ≤ b i * (A' + c + D) := by
      intro i _
      have ha_le : a_del (i + 1) ≤ A' := by
        rw [← h_adel_sum]
        exact single_le_sum
          (fun j _ => by dsimp [a_del]; split_ifs <;> [exact le_refl 0; exact ha j])
          (mem_univ (i + 1))
      exact mul_le_mul_of_nonneg_left (by linarith) (hb i)
    have h_k1 : b (k - 1) * (A' + D) ≤ b (k - 1) * (A' + c + D) :=
      mul_le_mul_of_nonneg_left (by linarith) (hb (k - 1))
    calc b (k - 1) * (A' + D) + ∑ i ∈ univ.erase (k - 1), b i * (a_del (i + 1) + c)
        ≤ b (k - 1) * (A' + c + D) + ∑ i ∈ univ.erase (k - 1), b i * (A' + c + D) :=
          add_le_add h_k1 (sum_le_sum h_each)
      _ = (b (k - 1) + ∑ i ∈ univ.erase (k - 1), b i) * (A' + c + D) := by
          rw [← sum_mul]; ring
      _ = B * (A' + c + D) := by
          rw [add_sum_erase (univ : Finset (Fin n)) b (mem_univ (k - 1))]
  have h_deriv_bound : w * (u * ((b k + c) * (B - b k + D)) +
      v * (b (k - 1) * (A' + D) +
        ∑ i ∈ univ.erase (k - 1), b i * (a_del (i + 1) + c))) ≤ 1 / 24 :=
    Erdos1075.Lemma6.deriv_bound_aux hw hu hv hc hB_nonneg (hb k) h_b_le_B hA'_nonneg hD_nonneg hwqt' hP2_sum_le
  have h_decomp : w * (u * P1_cyc + v * P2_cyc) + u * v * ∏ j, d j =
      (w * (u * P1_del + v * P2_del) + u * v * ∏ j, d j) +
      a k * (w * (u * ((b k + c) * (B - b k + D)) +
        v * (b (k - 1) * (A' + D) +
          ∑ i ∈ univ.erase (k - 1), b i * (a_del (i + 1) + c)))) := by
    have hP1 : P1_cyc = P1_del + a k * ((b k + c) * (B - b k + D)) := by linarith [hP1_diff]
    have hP2 : P2_cyc = P2_del + a k * (b (k - 1) * (A' + D) +
        ∑ i ∈ univ.erase (k - 1), b i * (a_del (i + 1) + c)) := by linarith [hP2_diff]
    rw [hP1, hP2]
    ring
  rw [h_decomp]
  have h_ak_term : a k * (w * (u * ((b k + c) * (B - b k + D)) +
      v * (b (k - 1) * (A' + D) +
        ∑ i ∈ univ.erase (k - 1), b i * (a_del (i + 1) + c)))) ≤ 1 / (24 * (n : ℝ)) := by
    calc a k * _ ≤ a k * (1 / 24) := mul_le_mul_of_nonneg_left h_deriv_bound hak_nonneg
      _ ≤ (1 / (n : ℝ)) * (1 / 24) := mul_le_mul_of_nonneg_right hak_le_n (by norm_num)
      _ = 1 / (24 * (n : ℝ)) := by ring
  linarith [h_del_bound, h_ak_term]

private abbrev Erdos1075.Graph.Vert (n : ℕ) :=
  Fin n ⊕ Fin n ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin 3
private abbrev Erdos1075.Graph.Vert.A {n : ℕ} (i : Fin n) : Erdos1075.Graph.Vert n := Sum.inl i
private theorem Erdos1075.Graph.Vert.A.inj {n : ℕ} {a b : Fin n}
    (h : @Erdos1075.Graph.Vert.A n a = @Erdos1075.Graph.Vert.A n b) : a = b := by
  simpa [Erdos1075.Graph.Vert.A] using h
private abbrev Erdos1075.Graph.Vert.B {n : ℕ} (i : Fin n) : Erdos1075.Graph.Vert n := Sum.inr (Sum.inl i)
private theorem Erdos1075.Graph.Vert.B.inj {n : ℕ} {a b : Fin n}
    (h : @Erdos1075.Graph.Vert.B n a = @Erdos1075.Graph.Vert.B n b) : a = b := by
  simpa [Erdos1075.Graph.Vert.B] using h
private abbrev Erdos1075.Graph.Vert.C {n : ℕ} : Erdos1075.Graph.Vert n := Sum.inr (Sum.inr (Sum.inl ()))
private abbrev Erdos1075.Graph.Vert.U {n : ℕ} : Erdos1075.Graph.Vert n := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
private abbrev Erdos1075.Graph.Vert.V {n : ℕ} : Erdos1075.Graph.Vert n := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
private abbrev Erdos1075.Graph.Vert.W {n : ℕ} : Erdos1075.Graph.Vert n := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
private abbrev Erdos1075.Graph.Vert.D {n : ℕ} (i : Fin 3) : Erdos1075.Graph.Vert n := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i))))))
private theorem Erdos1075.Graph.Vert.D.inj {n : ℕ} {a b : Fin 3}
    (h : @Erdos1075.Graph.Vert.D n a = @Erdos1075.Graph.Vert.D n b) : a = b := by
  simpa [Erdos1075.Graph.Vert.D] using h
private abbrev Erdos1075.Graph.vertEquiv (n : ℕ) :
    Erdos1075.Graph.Vert n ≃ Fin n ⊕ Fin n ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin 3 := Equiv.refl _
private abbrev Erdos1075.Graph.instFintypeVert (n : ℕ) : Fintype (Erdos1075.Graph.Vert n) :=
  inferInstance


private def Erdos1075.Graph.X1 {n : ℕ} (i : Fin n) : Finset (Erdos1075.Graph.Vert n) :=
  {Erdos1075.Graph.Vert.B i, Erdos1075.Graph.Vert.C}

private def Erdos1075.Graph.Y1 {n : ℕ} (i : Fin n) : Finset (Erdos1075.Graph.Vert n) :=
  ((Finset.univ.erase i).image Erdos1075.Graph.Vert.B) ∪ (Finset.univ.image Erdos1075.Graph.Vert.D)

private def Erdos1075.Graph.H1 (n : ℕ) : Finset (Finset (Erdos1075.Graph.Vert n)) :=
  Finset.univ.biUnion fun i : Fin n =>
    (Erdos1075.Graph.X1 i).biUnion fun x => (Erdos1075.Graph.Y1 i).image fun y => {Erdos1075.Graph.Vert.A i, x, y}

private def Erdos1075.Graph.finSuccMod {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

private def Erdos1075.Graph.X2 {n : ℕ} (i : Fin n) : Finset (Erdos1075.Graph.Vert n) :=
  {Erdos1075.Graph.Vert.A (Erdos1075.Graph.finSuccMod i), Erdos1075.Graph.Vert.C}

private def Erdos1075.Graph.Y2 {n : ℕ} (i : Fin n) : Finset (Erdos1075.Graph.Vert n) :=
  ((Finset.univ.erase (Erdos1075.Graph.finSuccMod i)).image Erdos1075.Graph.Vert.A) ∪ (Finset.univ.image Erdos1075.Graph.Vert.D)

private def Erdos1075.Graph.H2 (n : ℕ) : Finset (Finset (Erdos1075.Graph.Vert n)) :=
  Finset.univ.biUnion fun i : Fin n =>
    (Erdos1075.Graph.X2 i).biUnion fun x => (Erdos1075.Graph.Y2 i).image fun y => {Erdos1075.Graph.Vert.B i, x, y}

private def Erdos1075.Graph.Z (n : ℕ) : Finset (Erdos1075.Graph.Vert n) :=
  Finset.univ.image Erdos1075.Graph.Vert.D

private def Erdos1075.Graph.Gn (n : ℕ) : Finset (Finset (Erdos1075.Graph.Vert n)) :=
  (Erdos1075.Graph.H1 n).image (fun e => insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.U e)) ∪
    (Erdos1075.Graph.H2 n).image (fun e => insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.V e)) ∪
    {insert Erdos1075.Graph.Vert.U (insert Erdos1075.Graph.Vert.V (Erdos1075.Graph.Z n))}

private lemma Erdos1075.Graph.mem_H1_props {n : ℕ} {e : Finset (Erdos1075.Graph.Vert n)} (he : e ∈ Erdos1075.Graph.H1 n) :
    e.card = 3 ∧ Erdos1075.Graph.Vert.W ∉ e ∧ Erdos1075.Graph.Vert.U ∉ e ∧ Erdos1075.Graph.Vert.V ∉ e := by
  simp only [Erdos1075.Graph.H1, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
  rcases he with ⟨i, x, hx, y, hy, rfl⟩
  have hAx : Erdos1075.Graph.Vert.A i ≠ x := by
    simp only [Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  have hAy : Erdos1075.Graph.Vert.A i ≠ y := by
    simp only [Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and] at hy
    rcases hy with ⟨j, _, rfl⟩ | ⟨j, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  have hxy : x ≠ y := by
    simp only [Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and, and_true] at hy
    rcases hx with rfl | rfl <;> rcases hy with ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Ne.symm hj]
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.mem_singleton.not.mpr hxy
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hAx, hAy]
  · simp only [Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D], ?_, ?_⟩
    · rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · rcases hy with ⟨j, _, rfl⟩ | ⟨j, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  · simp only [Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D], ?_, ?_⟩
    · rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · rcases hy with ⟨j, _, rfl⟩ | ⟨j, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  · simp only [Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D], ?_, ?_⟩
    · rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · rcases hy with ⟨j, _, rfl⟩ | ⟨j, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]

private lemma Erdos1075.Graph.mem_H2_props {n : ℕ} {e : Finset (Erdos1075.Graph.Vert n)} (he : e ∈ Erdos1075.Graph.H2 n) :
    e.card = 3 ∧ Erdos1075.Graph.Vert.W ∉ e ∧ Erdos1075.Graph.Vert.U ∉ e ∧ Erdos1075.Graph.Vert.V ∉ e := by
  simp only [Erdos1075.Graph.H2, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
  rcases he with ⟨i, x, hx, y, hy, rfl⟩
  have hBx : Erdos1075.Graph.Vert.B i ≠ x := by
    simp only [Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  have hBy : Erdos1075.Graph.Vert.B i ≠ y := by
    simp only [Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and] at hy
    rcases hy with ⟨j, _, rfl⟩ | ⟨j, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  have hxy : x ≠ y := by
    simp only [Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and, and_true] at hy
    rcases hx with rfl | rfl <;> rcases hy with ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Ne.symm hj]
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.mem_singleton.not.mpr hxy
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hBx, hBy]
  · simp only [Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D], ?_, ?_⟩
    · rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · rcases hy with ⟨j, _, rfl⟩ | ⟨j, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  · simp only [Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D], ?_, ?_⟩
    · rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · rcases hy with ⟨j, _, rfl⟩ | ⟨j, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
  · simp only [Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D], ?_, ?_⟩
    · rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    · rcases hy with ⟨j, _, rfl⟩ | ⟨j, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]

private lemma Erdos1075.Graph.isUniform_Gn (n : ℕ) : (Erdos1075.Graph.Gn n).IsUniform 5 := by
  intro e he
  simp only [Erdos1075.Graph.Gn, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at he
  rcases he with (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩) | rfl
  · obtain ⟨hcard, hW, hU, _⟩ := Erdos1075.Graph.mem_H1_props he₁
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hU, hcard]
    simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hW]
  · obtain ⟨hcard, hW, _, hV⟩ := Erdos1075.Graph.mem_H2_props he₂
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hV, hcard]
    simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hW]
  · have hZ : (Erdos1075.Graph.Z n).card = 3 := by
      rw [Erdos1075.Graph.Z, Finset.card_image_of_injective _ (fun _ _ h => Erdos1075.Graph.Vert.D.inj h), Finset.card_fin]
    have hUZ : Erdos1075.Graph.Vert.U ∉ Erdos1075.Graph.Z n := by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Erdos1075.Graph.Z]
    have hVZ : Erdos1075.Graph.Vert.V ∉ Erdos1075.Graph.Z n := by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Erdos1075.Graph.Z]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hVZ, hZ]
    simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hUZ]

private def Erdos1075.Graph.P1_cyc {n : ℕ} (w : Erdos1075.Graph.Vert n → ℝ) : ℝ :=
  ∑ i : Fin n, w (Erdos1075.Graph.Vert.A i) * (w (Erdos1075.Graph.Vert.B i) + w Erdos1075.Graph.Vert.C) *
    ((∑ j : Fin n, w (Erdos1075.Graph.Vert.B j)) - w (Erdos1075.Graph.Vert.B i) + ∑ j : Fin 3, w (Erdos1075.Graph.Vert.D j))

private def Erdos1075.Graph.P2_cyc {n : ℕ} (w : Erdos1075.Graph.Vert n → ℝ) : ℝ :=
  ∑ i : Fin n, w (Erdos1075.Graph.Vert.B i) * (w (Erdos1075.Graph.Vert.A (Erdos1075.Graph.finSuccMod i)) + w Erdos1075.Graph.Vert.C) *
    ((∑ j : Fin n, w (Erdos1075.Graph.Vert.A j)) - w (Erdos1075.Graph.Vert.A (Erdos1075.Graph.finSuccMod i)) + ∑ j : Fin 3, w (Erdos1075.Graph.Vert.D j))

private def Erdos1075.Graph.P_Gn {n : ℕ} (w : Erdos1075.Graph.Vert n → ℝ) : ℝ :=
  w Erdos1075.Graph.Vert.W * (w Erdos1075.Graph.Vert.U * Erdos1075.Graph.P1_cyc w + w Erdos1075.Graph.Vert.V * Erdos1075.Graph.P2_cyc w) + w Erdos1075.Graph.Vert.U * w Erdos1075.Graph.Vert.V * ∏ j : Fin 3, w (Erdos1075.Graph.Vert.D j)

private lemma Erdos1075.Graph.sum_H1_eq {n : ℕ} (w : Erdos1075.Graph.Vert n → ℝ) :
    ∑ e ∈ Erdos1075.Graph.H1 n, ∏ v ∈ e, w v = Erdos1075.Graph.P1_cyc w := by
  have hdisj_i : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i : Fin n => (Erdos1075.Graph.X1 i).biUnion fun x =>
        (Erdos1075.Graph.Y1 i).image fun y => ({Erdos1075.Graph.Vert.A i, x, y} : Finset (Erdos1075.Graph.Vert n))) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_biUnion, Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases he₂ with ⟨x₂, hx₂, y₂, hy₂, h_eq⟩
    have hmem : Erdos1075.Graph.Vert.A i ∈ ({Erdos1075.Graph.Vert.A j, x₂, y₂} : Finset (Erdos1075.Graph.Vert n)) := by
      rw [h_eq]
      simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact hij (Erdos1075.Graph.Vert.A.inj h)
    · simp only [Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx₂
      rcases hx₂ with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
    · simp only [Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, true_and] at hy₂
      rcases hy₂ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
  rw [Erdos1075.Graph.H1, Finset.sum_biUnion hdisj_i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdisj_x : Set.PairwiseDisjoint (Erdos1075.Graph.X1 i : Set (Erdos1075.Graph.Vert n))
      (fun x => (Erdos1075.Graph.Y1 i).image fun y => ({Erdos1075.Graph.Vert.A i, x, y} : Finset (Erdos1075.Graph.Vert n))) := by
    intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨y₁, hy₁, rfl⟩
    rcases he₂ with ⟨y₂, hy₂, h_eq⟩
    have hmem : x₁ ∈ ({Erdos1075.Graph.Vert.A i, x₂, y₂} : Finset (Erdos1075.Graph.Vert n)) := by
      rw [h_eq]
      simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · simp only [Finset.mem_coe, Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx₁
      rcases hx₁ with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
    · exact hne h
    · simp only [Finset.mem_coe, Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx₁
      simp only [Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, true_and, and_true] at hy₂
      rcases hx₁ with rfl | rfl <;> rcases hy₂ with ⟨k, hk, rfl⟩ | ⟨k, rfl⟩
      · exact hk (Erdos1075.Graph.Vert.B.inj h).symm
      · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
      · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
      · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
  rw [Finset.sum_biUnion hdisj_x]
  have h_sum_x : ∑ x ∈ Erdos1075.Graph.X1 i,
      ∑ e ∈ (Erdos1075.Graph.Y1 i).image (fun y => ({Erdos1075.Graph.Vert.A i, x, y} : Finset (Erdos1075.Graph.Vert n))),
        ∏ v ∈ e, w v =
      ∑ x ∈ Erdos1075.Graph.X1 i, w (Erdos1075.Graph.Vert.A i) * w x * ∑ y ∈ Erdos1075.Graph.Y1 i, w y := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hinj_y : Set.InjOn (fun y => ({Erdos1075.Graph.Vert.A i, x, y} : Finset (Erdos1075.Graph.Vert n))) (Erdos1075.Graph.Y1 i) := by
      intro y₁ hy₁ y₂ hy₂ h_eq
      have hmem : y₁ ∈ ({Erdos1075.Graph.Vert.A i, x, y₂} : Finset (Erdos1075.Graph.Vert n)) := by
        dsimp only at h_eq
        rw [← h_eq]
        simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · simp only [Finset.mem_coe, Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true] at hy₁
        rcases hy₁ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
      · simp only [Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_coe, Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true] at hy₁
        rcases hx with rfl | rfl <;> rcases hy₁ with ⟨k, hk, rfl⟩ | ⟨k, rfl⟩
        · exact (hk (Erdos1075.Graph.Vert.B.inj h)).elim
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
      · exact h
    rw [Finset.sum_image hinj_y]
    have h_prod : ∑ y ∈ Erdos1075.Graph.Y1 i, ∏ v ∈ ({Erdos1075.Graph.Vert.A i, x, y} : Finset (Erdos1075.Graph.Vert n)), w v =
        ∑ y ∈ Erdos1075.Graph.Y1 i, w (Erdos1075.Graph.Vert.A i) * w x * w y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hAx : Erdos1075.Graph.Vert.A i ≠ x := by
        simp only [Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      have hAy : Erdos1075.Graph.Vert.A i ≠ y := by
        simp only [Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true] at hy
        rcases hy with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      have hxy : x ≠ y := by
        simp only [Erdos1075.Graph.X1, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Erdos1075.Graph.Y1, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true] at hy
        rcases hx with rfl | rfl <;> rcases hy with ⟨k, hk, rfl⟩ | ⟨k, rfl⟩
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Ne.symm hk]
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      rw [Finset.prod_insert (by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hAx, hAy]),
        Finset.prod_insert (Finset.mem_singleton.not.mpr hxy), Finset.prod_singleton]
      ring
    rw [h_prod, ← Finset.mul_sum]
  rw [h_sum_x]
  have hX1 : ∑ x ∈ Erdos1075.Graph.X1 i, w x = w (Erdos1075.Graph.Vert.B i) + w Erdos1075.Graph.Vert.C := by
    rw [Erdos1075.Graph.X1, Finset.sum_pair (by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D])]
  have hY1 : ∑ y ∈ Erdos1075.Graph.Y1 i, w y =
      (∑ j : Fin n, w (Erdos1075.Graph.Vert.B j)) - w (Erdos1075.Graph.Vert.B i) + ∑ j : Fin 3, w (Erdos1075.Graph.Vert.D j) := by
    rw [Erdos1075.Graph.Y1, Finset.sum_union]
    · rw [Finset.sum_image (fun _ _ _ _ h => Erdos1075.Graph.Vert.B.inj h),
        Finset.sum_image (fun _ _ _ _ h => Erdos1075.Graph.Vert.D.inj h)]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    · rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_image] at hy₁ hy₂
      rcases hy₁ with ⟨_, _, rfl⟩
      rcases hy₂ with ⟨_, _, h⟩
      simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
  calc ∑ x ∈ Erdos1075.Graph.X1 i, w (Erdos1075.Graph.Vert.A i) * w x * ∑ y ∈ Erdos1075.Graph.Y1 i, w y
      = w (Erdos1075.Graph.Vert.A i) * (∑ x ∈ Erdos1075.Graph.X1 i, w x) * ∑ y ∈ Erdos1075.Graph.Y1 i, w y := by
        rw [← Finset.sum_mul]
        congr 1
        rw [← Finset.mul_sum]
    _ = w (Erdos1075.Graph.Vert.A i) * (w (Erdos1075.Graph.Vert.B i) + w Erdos1075.Graph.Vert.C) *
        ((∑ j : Fin n, w (Erdos1075.Graph.Vert.B j)) - w (Erdos1075.Graph.Vert.B i) + ∑ j : Fin 3, w (Erdos1075.Graph.Vert.D j)) := by
      rw [hX1, hY1]

private lemma Erdos1075.Graph.sum_H2_eq {n : ℕ} (w : Erdos1075.Graph.Vert n → ℝ) :
    ∑ e ∈ Erdos1075.Graph.H2 n, ∏ v ∈ e, w v = Erdos1075.Graph.P2_cyc w := by
  have hdisj_i : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i : Fin n => (Erdos1075.Graph.X2 i).biUnion fun x =>
        (Erdos1075.Graph.Y2 i).image fun y => ({Erdos1075.Graph.Vert.B i, x, y} : Finset (Erdos1075.Graph.Vert n))) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_biUnion, Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases he₂ with ⟨x₂, hx₂, y₂, hy₂, h_eq⟩
    have hmem : Erdos1075.Graph.Vert.B i ∈ ({Erdos1075.Graph.Vert.B j, x₂, y₂} : Finset (Erdos1075.Graph.Vert n)) := by
      rw [h_eq]
      simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact hij (Erdos1075.Graph.Vert.B.inj h)
    · simp only [Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx₂
      rcases hx₂ with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
    · simp only [Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, true_and] at hy₂
      rcases hy₂ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
  rw [Erdos1075.Graph.H2, Finset.sum_biUnion hdisj_i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdisj_x : Set.PairwiseDisjoint (Erdos1075.Graph.X2 i : Set (Erdos1075.Graph.Vert n))
      (fun x => (Erdos1075.Graph.Y2 i).image fun y => ({Erdos1075.Graph.Vert.B i, x, y} : Finset (Erdos1075.Graph.Vert n))) := by
    intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨y₁, hy₁, rfl⟩
    rcases he₂ with ⟨y₂, hy₂, h_eq⟩
    have hmem : x₁ ∈ ({Erdos1075.Graph.Vert.B i, x₂, y₂} : Finset (Erdos1075.Graph.Vert n)) := by
      rw [h_eq]
      simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · simp only [Finset.mem_coe, Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx₁
      rcases hx₁ with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
    · exact hne h
    · simp only [Finset.mem_coe, Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx₁
      simp only [Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, true_and, and_true] at hy₂
      rcases hx₁ with rfl | rfl <;> rcases hy₂ with ⟨k, hk, rfl⟩ | ⟨k, rfl⟩
      · exact hk (Erdos1075.Graph.Vert.A.inj h).symm
      · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
      · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
      · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
  rw [Finset.sum_biUnion hdisj_x]
  have h_sum_x : ∑ x ∈ Erdos1075.Graph.X2 i,
      ∑ e ∈ (Erdos1075.Graph.Y2 i).image (fun y => ({Erdos1075.Graph.Vert.B i, x, y} : Finset (Erdos1075.Graph.Vert n))),
        ∏ v ∈ e, w v =
      ∑ x ∈ Erdos1075.Graph.X2 i, w (Erdos1075.Graph.Vert.B i) * w x * ∑ y ∈ Erdos1075.Graph.Y2 i, w y := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hinj_y : Set.InjOn (fun y => ({Erdos1075.Graph.Vert.B i, x, y} : Finset (Erdos1075.Graph.Vert n))) (Erdos1075.Graph.Y2 i) := by
      intro y₁ hy₁ y₂ hy₂ h_eq
      have hmem : y₁ ∈ ({Erdos1075.Graph.Vert.B i, x, y₂} : Finset (Erdos1075.Graph.Vert n)) := by
        dsimp only at h_eq
        rw [← h_eq]
        simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · simp only [Finset.mem_coe, Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true] at hy₁
        rcases hy₁ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
      · simp only [Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_coe, Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true] at hy₁
        rcases hx with rfl | rfl <;> rcases hy₁ with ⟨k, hk, rfl⟩ | ⟨k, rfl⟩
        · exact (hk (Erdos1075.Graph.Vert.A.inj h)).elim
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
      · exact h
    rw [Finset.sum_image hinj_y]
    have h_prod : ∑ y ∈ Erdos1075.Graph.Y2 i, ∏ v ∈ ({Erdos1075.Graph.Vert.B i, x, y} : Finset (Erdos1075.Graph.Vert n)), w v =
        ∑ y ∈ Erdos1075.Graph.Y2 i, w (Erdos1075.Graph.Vert.B i) * w x * w y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hBx : Erdos1075.Graph.Vert.B i ≠ x := by
        simp only [Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      have hBy : Erdos1075.Graph.Vert.B i ≠ y := by
        simp only [Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true] at hy
        rcases hy with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      have hxy : x ≠ y := by
        simp only [Erdos1075.Graph.X2, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Erdos1075.Graph.Y2, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true] at hy
        rcases hx with rfl | rfl <;> rcases hy with ⟨k, hk, rfl⟩ | ⟨k, rfl⟩
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Ne.symm hk]
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
        · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      rw [Finset.prod_insert (by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hBx, hBy]),
        Finset.prod_insert (Finset.mem_singleton.not.mpr hxy), Finset.prod_singleton]
      ring
    rw [h_prod, ← Finset.mul_sum]
  rw [h_sum_x]
  have hX2 : ∑ x ∈ Erdos1075.Graph.X2 i, w x = w (Erdos1075.Graph.Vert.A (Erdos1075.Graph.finSuccMod i)) + w Erdos1075.Graph.Vert.C := by
    rw [Erdos1075.Graph.X2, Finset.sum_pair (by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D])]
  have hY2 : ∑ y ∈ Erdos1075.Graph.Y2 i, w y =
      (∑ j : Fin n, w (Erdos1075.Graph.Vert.A j)) - w (Erdos1075.Graph.Vert.A (Erdos1075.Graph.finSuccMod i)) + ∑ j : Fin 3, w (Erdos1075.Graph.Vert.D j) := by
    rw [Erdos1075.Graph.Y2, Finset.sum_union]
    · rw [Finset.sum_image (fun _ _ _ _ h => Erdos1075.Graph.Vert.A.inj h),
        Finset.sum_image (fun _ _ _ _ h => Erdos1075.Graph.Vert.D.inj h)]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ (Erdos1075.Graph.finSuccMod i))]
    · rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_image] at hy₁ hy₂
      rcases hy₁ with ⟨_, _, rfl⟩
      rcases hy₂ with ⟨_, _, h⟩
      simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
  calc ∑ x ∈ Erdos1075.Graph.X2 i, w (Erdos1075.Graph.Vert.B i) * w x * ∑ y ∈ Erdos1075.Graph.Y2 i, w y
      = w (Erdos1075.Graph.Vert.B i) * (∑ x ∈ Erdos1075.Graph.X2 i, w x) * ∑ y ∈ Erdos1075.Graph.Y2 i, w y := by
        rw [← Finset.sum_mul]
        congr 1
        rw [← Finset.mul_sum]
    _ = w (Erdos1075.Graph.Vert.B i) * (w (Erdos1075.Graph.Vert.A (Erdos1075.Graph.finSuccMod i)) + w Erdos1075.Graph.Vert.C) *
        ((∑ j : Fin n, w (Erdos1075.Graph.Vert.A j)) - w (Erdos1075.Graph.Vert.A (Erdos1075.Graph.finSuccMod i)) + ∑ j : Fin 3, w (Erdos1075.Graph.Vert.D j)) := by
      rw [hX2, hY2]

private lemma Erdos1075.Graph.sum_Gn_eq {n : ℕ} (w : Erdos1075.Graph.Vert n → ℝ) :
    ∑ e ∈ Erdos1075.Graph.Gn n, ∏ v ∈ e, w v = Erdos1075.Graph.P_Gn w := by
  have hdisj12 : Disjoint ((Erdos1075.Graph.H1 n).image (fun e => insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.U e)))
      ((Erdos1075.Graph.H2 n).image (fun e => insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.V e))) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨e₁, _, rfl⟩
    rcases he₂ with ⟨e₂, he₂, h_eq⟩
    have hmem : Erdos1075.Graph.Vert.U ∈ insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.V e₂) := by
      rw [h_eq]
      simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
    simp only [Finset.mem_insert] at hmem
    rcases hmem with h | h | h
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
    · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] at h
    · exact (Erdos1075.Graph.mem_H2_props he₂).2.2.1 h
  have hdisj123 : Disjoint ((Erdos1075.Graph.H1 n).image (fun e => insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.U e)) ∪
      (Erdos1075.Graph.H2 n).image (fun e => insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.V e)))
      ({insert Erdos1075.Graph.Vert.U (insert Erdos1075.Graph.Vert.V (Erdos1075.Graph.Z n))} : Finset (Finset (Erdos1075.Graph.Vert n))) := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    simp only [Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with ⟨e₁, he₁, h_eq⟩ | ⟨e₂, he₂, h_eq⟩
    · have hW : Erdos1075.Graph.Vert.W ∈ insert Erdos1075.Graph.Vert.U (insert Erdos1075.Graph.Vert.V (Erdos1075.Graph.Z n)) := by
        rw [← h_eq]
        simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Erdos1075.Graph.Z] at hW
    · have hW : Erdos1075.Graph.Vert.W ∈ insert Erdos1075.Graph.Vert.U (insert Erdos1075.Graph.Vert.V (Erdos1075.Graph.Z n)) := by
        rw [← h_eq]
        simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D]
      simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Erdos1075.Graph.Z] at hW
  rw [Erdos1075.Graph.Gn, Finset.sum_union hdisj123, Finset.sum_union hdisj12, Finset.sum_singleton]
  have hinj1 : Set.InjOn (fun e => insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.U e))
      (Erdos1075.Graph.H1 n : Set (Finset (Erdos1075.Graph.Vert n))) := by
    intro e₁ he₁ e₂ he₂ h_eq
    have h1 := Erdos1075.Graph.mem_H1_props he₁
    have h2 := Erdos1075.Graph.mem_H1_props he₂
    ext v
    have hmem : v ∈ insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.U e₁) ↔
        v ∈ insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.U e₂) := by
      dsimp only at h_eq
      rw [h_eq]
    simp only [Finset.mem_insert] at hmem
    constructor
    · intro hv
      have hneW : v ≠ Erdos1075.Graph.Vert.W := fun h => h1.2.1 (h ▸ hv)
      have hneU : v ≠ Erdos1075.Graph.Vert.U := fun h => h1.2.2.1 (h ▸ hv)
      rcases hmem.mp (Or.inr (Or.inr hv)) with h | h | h
      · exact (hneW h).elim
      · exact (hneU h).elim
      · exact h
    · intro hv
      have hneW : v ≠ Erdos1075.Graph.Vert.W := fun h => h2.2.1 (h ▸ hv)
      have hneU : v ≠ Erdos1075.Graph.Vert.U := fun h => h2.2.2.1 (h ▸ hv)
      rcases hmem.mpr (Or.inr (Or.inr hv)) with h | h | h
      · exact (hneW h).elim
      · exact (hneU h).elim
      · exact h
  have hinj2 : Set.InjOn (fun e => insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.V e))
      (Erdos1075.Graph.H2 n : Set (Finset (Erdos1075.Graph.Vert n))) := by
    intro e₁ he₁ e₂ he₂ h_eq
    have h1 := Erdos1075.Graph.mem_H2_props he₁
    have h2 := Erdos1075.Graph.mem_H2_props he₂
    ext v
    have hmem : v ∈ insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.V e₁) ↔
        v ∈ insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.V e₂) := by
      dsimp only at h_eq
      rw [h_eq]
    simp only [Finset.mem_insert] at hmem
    constructor
    · intro hv
      have hneW : v ≠ Erdos1075.Graph.Vert.W := fun h => h1.2.1 (h ▸ hv)
      have hneV : v ≠ Erdos1075.Graph.Vert.V := fun h => h1.2.2.2 (h ▸ hv)
      rcases hmem.mp (Or.inr (Or.inr hv)) with h | h | h
      · exact (hneW h).elim
      · exact (hneV h).elim
      · exact h
    · intro hv
      have hneW : v ≠ Erdos1075.Graph.Vert.W := fun h => h2.2.1 (h ▸ hv)
      have hneV : v ≠ Erdos1075.Graph.Vert.V := fun h => h2.2.2.2 (h ▸ hv)
      rcases hmem.mpr (Or.inr (Or.inr hv)) with h | h | h
      · exact (hneW h).elim
      · exact (hneV h).elim
      · exact h
  rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
  have hs1 : ∑ e ∈ Erdos1075.Graph.H1 n, ∏ v ∈ insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.U e), w v =
      w Erdos1075.Graph.Vert.W * (w Erdos1075.Graph.Vert.U * Erdos1075.Graph.P1_cyc w) := by
    calc ∑ e ∈ Erdos1075.Graph.H1 n, ∏ v ∈ insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.U e), w v
        = ∑ e ∈ Erdos1075.Graph.H1 n, w Erdos1075.Graph.Vert.W * (w Erdos1075.Graph.Vert.U * ∏ v ∈ e, w v) := by
          refine Finset.sum_congr rfl fun e he => ?_
          obtain ⟨_, hW, hU, _⟩ := Erdos1075.Graph.mem_H1_props he
          rw [Finset.prod_insert (by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hW]), Finset.prod_insert hU]
      _ = w Erdos1075.Graph.Vert.W * (w Erdos1075.Graph.Vert.U * ∑ e ∈ Erdos1075.Graph.H1 n, ∏ v ∈ e, w v) := by
          simp only [← Finset.mul_sum]
      _ = w Erdos1075.Graph.Vert.W * (w Erdos1075.Graph.Vert.U * Erdos1075.Graph.P1_cyc w) := by rw [Erdos1075.Graph.sum_H1_eq]
  have hs2 : ∑ e ∈ Erdos1075.Graph.H2 n, ∏ v ∈ insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.V e), w v =
      w Erdos1075.Graph.Vert.W * (w Erdos1075.Graph.Vert.V * Erdos1075.Graph.P2_cyc w) := by
    calc ∑ e ∈ Erdos1075.Graph.H2 n, ∏ v ∈ insert Erdos1075.Graph.Vert.W (insert Erdos1075.Graph.Vert.V e), w v
        = ∑ e ∈ Erdos1075.Graph.H2 n, w Erdos1075.Graph.Vert.W * (w Erdos1075.Graph.Vert.V * ∏ v ∈ e, w v) := by
          refine Finset.sum_congr rfl fun e he => ?_
          obtain ⟨_, hW, _, hV⟩ := Erdos1075.Graph.mem_H2_props he
          rw [Finset.prod_insert (by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hW]), Finset.prod_insert hV]
      _ = w Erdos1075.Graph.Vert.W * (w Erdos1075.Graph.Vert.V * ∑ e ∈ Erdos1075.Graph.H2 n, ∏ v ∈ e, w v) := by
          simp only [← Finset.mul_sum]
      _ = w Erdos1075.Graph.Vert.W * (w Erdos1075.Graph.Vert.V * Erdos1075.Graph.P2_cyc w) := by rw [Erdos1075.Graph.sum_H2_eq]
  have hs3 : ∏ v ∈ insert Erdos1075.Graph.Vert.U (insert Erdos1075.Graph.Vert.V (Erdos1075.Graph.Z n)), w v =
      w Erdos1075.Graph.Vert.U * w Erdos1075.Graph.Vert.V * ∏ j : Fin 3, w (Erdos1075.Graph.Vert.D j) := by
    have hUZ : Erdos1075.Graph.Vert.U ∉ Erdos1075.Graph.Z n := by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Erdos1075.Graph.Z]
    have hVZ : Erdos1075.Graph.Vert.V ∉ Erdos1075.Graph.Z n := by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Erdos1075.Graph.Z]
    rw [Finset.prod_insert (by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, hUZ]), Finset.prod_insert hVZ,
      Erdos1075.Graph.Z, Finset.prod_image (fun _ _ _ _ h => Erdos1075.Graph.Vert.D.inj h)]
    ring
  rw [hs1, hs2, hs3, Erdos1075.Graph.P_Gn]
  ring

private def Erdos1075.Graph.sz (n M : ℕ) : Erdos1075.Graph.Vert n → ℕ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => 6 * n * M
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => 3 * n * M
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => 3 * n * M
  | Sum.inl _ => 6 * M
  | Sum.inr (Sum.inl _) => 6 * M
  | Sum.inr (Sum.inr (Sum.inl ())) => 6 * (n - 1) * M
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_)))))) => 2 * M

private lemma Erdos1075.Graph.sum_sz {n M : ℕ} (hn : 1 ≤ n) :
    ∑ v : Erdos1075.Graph.Vert n, Erdos1075.Graph.sz n M v = 30 * n * M := by
  have hcard : ∑ v : Erdos1075.Graph.Vert n, Erdos1075.Graph.sz n M v =
      ∑ s ∈ (Finset.univ :
          Finset (Fin n ⊕ Fin n ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin 3)),
        Erdos1075.Graph.sz n M ((Erdos1075.Graph.vertEquiv n).symm s) := by
    symm
    refine Finset.sum_bij (fun s _ => (Erdos1075.Graph.vertEquiv n).symm s) ?_ ?_ ?_ ?_
    · intro s _; exact Finset.mem_univ _
    · intro s₁ _ s₂ _ h; exact (Erdos1075.Graph.vertEquiv n).symm.injective h
    · intro v _; exact ⟨Erdos1075.Graph.vertEquiv n v, Finset.mem_univ _, (Erdos1075.Graph.vertEquiv n).left_inv v⟩
    · intro s _; rfl
  rw [hcard]
  simp only [Fintype.sum_sum_type, Erdos1075.Graph.vertEquiv, Equiv.refl_symm, Equiv.refl_apply, Erdos1075.Graph.sz,
    Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_fin, smul_eq_mul]
  have h1 : 6 * (n - 1) * M + 3 * (2 * M) = 6 * n * M := by
    have : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    nlinarith
  linarith

private noncomputable def Erdos1075.Graph.blowupEquiv (n M : ℕ) (hn : 1 ≤ n) :
    (v : Erdos1075.Graph.Vert n) × Fin (Erdos1075.Graph.sz n M v) ≃ Fin (30 * n * M) :=
  Fintype.equivFinOfCardEq (by simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Fintype.card_sigma, Erdos1075.Graph.sum_sz hn])

private noncomputable def Erdos1075.Graph.blowupProj (n M : ℕ) (hn : 1 ≤ n) (x : Fin (30 * n * M)) : Erdos1075.Graph.Vert n :=
  ((Erdos1075.Graph.blowupEquiv n M hn).symm x).1

private lemma Erdos1075.Graph.card_filter_blowupProj {n M : ℕ} (hn : 1 ≤ n) (v : Erdos1075.Graph.Vert n) :
    (Finset.univ.filter (fun x : Fin (30 * n * M) => Erdos1075.Graph.blowupProj n M hn x = v)).card =
      Erdos1075.Graph.sz n M v := by
  have h : (Finset.univ : Finset (Fin (Erdos1075.Graph.sz n M v))).card =
      (Finset.univ.filter (fun x : Fin (30 * n * M) => Erdos1075.Graph.blowupProj n M hn x = v)).card := by
    refine Finset.card_bij (fun j _ => Erdos1075.Graph.blowupEquiv n M hn ⟨v, j⟩) ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Erdos1075.Graph.blowupProj, Equiv.symm_apply_apply]
    · intro j₁ _ j₂ _ heq
      have h' := (Erdos1075.Graph.blowupEquiv n M hn).injective heq
      exact eq_of_heq (Sigma.ext_iff.mp h').2
    · intro x hx
      have hv : ((Erdos1075.Graph.blowupEquiv n M hn).symm x).1 = v :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      rcases h_eq : (Erdos1075.Graph.blowupEquiv n M hn).symm x with ⟨v', j⟩
      simp only [h_eq] at hv
      subst hv
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [← h_eq, Equiv.apply_symm_apply]
  simpa [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D] using h.symm

private noncomputable def Erdos1075.Graph.B (n M : ℕ) : Finset (Finset (Fin (30 * n * M))) :=
  if hn : 1 ≤ n then
    (Finset.univ.powersetCard 5).filter (fun e' => e'.image (Erdos1075.Graph.blowupProj n M hn) ∈ Erdos1075.Graph.Gn n)
  else ∅

private lemma Erdos1075.Graph.isUniform_B (n M : ℕ) : (Erdos1075.Graph.B n M).IsUniform 5 := by
  intro e' he'
  by_cases hn : 1 ≤ n
  · simp only [Erdos1075.Graph.B, dif_pos hn, Finset.mem_filter, Finset.mem_powersetCard] at he'
    exact he'.1.2
  · simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Erdos1075.Graph.B, dif_neg hn] at he'

private lemma Erdos1075.Graph.card_hypergraphInduce_B {n M : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin (30 * n * M))) :
    ((Erdos1075.Graph.B n M).hypergraphInduce S).card =
      ∑ e ∈ Erdos1075.Graph.Gn n, ∏ v ∈ e, (S.filter (fun x => Erdos1075.Graph.blowupProj n M hn x = v)).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun e' => e'.image (Erdos1075.Graph.blowupProj n M hn)) (t := Erdos1075.Graph.Gn n)]
  · refine Finset.sum_congr rfl fun e he => ?_
    have he_card : e.card = 5 := Erdos1075.Graph.isUniform_Gn n e he
    rw [← Finset.card_pi]
    symm
    refine Finset.card_bij
      (fun f _ => e.attach.image (fun p => f p.1 p.2)) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_pi, Finset.mem_filter] at hf
      have hinj : Set.InjOn (fun p : {x // x ∈ e} => f p.1 p.2) e.attach := by
        intro p _ q _ hpq
        have h1 : Erdos1075.Graph.blowupProj n M hn (f p.1 p.2) = p.1 := (hf p.1 p.2).2
        have h2 : Erdos1075.Graph.blowupProj n M hn (f q.1 q.2) = q.1 := (hf q.1 q.2).2
        exact Subtype.ext (h1.symm.trans (congrArg (Erdos1075.Graph.blowupProj n M hn) hpq |>.trans h2))
      have hcard : (e.attach.image (fun p => f p.1 p.2)).card = 5 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_attach, he_card]
      have himg : (e.attach.image (fun p => f p.1 p.2)).image (Erdos1075.Graph.blowupProj n M hn) = e := by
        ext v
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
          rwa [(hf u hu).2]
        · intro hv
          exact ⟨f v hv, ⟨v, hv, rfl⟩, (hf v hv).2⟩
      have hsub : e.attach.image (fun p => f p.1 p.2) ⊆ S := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
        rcases hx with ⟨u, hu, rfl⟩
        exact (hf u hu).1
      simp only [Finset.mem_filter, Finset.hypergraphInduce, Erdos1075.Graph.B, dif_pos hn,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨⟨⟨hcard, by rw [himg]; exact he⟩, hsub⟩, himg⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_pi, Finset.mem_filter] at hf₁ hf₂
      ext v hv
      have hmem : f₁ v hv ∈ e.attach.image (fun p => f₂ p.1 p.2) := by
        rw [← heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_attach e ⟨v, hv⟩)
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      rcases hmem with ⟨u, hu, hfu⟩
      have huv : u = v := by
        calc u = Erdos1075.Graph.blowupProj n M hn (f₂ u hu) := (hf₂ u hu).2.symm
          _ = Erdos1075.Graph.blowupProj n M hn (f₁ v hv) := congrArg (Erdos1075.Graph.blowupProj n M hn) hfu
          _ = v := (hf₁ v hv).2
      cases huv
      exact congrArg Fin.val hfu.symm
    · intro e' he'
      classical
      simp only [Finset.mem_filter, Finset.hypergraphInduce, Erdos1075.Graph.B, dif_pos hn,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at he'
      rcases he' with ⟨⟨⟨he'_card, _⟩, he'_sub⟩, he'_img⟩
      have hinj : Set.InjOn (Erdos1075.Graph.blowupProj n M hn) e' := by
        rw [← Finset.card_image_iff, he'_img, he_card, he'_card]
      have hex : ∀ v ∈ e, ∃ x ∈ e', Erdos1075.Graph.blowupProj n M hn x = v := by
        intro v hv
        rw [← he'_img] at hv
        exact Finset.mem_image.mp hv
      let f : ∀ v ∈ e, Fin (30 * n * M) := fun v hv => Classical.choose (hex v hv)
      have hf_spec : ∀ v (hv : v ∈ e), f v hv ∈ e' ∧ Erdos1075.Graph.blowupProj n M hn (f v hv) = v :=
        fun v hv => Classical.choose_spec (hex v hv)
      refine ⟨f, ?_, ?_⟩
      · simp only [Finset.mem_pi, Finset.mem_filter]
        intro v hv
        exact ⟨he'_sub (hf_spec v hv).1, (hf_spec v hv).2⟩
      · ext x
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact (hf_spec v hv).1
        · intro hx
          have himg : Erdos1075.Graph.blowupProj n M hn x ∈ e := by
            rw [← he'_img]
            exact Finset.mem_image_of_mem _ hx
          refine ⟨Erdos1075.Graph.blowupProj n M hn x, himg, ?_⟩
          exact hinj (hf_spec _ himg).1 hx (hf_spec _ himg).2
  · intro e' he'
    simp only [Finset.mem_coe, Finset.hypergraphInduce, Finset.mem_filter, Erdos1075.Graph.B, dif_pos hn] at he'
    exact he'.1.2

private lemma Erdos1075.Graph.card_B {n M : ℕ} (hn : 2 ≤ n) :
    ((Erdos1075.Graph.B n M).card : ℝ) =
      (1 + 1 / (4 * (3 * (n : ℝ)) ^ 3)) * (((30 * n * M : ℕ) : ℝ) / 5) ^ 5 := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have h_univ : (Erdos1075.Graph.B n M).hypergraphInduce Finset.univ = Erdos1075.Graph.B n M := by
    ext e'
    simp [Erdos1075.Graph.Vert.A, Erdos1075.Graph.Vert.B, Erdos1075.Graph.Vert.C, Erdos1075.Graph.Vert.U, Erdos1075.Graph.Vert.V, Erdos1075.Graph.Vert.W, Erdos1075.Graph.Vert.D, Finset.hypergraphInduce]
  have hcard_nat : (Erdos1075.Graph.B n M).card = ∑ e ∈ Erdos1075.Graph.Gn n, ∏ v ∈ e, Erdos1075.Graph.sz n M v := by
    rw [← h_univ, Erdos1075.Graph.card_hypergraphInduce_B hn1 Finset.univ]
    refine Finset.sum_congr rfl fun e _ => Finset.prod_congr rfl fun v _ => ?_
    exact Erdos1075.Graph.card_filter_blowupProj hn1 v
  have hcard_real : ((Erdos1075.Graph.B n M).card : ℝ) = Erdos1075.Graph.P_Gn (fun v => (Erdos1075.Graph.sz n M v : ℝ)) := by
    rw [hcard_nat, ← Erdos1075.Graph.sum_Gn_eq]
    push_cast
    rfl
  rw [hcard_real]
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hP1 : Erdos1075.Graph.P1_cyc (fun v => (Erdos1075.Graph.sz n M v : ℝ)) = (6 * (n : ℝ) * (M : ℝ)) ^ 3 := by
    dsimp only [Erdos1075.Graph.P1_cyc, Erdos1075.Graph.sz]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast [hn_cast]
    ring
  have hP2 : Erdos1075.Graph.P2_cyc (fun v => (Erdos1075.Graph.sz n M v : ℝ)) = (6 * (n : ℝ) * (M : ℝ)) ^ 3 := by
    dsimp only [Erdos1075.Graph.P2_cyc, Erdos1075.Graph.sz]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast [hn_cast]
    ring
  rw [Erdos1075.Graph.P_Gn, hP1, hP2]
  dsimp only [Erdos1075.Graph.sz]
  simp only [Finset.prod_const, Finset.card_fin]
  push_cast
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma Erdos1075.Graph.card_hypergraphInduce_B_le {n M : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin (30 * n * M))) (hS : S.Nonempty) :
    let hn1 : 1 ≤ n := le_trans (by decide) hn
    let w : Erdos1075.Graph.Vert n → ℝ := fun v =>
      ((S.filter (fun x => Erdos1075.Graph.blowupProj n M hn1 x = v)).card : ℝ) / (S.card : ℝ)
    (((Erdos1075.Graph.B n M).hypergraphInduce S).card : ℝ) ≤ (S.card : ℝ) ^ 5 * Erdos1075.Graph.P_Gn w := by
  intro hn1 w
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h_eq : (((Erdos1075.Graph.B n M).hypergraphInduce S).card : ℝ) = (S.card : ℝ) ^ 5 * Erdos1075.Graph.P_Gn w := by
    rw [← Erdos1075.Graph.sum_Gn_eq, Erdos1075.Graph.card_hypergraphInduce_B hn1 S]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [w]
    rw [Finset.prod_div_distrib, Finset.prod_const, Erdos1075.Graph.isUniform_Gn n e he]
    have hS5 : (S.card : ℝ) ^ 5 ≠ 0 := pow_ne_zero 5 hS_pos.ne'
    field_simp
  exact le_of_eq h_eq

-- Original boundary argument by Haowei Li, https://orcid.org/0000-0002-1268-6586,
-- OPN math-volunteer-bc355864, developed with OpenAI Codex. Apache-2.0.
private theorem opn1075_one_cycle (M : ℕ) :
    ∃ H : Finset (Finset (Fin (30 * M))), H.IsUniform 5 ∧
      (H.card : ℝ) = 7848 * (M : ℝ)^5 ∧
      ∀ S : Finset (Fin (30 * M)), ((H.hypergraphInduce S).card : ℝ) ≤
        (1 / 3125 + 1 / 24) * (S.card : ℝ)^5 := by
  classical
  let F := (Finset.univ : Finset (Fin (30 * M))).powersetCard 5
  have large : 7848 * M ^ 5 ≤ F.card := by
    simp only [F, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h : (26 * M) ^ 5 ≤ Nat.factorial 5 * (30 * M).choose 5 := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact (Nat.pow_le_pow_left (by omega : 26 * M ≤ 30 * M + 1 - 5) 5).trans
        (Nat.pow_sub_le_descFactorial (30 * M) 5)
    norm_num [mul_pow, Nat.factorial] at h
    omega
  obtain ⟨H, hH, hcard⟩ := Finset.exists_subset_card_eq large
  have hU : H.IsUniform 5 := fun e he => (Finset.mem_powersetCard.mp (hH he)).2
  refine ⟨H, hU, by exact_mod_cast hcard, ?_⟩
  intro S
  have hsub : H.hypergraphInduce S ⊆ S.powersetCard 5 := by
    intro e he
    have p := Finset.mem_filter.mp he
    exact Finset.mem_powersetCard.mpr ⟨p.2, hU e p.1⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at hcount
  have h' : ((H.hypergraphInduce S).card : ℝ) ≤ (S.card.choose 5 : ℝ) := by
    exact_mod_cast hcount
  refine h'.trans ((Nat.choose_le_pow_div (α := ℝ) 5 S.card).trans ?_)
  norm_num [Nat.factorial]
  nlinarith [show 0 ≤ (S.card : ℝ) ^ 5 by positivity]

/-- Gu's blow-ups have the given total edge count and control the number of edges in
  every induced subgraph. Here `k` is the cycle parameter and `M` is the blow-up scale. -/
theorem Opn.erdos_1075_five_uniform_blowups :
    ∀ k M : ℕ, 0 < k →
      ∃ H : Finset (Finset (Fin (30 * k * M))), H.IsUniform 5 ∧
        (H.card : ℝ) = ((6 * (k : ℝ)) ^ 5 + 72 * (k : ℝ) ^ 2) * (M : ℝ) ^ 5 ∧
        ∀ S : Finset (Fin (30 * k * M)),
          ((H.hypergraphInduce S).card : ℝ) ≤
            (1 / 3125 + 1 / (24 * (k : ℝ))) * (S.card : ℝ) ^ 5 := by
  -- Prescribe k and M. The one-cycle calculation also covers scale zero.
  classical
  intro k M hk
  by_cases h1 : k = 1
  · subst k
    convert opn1075_one_cycle M using 1 <;> norm_num
  have hk_2 : 2 ≤ k := by omega
  refine ⟨Erdos1075.Graph.B k M, Erdos1075.Graph.isUniform_B k M, ?_, ?_⟩
  · rw [Erdos1075.Graph.card_B hk_2]
    push_cast
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
    ring
  intro S
  by_cases hS_ne : S.Nonempty
  · have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have h_ind_le := Erdos1075.Graph.card_hypergraphInduce_B_le hk_2 S hS_ne
    dsimp only at h_ind_le
    set hn1 : 1 ≤ k := le_trans (by decide) hk_2
    set w : Erdos1075.Graph.Vert k → ℝ := fun v =>
      ((S.filter (fun x => Erdos1075.Graph.blowupProj k M hn1 x = v)).card : ℝ) / (S.card : ℝ)
    let _ : Fintype (Erdos1075.Graph.Vert k) := Erdos1075.Graph.instFintypeVert k
    have hw_nonneg : ∀ v, 0 ≤ w v := fun v => by positivity
    have hw_sum : ∑ v : Erdos1075.Graph.Vert k, w v = 1 := by
      simp only [w, ← Finset.sum_div]
      rw [div_eq_one_iff_eq hS_pos.ne']
      norm_cast
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp
      · intro v₁ _ v₂ _ hne
        simp only [Finset.disjoint_left, Finset.mem_filter]
        rintro x ⟨_, rfl⟩ ⟨_, h2⟩
        exact hne h2
    have : NeZero k := ⟨by omega⟩
    have hL5 : Erdos1075.Lemma6.Lemma5Hyp k := by
      intro a' b' c' D' s ha' hb' haL' hc' hD' hsum' hs0 hs1
      exact Erdos1075.Lemma45.lemma5 (by omega) ha' hb' haL' hc' hD' rfl rfl hsum' rfl rfl ⟨hs0, hs1⟩
    have hP_Gn_le : Erdos1075.Graph.P_Gn w ≤ (5 : ℝ)⁻¹ ^ 5 + 1 / (24 * (k : ℝ)) := by
      have h_prop2 := Erdos1075.Lemma6.prop2_poly_bound hk_2 (w Erdos1075.Graph.Vert.W) (w Erdos1075.Graph.Vert.U) (w Erdos1075.Graph.Vert.V) (w Erdos1075.Graph.Vert.C)
        (fun j => w (Erdos1075.Graph.Vert.D j)) (fun i => w (Erdos1075.Graph.Vert.A i)) (fun i => w (Erdos1075.Graph.Vert.B i))
        (hw_nonneg Erdos1075.Graph.Vert.W) (hw_nonneg Erdos1075.Graph.Vert.U) (hw_nonneg Erdos1075.Graph.Vert.V) (hw_nonneg Erdos1075.Graph.Vert.C)
        (fun j => hw_nonneg (Erdos1075.Graph.Vert.D j)) (fun i => hw_nonneg (Erdos1075.Graph.Vert.A i)) (fun i => hw_nonneg (Erdos1075.Graph.Vert.B i))
        ?_ hL5
      · have hsucc : ∀ i : Fin k, Erdos1075.Graph.finSuccMod i = i + 1 := by
          intro i
          ext
          simp [Erdos1075.Graph.finSuccMod, Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < k)]
        simpa [Erdos1075.Graph.P_Gn, Erdos1075.Graph.P1_cyc, Erdos1075.Graph.P2_cyc, hsucc] using h_prop2
      · have h_eq : w Erdos1075.Graph.Vert.W + w Erdos1075.Graph.Vert.U + w Erdos1075.Graph.Vert.V + (∑ i : Fin k, w (Erdos1075.Graph.Vert.A i)) +
            (∑ i : Fin k, w (Erdos1075.Graph.Vert.B i)) + w Erdos1075.Graph.Vert.C + (∑ j : Fin 3, w (Erdos1075.Graph.Vert.D j)) =
            ∑ v : Erdos1075.Graph.Vert k, w v := by
          have h_eq' : ∑ v : Erdos1075.Graph.Vert k, w v =
              ∑ x, w ((Erdos1075.Graph.vertEquiv k).symm x) :=
            Fintype.sum_equiv (Erdos1075.Graph.vertEquiv k) (fun v => w v)
              (fun x => w ((Erdos1075.Graph.vertEquiv k).symm x)) (fun v => by simp)
          rw [h_eq']
          simp [Erdos1075.Graph.vertEquiv, Fin.sum_univ_three]
          ring
        linarith [h_eq, hw_sum]
    calc
      (((Erdos1075.Graph.B k M).hypergraphInduce S).card : ℝ) ≤ (S.card : ℝ) ^ 5 * Erdos1075.Graph.P_Gn w := h_ind_le
      _ ≤ (S.card : ℝ) ^ 5 * ((5 : ℝ)⁻¹ ^ 5 + 1 / (24 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hP_Gn_le (by positivity)
      _ = _ := by norm_num; ring
  · have hS := Finset.not_nonempty_iff_eq_empty.mp hS_ne
    have hE : (Erdos1075.Graph.B k M).hypergraphInduce S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heB, hes⟩ := Finset.mem_filter.mp he
      have hcard := Erdos1075.Graph.isUniform_B k M e heB
      have hc := Finset.card_le_card hes
      rw [hS, Finset.card_empty] at hc
      omega
    rw [hE]
    simp [hS]
