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
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.GeometryEuclidean
import Defs.Local

/-! Mathoverflow 235893 — imported from google-deepmind/formal-conjectures (FormalConjectures/Mathoverflow/235893.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open scoped EuclideanGeometry
open Mathoverflow235893

/-!
A planar counterexample to inverse preservation of connectedness.

The recurrent tube and gate argument are adapted from Peter Lim,
*Recurrent tubes and connectedness-preserving bijections of Euclidean spaces*
(https://hub.valency.io/works/W_886e5r9q). Here each pair of successive extensions
visits two basis opens. The lateral arc joining their sections lets each track
meet both sides of any proposed separation.
-/

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors, Apache-2.0.
Original Lean construction by @MrSeizy, Left to Solve PR 10149, following
Peter Lim's recurrent-tube argument. OPN adaptation and explicit arc witness
by Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864,
with OpenAI Codex. Source: lefttosolve2/open-math-agents at
cfc013403c8f4d01fca894a663a24bad8223e6b5, proofs/Mathoverflow235893.mathoverflow_235893.lean. -/


private abbrev Recurrent.Plane := ℝ × ℝ

-- A Lipschitz perturbation of the identity moves a point with support in a closed Metric.ball.
private theorem Recurrent.moveInBall (a b : Recurrent.Plane) {r : ℝ} (hr : 0 < r) (hb : b ∈ Metric.ball a r) :
    ∃ e : Recurrent.Plane ≃ₜ Recurrent.Plane, e a = b ∧ ∀ x ∉ Metric.ball a r, e x = x := by
  let c : NNReal := ‖b - a‖₊ * ⟨r⁻¹, inv_nonneg.mpr hr.le⟩
  let bump (x : Recurrent.Plane) := max 0 (1 - dist x a * r⁻¹)
  let g (x : Recurrent.Plane) := bump x • (b - a)
  have hbump : LipschitzWith (⟨r⁻¹, inv_nonneg.mpr hr.le⟩ : NNReal) bump := by
    have h : LipschitzWith (⟨r⁻¹, inv_nonneg.mpr hr.le⟩ : NNReal)
        (fun x : Recurrent.Plane => 1 - dist x a * r⁻¹) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, show 1 - dist x a * r⁻¹ - (1 - dist y a * r⁻¹) =
        (dist y a - dist x a) * r⁻¹ by ring, abs_mul, abs_of_pos (inv_pos.mpr hr), mul_comm]
      exact mul_le_mul_of_nonneg_left (dist_comm y x ▸ abs_dist_sub_le y x a) (inv_nonneg.mpr hr.le)
    have hconst := (LipschitzWith.const (α := Recurrent.Plane) (0 : ℝ)).max h
    have hmax : max (0 : NNReal) ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ =
        ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ := max_eq_right zero_le
    rw [hmax] at hconst
    exact hconst
  have hg : LipschitzWith c g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, show g x - g y = (bump x - bump y) • (b - a) by
      simp [g, sub_smul], norm_smul, Real.norm_eq_abs]
    have h := hbump.dist_le_mul x y
    rw [Real.dist_eq] at h
    change |bump x - bump y| * ‖b - a‖ ≤ (‖b - a‖ * r⁻¹) * dist x y
    calc
      _ ≤ (r⁻¹ * dist x y) * ‖b - a‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = _ := by ring
  let idL := ContinuousLinearEquiv.refl ℝ Recurrent.Plane
  have happrox : ApproximatesLinearOn (fun x => x + g x) idL.toContinuousLinearMap Set.univ c := by
    intro x _ y _
    change ‖x + g x - (y + g y) - (x - y)‖ ≤ (c : ℝ) * ‖x - y‖
    rw [show x + g x - (y + g y) - (x - y) = g x - g y by abel, ← dist_eq_norm, ← dist_eq_norm]
    exact hg.dist_le_mul x y
  have hc : c < 1 := by
    change ‖b - a‖ * r⁻¹ < 1
    rw [← dist_eq_norm, ← div_eq_mul_inv, div_lt_one hr]
    exact hb
  have hnorm : ‖idL.symm.toContinuousLinearMap‖₊ = 1 := ContinuousLinearMap.nnnorm_id
  let e := happrox.toHomeomorph (fun x => x + g x) (Or.inr (by simpa [hnorm] using hc))
  refine ⟨e, ?_, ?_⟩
  · change a + g a = b
    simp [g, bump]
  · intro x hx
    change x + g x = x
    have hxr : r ≤ dist x a := le_of_not_gt hx
    have hmul : 1 ≤ dist x a * r⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hr, one_mul]
      exact hxr
    simp [g, bump, max_eq_left (sub_nonpos.mpr hmul)]

private theorem Recurrent.moveOutside {K : Set Recurrent.Plane} (ho : IsOpen Kᶜ) (hc : IsPreconnected Kᶜ)
    {a b : Recurrent.Plane} (ha : a ∈ Kᶜ) (hb : b ∈ Kᶜ) :
    ∃ e : Recurrent.Plane ≃ₜ Recurrent.Plane, e a = b ∧ ∀ x ∈ K, e x = x := by
  let O : Set Recurrent.Plane := {p | ∃ e : Recurrent.Plane ≃ₜ Recurrent.Plane, e a = p ∧ ∀ x ∈ K, e x = x}
  have hO : O ⊆ Kᶜ := by
    rintro p ⟨e, rfl, he⟩ hp
    exact ha (show a ∈ K from e.injective (he _ hp) ▸ hp)
  have Function.extend {p q : Recurrent.Plane} {r : ℝ} (hr : 0 < r) (hball : Metric.ball p r ⊆ Kᶜ)
      (hq : q ∈ Metric.ball p r) :
      ∃ e : Recurrent.Plane ≃ₜ Recurrent.Plane, e p = q ∧ ∀ x ∈ K, e x = x := by
    obtain ⟨e, he, hfix⟩ := Recurrent.moveInBall p q hr hq
    exact ⟨e, he, fun x hx => hfix x (fun hx' => hball hx' hx)⟩
  have hopen : IsOpen O := by
    apply Metric.isOpen_iff.mpr
    intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho p (hO hp)
    refine ⟨r, hr, fun q hq => ?_⟩
    obtain ⟨e, he, hfix⟩ := hp
    obtain ⟨d, hd, hdfix⟩ := Function.extend hr hball hq
    exact ⟨e.trans d, by simp [he, hd], fun x hx => by simp [hfix x hx, hdfix x hx]⟩
  have hother : IsOpen (Kᶜ \ O) := by
    apply Metric.isOpen_iff.mpr
    intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho p hp.1
    refine ⟨r, hr, fun q hq => ⟨hball hq, ?_⟩⟩
    rintro ⟨e, he, hfix⟩
    obtain ⟨d, hd, hdfix⟩ := Function.extend hr hball hq
    apply hp.2
    refine ⟨e.trans d.symm, ?_, fun x hx => ?_⟩
    · change d.symm (e a) = p
      rw [he, ← hd, d.symm_apply_apply]
    · change d.symm (e x) = x
      apply d.injective
      simpa only [d.apply_symm_apply, hfix x hx] using (hdfix x hx).symm
  by_contra h
  have hmem : a ∈ O := ⟨Homeomorph.refl _, rfl, fun _ _ => rfl⟩
  have hcover : Kᶜ ⊆ O ∪ (Kᶜ \ O) := by
    intro x hx
    by_cases hxo : x ∈ O
    · exact Or.inl hxo
    · exact Or.inr ⟨hx, hxo⟩
  obtain ⟨x, _, hleft, _, hright⟩ := hc O (Kᶜ \ O) hopen hother hcover
    ⟨a, ha, hmem⟩ ⟨b, hb, hb, h⟩
  exact hright hleft

private def Recurrent.tubePrefix (k : ℝ) : Set Recurrent.Plane := Set.Iic k ×ˢ Set.Icc (-1) 1

private def Recurrent.strip : Set Recurrent.Plane := Set.univ ×ˢ Set.Ioo (-1) 1

private theorem Recurrent.isClosed_tubePrefix (k : ℝ) : IsClosed (Recurrent.tubePrefix k) := isClosed_Iic.prod isClosed_Icc

private theorem Recurrent.preconnected_tubePrefix_compl (k : ℝ) : IsPreconnected (Recurrent.tubePrefix k)ᶜ := by
  let R : Set Recurrent.Plane := Set.Ioi k ×ˢ Set.univ
  let T : Set Recurrent.Plane := Set.univ ×ˢ Set.Ioi 1
  let B : Set Recurrent.Plane := Set.univ ×ˢ Set.Iio (-1)
  have hR : IsConnected R := isConnected_Ioi.prod isConnected_univ
  have hT : IsConnected T := isConnected_univ.prod isConnected_Ioi
  have hB : IsConnected B := isConnected_univ.prod isConnected_Iio
  have hRT : (R ∩ T).Nonempty := ⟨(k+1, 2), by norm_num [R, T]⟩
  have hRB : ((R ∪ T) ∩ B).Nonempty := ⟨(k+1, -2), by
    refine ⟨Or.inl ?_, ?_⟩ <;> norm_num [R, B]⟩
  have heq : (Recurrent.tubePrefix k)ᶜ = (R ∪ T) ∪ B := by
    ext p
    simp only [Recurrent.tubePrefix, R, T, B, Set.mem_compl_iff, Set.mem_prod, Set.mem_Iic, Set.mem_Icc, Set.mem_union,
      Set.mem_Ioi, Set.mem_Iio, Set.mem_univ, and_true, true_and]
    constructor
    · intro h
      by_contra! hn
      exact h ⟨hn.1.1, hn.2, hn.1.2⟩
    · rintro ((h | h) | h) h'
      · exact (not_lt_of_ge h'.1) h
      · exact (not_lt_of_ge h'.2.2) h
      · exact (not_lt_of_ge h'.2.1) h
  rw [heq]
  exact (IsConnected.union hRB (IsConnected.union hRT hR hT) hB).isPreconnected

private def Recurrent.width (c ρ x : ℝ) : ℝ := min 1 (ρ + |x - c|)

private theorem Recurrent.width_pos {ρ : ℝ} (hρ : 0 < ρ) (c x : ℝ) : 0 < Recurrent.width c ρ x :=
  lt_min (by norm_num) (lt_of_lt_of_le hρ (le_add_of_nonneg_right (abs_nonneg _)))

private noncomputable def Recurrent.squeeze (c ρ : ℝ) (hρ : 0 < ρ) : Recurrent.Plane ≃ₜ Recurrent.Plane where
  toFun p := (p.1, Recurrent.width c ρ p.1 * p.2)
  invFun p := (p.1, p.2 / Recurrent.width c ρ p.1)
  left_inv p := by
    ext <;> simp [ne_of_gt (Recurrent.width_pos hρ c p.1)]
  right_inv p := by
    ext
    · rfl
    · change Recurrent.width c ρ p.1 * (p.2 / Recurrent.width c ρ p.1) = p.2
      field_simp [ne_of_gt (Recurrent.width_pos hρ c p.1)]
  continuous_toFun := by
    apply continuous_fst.prodMk
    exact ((continuous_const.min ((continuous_const.add
      (continuous_fst.sub continuous_const).abs))) : Continuous (fun p : Recurrent.Plane => Recurrent.width c ρ p.1)).mul
      continuous_snd
  continuous_invFun := by
    apply continuous_fst.prodMk
    exact continuous_snd.div
      ((continuous_const.min (continuous_const.add
        (continuous_fst.sub continuous_const).abs)) : Continuous (fun p : Recurrent.Plane => Recurrent.width c ρ p.1))
      (fun p => ne_of_gt (Recurrent.width_pos hρ c p.1))

private theorem Recurrent.squeeze_fix (k ρ : ℝ) (hρ : 0 < ρ) {p : Recurrent.Plane} (hp : p ∈ Recurrent.tubePrefix k) :
    Recurrent.squeeze (k+1) ρ hρ p = p := by
  have hx : p.1 ≤ k := hp.1
  have hc : p.1 - (k+1) ≤ 0 := by linarith
  have hw : Recurrent.width (k+1) ρ p.1 = 1 := by
    rw [Recurrent.width, abs_of_nonpos hc, min_eq_left]
    linarith
  change (p.1, Recurrent.width (k+1) ρ p.1 * p.2) = p
  simp [hw]

private def Recurrent.sectionAt (x : ℝ) : Set Recurrent.Plane := {x} ×ˢ Set.Icc (-1) 1

private theorem Recurrent.extendStage (e : Recurrent.Plane ≃ₜ Recurrent.Plane) (k : ℝ) {U : Set Recurrent.Plane} (hU : IsOpen U) :
    ∃ d : Recurrent.Plane ≃ₜ Recurrent.Plane, Set.EqOn d e (Recurrent.tubePrefix k) ∧
      ((U \ (e '' Recurrent.tubePrefix k)).Nonempty → d '' Recurrent.sectionAt (k+1) ⊆ U) := by
  classical
  by_cases h : (U \ (e '' Recurrent.tubePrefix k)).Nonempty
  · obtain ⟨p, hpU, hp⟩ := h
    have hcomp : (e '' Recurrent.tubePrefix k)ᶜ = e '' (Recurrent.tubePrefix k)ᶜ :=
      (e.toEquiv.image_compl _).symm
    have ha : e (k+1, 0) ∈ (e '' Recurrent.tubePrefix k)ᶜ := by
      rw [hcomp]
      apply Set.mem_image_of_mem
      intro hh
      have hk : k+1 ≤ k := hh.1
      linarith
    obtain ⟨g, hg, hfix⟩ := Recurrent.moveOutside ((e.isClosedMap _ (Recurrent.isClosed_tubePrefix k)).isOpen_compl)
      (hcomp ▸ (Recurrent.preconnected_tubePrefix_compl k).image e e.continuous.continuousOn) ha hp
    let q := e.trans g
    have hqp : q (k+1, 0) = p := hg
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.preimage q.continuous)
      (k+1, 0) (show q (k+1, 0) ∈ U from hqp ▸ hpU)
    let ρ := min (1 : ℝ) (r / 2)
    have hρ : 0 < ρ := lt_min (by norm_num) (by linarith)
    have hρ₁ : ρ ≤ 1 := min_le_left ..
    have hρr : ρ < r := (min_le_right _ _).trans_lt (by linarith)
    let d := (Recurrent.squeeze (k+1) ρ hρ).trans q
    refine ⟨d, ?_, fun _ => ?_⟩
    · intro x hx
      change q (Recurrent.squeeze (k+1) ρ hρ x) = e x
      rw [Recurrent.squeeze_fix k ρ hρ hx]
      exact hfix (e x) (Set.mem_image_of_mem _ hx)
    · rintro _ ⟨⟨x,y⟩, hx, rfl⟩
      have hx' : x = k+1 := hx.1
      subst x
      change q (Recurrent.squeeze (k+1) ρ hρ (k+1,y)) ∈ U
      apply hball
      have hy : |y| ≤ 1 := abs_le.mpr hx.2
      have hwidth : Recurrent.width (k+1) ρ (k+1) = ρ := by simp [Recurrent.width, min_eq_right hρ₁]
      change dist ((k+1), Recurrent.width (k+1) ρ (k+1) * y) ((k+1), 0) < r
      rw [hwidth, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hρ,
        max_eq_right (mul_nonneg hρ.le (abs_nonneg _))]
      exact (mul_le_of_le_one_right hρ.le hy).trans_lt hρr
  · exact ⟨e, fun _ _ => rfl, fun hn => (h hn).elim⟩

private noncomputable def Recurrent.tubeStage (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) :
    ℕ → Recurrent.Plane ≃ₜ Recurrent.Plane
  | 0 => Homeomorph.refl Recurrent.Plane
  | n+1 => (Recurrent.extendStage (Recurrent.tubeStage U hU n) n (hU n)).choose

private theorem Recurrent.tubeStage_fix (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) (n : ℕ) :
    Set.EqOn (Recurrent.tubeStage U hU (n+1)) (Recurrent.tubeStage U hU n) (Recurrent.tubePrefix n) :=
  (Recurrent.extendStage (Recurrent.tubeStage U hU n) n (hU n)).choose_spec.1

private theorem Recurrent.tubeStage_hits (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) (n : ℕ)
    (hn : (U n \ (Recurrent.tubeStage U hU n '' Recurrent.tubePrefix n)).Nonempty) :
    Recurrent.tubeStage U hU (n+1) '' Recurrent.sectionAt ((n : ℝ)+1) ⊆ U n :=
  (Recurrent.extendStage (Recurrent.tubeStage U hU n) n (hU n)).choose_spec.2 hn

private theorem Recurrent.tubeStage_agree (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i))
    {n m : ℕ} (hnm : n ≤ m) :
    Set.EqOn (Recurrent.tubeStage U hU m) (Recurrent.tubeStage U hU n) (Recurrent.tubePrefix n) := by
  induction m, hnm using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ m hnm ih =>
    intro p hp
    have hp' : p ∈ Recurrent.tubePrefix m := ⟨Set.mem_Iic.mpr ((Set.mem_Iic.mp hp.1).trans (Nat.cast_le.mpr hnm)), hp.2⟩
    exact (Recurrent.tubeStage_fix U hU m hp').trans (ih hp)

private noncomputable def Recurrent.tubeMap (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) (p : Recurrent.Plane) : Recurrent.Plane :=
  Recurrent.tubeStage U hU ((exists_nat_gt p.1).choose) p

private theorem Recurrent.tubeMap_eq (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) (n : ℕ) :
    Set.EqOn (Recurrent.tubeMap U hU) (Recurrent.tubeStage U hU n) (Recurrent.tubePrefix n) := by
  intro p hp
  let m := (exists_nat_gt p.1).choose
  have hm : p.1 < (m : ℝ) := (exists_nat_gt p.1).choose_spec
  change Recurrent.tubeStage U hU m p = Recurrent.tubeStage U hU n p
  rcases le_total n m with h | h
  · exact Recurrent.tubeStage_agree U hU h hp
  · exact (Recurrent.tubeStage_agree U hU h ⟨hm.le, hp.2⟩).symm

private theorem Recurrent.tubeMap_inj (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) :
    Set.InjOn (Recurrent.tubeMap U hU) (Set.univ ×ˢ Set.Icc (-1) 1) := by
  intro p hp q hq he
  obtain ⟨n, hn⟩ := exists_nat_gt (max p.1 q.1)
  have hp' : p ∈ Recurrent.tubePrefix n := ⟨(le_max_left _ _).trans hn.le, hp.2⟩
  have hq' : q ∈ Recurrent.tubePrefix n := ⟨(le_max_right _ _).trans hn.le, hq.2⟩
  exact (Recurrent.tubeStage U hU n).injective
    ((Recurrent.tubeMap_eq U hU n hp').symm.trans (he.trans (Recurrent.tubeMap_eq U hU n hq')))

private theorem Recurrent.tubeMap_cont (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) :
    ContinuousOn (Recurrent.tubeMap U hU) Recurrent.strip := by
  intro p hp
  obtain ⟨n, hn⟩ := exists_nat_gt p.1
  let S : Set Recurrent.Plane := Set.Iio (n : ℝ) ×ˢ Set.Ioo (-1) 1
  have hS : IsOpen S := isOpen_Iio.prod isOpen_Ioo
  have hmem : p ∈ S := ⟨hn, hp.2⟩
  have hEq : Recurrent.tubeMap U hU =ᶠ[nhds p] Recurrent.tubeStage U hU n := by
    filter_upwards [hS.mem_nhds hmem] with q (hq : q ∈ S)
    exact Recurrent.tubeMap_eq U hU n ⟨Set.mem_Iic.mpr ((Set.mem_Iio.mp hq.1).le), Set.Ioo_subset_Icc_self hq.2⟩
  exact ((Recurrent.tubeStage U hU n).continuous.continuousAt.congr_of_eventuallyEq hEq).continuousWithinAt

private def Recurrent.tubeComplement (g : Recurrent.Plane → Recurrent.Plane) : Set Recurrent.Plane := (g '' Recurrent.strip)ᶜ

private theorem Recurrent.tube_lateral (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) (x : ℝ) :
    Recurrent.tubeMap U hU (x, 1) ∈ Recurrent.tubeComplement (Recurrent.tubeMap U hU) := by
  rintro ⟨p, hp, he⟩
  have hp' : p ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 := ⟨trivial, Set.Ioo_subset_Icc_self hp.2⟩
  have hx' : (x, (1 : ℝ)) ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 := by simp
  have heq := Recurrent.tubeMap_inj U hU hp' hx' he
  have hlt : p.2 < 1 := hp.2.2
  rw [heq] at hlt
  exact (lt_irrefl _ hlt)

private theorem Recurrent.tubeMap_hits (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) (n : ℕ)
    (hn : (U n ∩ Recurrent.tubeComplement (Recurrent.tubeMap U hU)).Nonempty) :
    Recurrent.tubeMap U hU '' Recurrent.sectionAt ((n : ℝ)+1) ⊆ U n := by
  have hsub : interior (Recurrent.tubeStage U hU n '' Recurrent.tubePrefix n) ⊆ Recurrent.tubeMap U hU '' Recurrent.strip := by
    rw [← Homeomorph.image_interior, Recurrent.tubePrefix, interior_prod_eq, interior_Iic, interior_Icc]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨trivial, hp.2⟩, Recurrent.tubeMap_eq U hU n ⟨Set.mem_Iic.mpr ((Set.mem_Iio.mp hp.1).le), Set.Ioo_subset_Icc_self hp.2⟩⟩
  obtain ⟨p, hpU, hpL⟩ := hn
  have hp' : p ∈ closure ((Recurrent.tubeStage U hU n '' Recurrent.tubePrefix n)ᶜ) := by
    rw [closure_compl]
    exact fun h => hpL (hsub h)
  have hnon := mem_closure_iff.mp hp' (U n) (hU n) hpU
  have hh := Recurrent.tubeStage_hits U hU n (show (U n \ (Recurrent.tubeStage U hU n '' Recurrent.tubePrefix n)).Nonempty from hnon)
  rintro _ ⟨q, hq, rfl⟩
  have hq' : q ∈ Recurrent.tubePrefix (↑(n+1 : ℕ)) := by
    refine ⟨?_, hq.2⟩
    have he : q.1 = (n : ℝ)+1 := hq.1
    simp [he]
  rw [Recurrent.tubeMap_eq U hU (n+1) hq']
  exact hh (Set.mem_image_of_mem _ hq)

private def Recurrent.lateralArc (g : Recurrent.Plane → Recurrent.Plane) (a b : ℝ) : Set Recurrent.Plane :=
  (fun x : ℝ => g (x, 1)) '' Set.Icc a b

private theorem Recurrent.lateralArc_eq_stage (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i))
    {a b : ℝ} {n : ℕ} (hn : b ≤ n) :
    Recurrent.lateralArc (Recurrent.tubeMap U hU) a b =
      (fun x : ℝ => Recurrent.tubeStage U hU n (x, 1)) '' Set.Icc a b := by
  apply Set.image_congr
  intro x hx
  exact Recurrent.tubeMap_eq U hU n ⟨hx.2.trans hn, by norm_num⟩

private theorem Recurrent.lateralArc_connected (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i))
    {a b : ℝ} (hab : a ≤ b) :
    IsConnected (Recurrent.lateralArc (Recurrent.tubeMap U hU) a b) := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  rw [Recurrent.lateralArc_eq_stage U hU hn.le]
  exact (isConnected_Icc hab).image _
    ((Recurrent.tubeStage U hU n).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

private theorem Recurrent.lateralArc_closed (U : ℕ → Set Recurrent.Plane) (hU : ∀ i, IsOpen (U i)) (a b : ℝ) :
    IsClosed (Recurrent.lateralArc (Recurrent.tubeMap U hU) a b) := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  rw [Recurrent.lateralArc_eq_stage U hU hn.le]
  exact (isCompact_Icc.image
    ((Recurrent.tubeStage U hU n).continuous.comp (continuous_id.prodMk continuous_const))).isClosed


private abbrev Recurrent.PlaneBasis := TopologicalSpace.countableBasis Recurrent.Plane

private noncomputable def Recurrent.tubeRequest (j : ℕ) : ℕ × (Set Recurrent.Plane × Set Recurrent.Plane) :=
  match Encodable.decode (α := ℕ × Recurrent.PlaneBasis × Recurrent.PlaneBasis) (Nat.unpair j).1 with
  | some (m, B, C) => (m, B.1, C.1)
  | none => (0, ∅, ∅)

private theorem Recurrent.tubeRequest_onto (m : ℕ) (B C : Recurrent.PlaneBasis) (M : ℕ) :
    ∃ j ≥ M, Recurrent.tubeRequest j = (m, B.1, C.1) := by
  refine ⟨Nat.pair (Encodable.encode (m, B, C)) M, Nat.right_le_pair _ _, ?_⟩
  simp [Recurrent.tubeRequest, Nat.unpair_pair, Encodable.encodek]

private noncomputable def Recurrent.scheduled (n : ℕ) : Set Recurrent.Plane :=
  if n % 2 = 0 then (Recurrent.tubeRequest (n / 2)).2.1 else (Recurrent.tubeRequest (n / 2)).2.2

private theorem Recurrent.scheduled_open (n : ℕ) : IsOpen (Recurrent.scheduled n) := by
  unfold Recurrent.scheduled Recurrent.tubeRequest
  split <;> split
  all_goals first | exact isOpen_empty | exact TopologicalSpace.isOpen_of_mem_countableBasis (Subtype.property _)

private theorem Recurrent.scheduled_even (j : ℕ) : Recurrent.scheduled (2*j) = (Recurrent.tubeRequest j).2.1 := by
  simp [Recurrent.scheduled, show (2*j) % 2 = 0 by omega, show (2*j) / 2 = j by omega]

private theorem Recurrent.scheduled_odd (j : ℕ) : Recurrent.scheduled (2*j+1) = (Recurrent.tubeRequest j).2.2 := by
  simp [Recurrent.scheduled, show (2*j+1) / 2 = j by omega]

private noncomputable abbrev Recurrent.recurrentMap := Recurrent.tubeMap Recurrent.scheduled Recurrent.scheduled_open

private noncomputable abbrev Recurrent.residual : Set Recurrent.Plane := Recurrent.tubeComplement Recurrent.recurrentMap

private noncomputable def Recurrent.stageArc (j : ℕ) : Set Recurrent.Plane :=
  Recurrent.lateralArc Recurrent.recurrentMap (2*(j : ℝ)+1) (2*(j : ℝ)+2)

private noncomputable def Recurrent.track (m : ℕ) : Set Recurrent.Plane :=
  ⋃ j : ℕ, ⋃ (_ : (Recurrent.tubeRequest j).1 = m), Recurrent.stageArc j

private theorem Recurrent.arc_subset_track {j m : ℕ} (hj : (Recurrent.tubeRequest j).1 = m) :
    Recurrent.stageArc j ⊆ Recurrent.track m := by
  intro p hp
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hp⟩⟩

private theorem Recurrent.track_subset_residual (m : ℕ) : Recurrent.track m ⊆ Recurrent.residual := by
  intro p hp
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
  obtain ⟨_, z, _, rfl⟩ := Set.mem_iUnion.mp hj
  exact Recurrent.tube_lateral Recurrent.scheduled Recurrent.scheduled_open z

private theorem Recurrent.lateral_injective : Function.Injective (fun x : ℝ => Recurrent.recurrentMap (x, 1)) := by
  intro x y he
  have h := Recurrent.tubeMap_inj Recurrent.scheduled Recurrent.scheduled_open
    (show (x, 1) ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 by simp)
    (show (y, 1) ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 by simp) he
  exact congrArg Prod.fst h

private theorem Recurrent.tracks_disjoint : Pairwise (fun i j => Disjoint (Recurrent.track i) (Recurrent.track j)) := by
  intro m k hmk
  apply Set.disjoint_left.mpr
  intro p hpm hpk
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpm
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpk
  obtain ⟨hjm, x, hx, hex⟩ := Set.mem_iUnion.mp hj
  obtain ⟨hik, y, hy, hey⟩ := Set.mem_iUnion.mp hi
  have hxy := Recurrent.lateral_injective (hex.trans hey.symm)
  subst y
  have ji : j = i := by
    have h₁ : 2*(j : ℝ)+1 ≤ x ∧ x ≤ 2*(j : ℝ)+2 := hx
    have h₂ : 2*(i : ℝ)+1 ≤ x ∧ x ≤ 2*(i : ℝ)+2 := hy
    rcases lt_trichotomy j i with h | h | h
    · have hh : (j : ℝ)+1 ≤ i := by exact_mod_cast h
      exfalso
      linarith [h₁.2, h₂.1]
    · exact h
    · have hh : (i : ℝ)+1 ≤ j := by exact_mod_cast h
      exfalso
      linarith [h₂.2, h₁.1]
  exact hmk (hjm.symm.trans (ji ▸ hik))

private theorem Recurrent.find_arc (m : ℕ) {U V : Set Recurrent.Plane} (hU : IsOpen U) (hV : IsOpen V)
    (hu : (Recurrent.residual ∩ U).Nonempty) (hv : (Recurrent.residual ∩ V).Nonempty) :
    ∃ j, (Recurrent.tubeRequest j).1 = m ∧ (Recurrent.stageArc j ∩ U).Nonempty ∧
      (Recurrent.stageArc j ∩ V).Nonempty := by
  obtain ⟨u, huL, huU⟩ := hu
  obtain ⟨v, hvL, hvV⟩ := hv
  obtain ⟨B, hB, huB, hBU⟩ := (TopologicalSpace.isBasis_countableBasis Recurrent.Plane).exists_subset_of_mem_open huU hU
  obtain ⟨C, hC, hvC, hCV⟩ := (TopologicalSpace.isBasis_countableBasis Recurrent.Plane).exists_subset_of_mem_open hvV hV
  obtain ⟨j, -, hj⟩ := Recurrent.tubeRequest_onto m ⟨B, hB⟩ ⟨C, hC⟩ 0
  have h₁ : Recurrent.scheduled (2*j) = B := by simp [Recurrent.scheduled_even, hj]
  have h₂ : Recurrent.scheduled (2*j+1) = C := by simp [Recurrent.scheduled_odd, hj]
  have hB' : (Recurrent.scheduled (2*j) ∩ Recurrent.residual).Nonempty := ⟨u, h₁.symm ▸ huB, huL⟩
  have hC' : (Recurrent.scheduled (2*j+1) ∩ Recurrent.residual).Nonempty := ⟨v, h₂.symm ▸ hvC, hvL⟩
  have hvisitB := Recurrent.tubeMap_hits Recurrent.scheduled Recurrent.scheduled_open (2*j) hB'
  have hvisitC := Recurrent.tubeMap_hits Recurrent.scheduled Recurrent.scheduled_open (2*j+1) hC'
  refine ⟨j, congrArg Prod.fst hj, ?_, ?_⟩
  · let p : Recurrent.Plane := (2*(j : ℝ)+1, 1)
    refine ⟨Recurrent.recurrentMap p, ⟨p.1, by simp [p], rfl⟩, hBU ?_⟩
    rw [← h₁]
    apply hvisitB
    refine Set.mem_image_of_mem _ ⟨?_, by norm_num⟩
    simp [p]
  · let p : Recurrent.Plane := (2*(j : ℝ)+2, 1)
    refine ⟨Recurrent.recurrentMap p, ⟨p.1, by simp [p], rfl⟩, hCV ?_⟩
    rw [← h₂]
    apply hvisitC
    refine Set.mem_image_of_mem _ ⟨?_, by norm_num⟩
    simp [p]
    ring

private theorem Recurrent.residual_nonempty : Recurrent.residual.Nonempty :=
  ⟨Recurrent.recurrentMap (0, 1), Recurrent.tube_lateral Recurrent.scheduled Recurrent.scheduled_open 0⟩

private theorem Recurrent.track_dense (m : ℕ) : Recurrent.residual ⊆ closure (Recurrent.track m) := by
  intro p hp
  apply _root_.mem_closure_iff.mpr
  intro U hU hpU
  obtain ⟨j, hj, h, _⟩ := Recurrent.find_arc m hU hU ⟨p, hp, hpU⟩ ⟨p, hp, hpU⟩
  rw [Set.inter_comm]
  exact h.mono (Set.inter_subset_inter_left _ (Recurrent.arc_subset_track hj))

private theorem Recurrent.track_connected (m : ℕ) : IsConnected (Recurrent.track m) := by
  have hR : (Recurrent.residual ∩ Set.univ).Nonempty := by simpa using Recurrent.residual_nonempty
  obtain ⟨j, hj, hex, _⟩ := Recurrent.find_arc m isOpen_univ isOpen_univ hR hR
  refine ⟨hex.mono (Set.inter_subset_left.trans (Recurrent.arc_subset_track hj)), ?_⟩
  intro U V hU hV hcover hu hv
  obtain ⟨k, hk, hku, hkv⟩ := Recurrent.find_arc m hU hV
    (hu.mono (Set.inter_subset_inter_left _ (Recurrent.track_subset_residual m)))
    (hv.mono (Set.inter_subset_inter_left _ (Recurrent.track_subset_residual m)))
  have hc : IsConnected (Recurrent.stageArc k) :=
    Recurrent.lateralArc_connected Recurrent.scheduled Recurrent.scheduled_open (by linarith)
  exact (hc.isPreconnected U V hU hV ((Recurrent.arc_subset_track hk).trans hcover) hku hkv).mono
    (Set.inter_subset_inter_left _ (Recurrent.arc_subset_track hk))

private theorem Recurrent.recurrent_sections {U : Set Recurrent.Plane} (hU : IsOpen U)
    (h : (U ∩ Recurrent.residual).Nonempty) (T : ℝ) :
    ∃ t > T, Recurrent.recurrentMap '' Recurrent.sectionAt t ⊆ U := by
  obtain ⟨p, hpU, hpL⟩ := h
  obtain ⟨B, hB, hpB, hBU⟩ := (TopologicalSpace.isBasis_countableBasis Recurrent.Plane).exists_subset_of_mem_open hpU hU
  obtain ⟨M, hM⟩ := exists_nat_gt T
  obtain ⟨j, hjM, hj⟩ := Recurrent.tubeRequest_onto 0 ⟨B,hB⟩ ⟨B,hB⟩ M
  have h₁ : Recurrent.scheduled (2*j) = B := by simp [Recurrent.scheduled_even, hj]
  have hB' : (Recurrent.scheduled (2*j) ∩ Recurrent.residual).Nonempty := ⟨p, h₁.symm ▸ hpB, hpL⟩
  refine ⟨((2*j : ℕ) : ℝ) + 1, ?_, (Recurrent.tubeMap_hits Recurrent.scheduled Recurrent.scheduled_open (2*j) hB').trans ?_⟩
  · have hMj : (M : ℝ) ≤ j := by exact_mod_cast hjM
    push_cast
    linarith [show (0 : ℝ) ≤ j by positivity]
  · rwa [h₁]

-- Square-root coordinates on the slit plane turn parabolas into Recurrent.strip sections.
private def Recurrent.ray : Set Recurrent.Plane := Set.Ici (0 : ℝ) ×ˢ ({0} : Set ℝ)

private theorem Recurrent.ray_closed : IsClosed Recurrent.ray := isClosed_Ici.prod isClosed_singleton

private noncomputable def Recurrent.depth (p : Recurrent.Plane) : ℝ :=
  Real.sqrt ((Real.sqrt (p.1^2 + p.2^2) - p.1) / 2)

private theorem Recurrent.depth_pos {p : Recurrent.Plane} (hp : p ∈ Recurrent.rayᶜ) : 0 < Recurrent.depth p := by
  have hsq := Real.sq_sqrt (show 0 ≤ p.1^2 + p.2^2 by positivity)
  have hs := Real.sqrt_nonneg (p.1^2 + p.2^2)
  apply Real.sqrt_pos.2
  have hlt : p.1 < Real.sqrt (p.1^2 + p.2^2) := by
    by_contra! h
    have hx : 0 ≤ p.1 := hs.trans h
    have hy : p.2 = 0 := by
      have hsq' := mul_self_le_mul_self hs h
      nlinarith
    exact hp ⟨hx, hy⟩
  linarith

private theorem Recurrent.depth_cont : Continuous Recurrent.depth := by
  unfold Recurrent.depth
  fun_prop

private noncomputable def Recurrent.rootReal (p : Recurrent.Plane) : ℝ := p.2 / (2 * Recurrent.depth p)

private noncomputable abbrev Recurrent.squash := orderIsoIooNegOneOne ℝ

private noncomputable def Recurrent.cutChart (p : Recurrent.Plane) : Recurrent.Plane :=
  (-Real.log (Recurrent.depth p), (Recurrent.squash (Recurrent.rootReal p) : ℝ))

private theorem Recurrent.cutChart_cont : ContinuousOn Recurrent.cutChart Recurrent.rayᶜ := by
  have hn (p : Recurrent.Plane) (hp : p ∈ Recurrent.rayᶜ) : Recurrent.depth p ≠ 0 := (Recurrent.depth_pos hp).ne'
  have ha : ContinuousOn Recurrent.rootReal Recurrent.rayᶜ :=
    continuous_snd.continuousOn.div (continuous_const.mul Recurrent.depth_cont).continuousOn
      (fun p hp => mul_ne_zero (by norm_num) (hn p hp))
  have ht := Real.continuousOn_log.comp Recurrent.depth_cont.continuousOn hn
  exact ht.neg.prodMk ((continuous_subtype_val.comp Recurrent.squash.toHomeomorph.continuous).continuousOn.comp
    ha (Set.mapsTo_univ _ _))

private def Recurrent.quadratic (a b : ℝ) : Recurrent.Plane := (a^2-b^2, 2*a*b)

private theorem Recurrent.quadratic_offRay (a : ℝ) {b : ℝ} (hb : 0 < b) : Recurrent.quadratic a b ∈ Recurrent.rayᶜ := by
  rintro ⟨hx, hy⟩
  change 0 ≤ a^2-b^2 at hx
  change 2*a*b = 0 at hy
  have ha : a = 0 := by
    rcases (mul_eq_zero.mp hy) with h | h
    · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    · exact (hb.ne' h).elim
  nlinarith

private theorem Recurrent.depth_quadratic (a : ℝ) {b : ℝ} (hb : 0 < b) : Recurrent.depth (Recurrent.quadratic a b) = b := by
  change Real.sqrt ((Real.sqrt ((a^2-b^2)^2+(2*a*b)^2) - (a^2-b^2)) / 2) = b
  rw [show (a^2-b^2)^2+(2*a*b)^2 = (a^2+b^2)^2 by ring,
    Real.sqrt_sq (by positivity : 0 ≤ a^2+b^2)]
  rw [show ((a^2+b^2)-(a^2-b^2))/2 = b^2 by ring, Real.sqrt_sq hb.le]

private theorem Recurrent.rootReal_quadratic (a : ℝ) {b : ℝ} (hb : 0 < b) : Recurrent.rootReal (Recurrent.quadratic a b) = a := by
  unfold Recurrent.rootReal
  rw [Recurrent.depth_quadratic a hb]
  change 2*a*b/(2*b) = a
  field_simp

private theorem Recurrent.quadratic_coordinates {p : Recurrent.Plane} (hp : p ∈ Recurrent.rayᶜ) :
    Recurrent.quadratic (Recurrent.rootReal p) (Recurrent.depth p) = p := by
  have hb := Recurrent.depth_pos hp
  have hs := Real.sq_sqrt (show 0 ≤ p.1^2+p.2^2 by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ (Real.sqrt (p.1^2+p.2^2) - p.1) / 2 by
    exact Real.sqrt_pos.mp hb |>.le)
  change Recurrent.depth p ^ 2 = _ at hsq
  have he : Real.sqrt (p.1^2 + p.2^2) = p.1 + 2*(Recurrent.depth p)^2 := by linarith
  rw [he] at hs
  have hy : p.2^2 = 4*(Recurrent.depth p)^2*(p.1+(Recurrent.depth p)^2) := by nlinarith
  apply Prod.ext
  · change (p.2/(2*Recurrent.depth p))^2-(Recurrent.depth p)^2 = p.1
    rw [sub_eq_iff_eq_add, div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) hb.ne'))]
    calc
      _ = _ := hy
      _ = _ := by ring
  · change 2*(p.2/(2*Recurrent.depth p))*Recurrent.depth p = p.2
    field_simp

private theorem Recurrent.cutChart_bij : Set.BijOn Recurrent.cutChart Recurrent.rayᶜ Recurrent.strip := by
  refine ⟨fun p _ => ⟨trivial, (Recurrent.squash (Recurrent.rootReal p)).property⟩, ?_, ?_⟩
  · intro p hp q hq he
    have hfst := congrArg Prod.fst he
    change -Real.log (Recurrent.depth p) = -Real.log (Recurrent.depth q) at hfst
    have hd : Recurrent.depth p = Recurrent.depth q := by
      have hlog := congrArg Real.exp (neg_injective hfst)
      simpa only [Real.exp_log (Recurrent.depth_pos hp), Real.exp_log (Recurrent.depth_pos hq)] using hlog
    have hsnd := congrArg Prod.snd he
    have ha : Recurrent.rootReal p = Recurrent.rootReal q := Recurrent.squash.injective (Subtype.ext hsnd)
    rw [← Recurrent.quadratic_coordinates hp, ← Recurrent.quadratic_coordinates hq, hd, ha]
  · intro p hp
    let a := Recurrent.squash.symm ⟨p.2, hp.2⟩
    let b := Real.exp (-p.1)
    have hb : 0 < b := Real.exp_pos _
    refine ⟨Recurrent.quadratic a b, Recurrent.quadratic_offRay a hb, ?_⟩
    apply Prod.ext
    · change -Real.log (Recurrent.depth (Recurrent.quadratic a b)) = p.1
      simp [Recurrent.depth_quadratic a hb, b]
    · change (Recurrent.squash (Recurrent.rootReal (Recurrent.quadratic a b)) : ℝ) = p.2
      simp [Recurrent.rootReal_quadratic a hb, a]

private noncomputable def Recurrent.parabola (t y : ℝ) : ℝ :=
  (y / (2 * Real.exp (-t)))^2 - (Real.exp (-t))^2

private theorem Recurrent.parabola_cont (t : ℝ) : Continuous (Recurrent.parabola t) := by
  unfold Recurrent.parabola
  fun_prop

private theorem Recurrent.ray_right (t : ℝ) {p : Recurrent.Plane} (hp : p ∈ Recurrent.ray) : Recurrent.parabola t p.2 < p.1 := by
  have h := Real.exp_pos (-t)
  have hp₂ : p.2 = 0 := hp.2
  have hp₁ : 0 ≤ p.1 := hp.1
  rw [hp₂]
  simp only [Recurrent.parabola, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub]
  nlinarith

private theorem Recurrent.parabola_compare {p : Recurrent.Plane} (hp : p ∈ Recurrent.rayᶜ) (t : ℝ) :
    p.1 - Recurrent.parabola t p.2 =
      ((Real.exp (-t))^2-(Recurrent.depth p)^2) *
      (1 + (Recurrent.rootReal p)^2/(Real.exp (-t))^2) := by
  have h := Recurrent.quadratic_coordinates hp
  have hx : (Recurrent.rootReal p)^2-(Recurrent.depth p)^2 = p.1 := congrArg Prod.fst h
  have hy : 2*(Recurrent.rootReal p)*(Recurrent.depth p) = p.2 := congrArg Prod.snd h
  unfold Recurrent.parabola
  rw [← hx, ← hy]
  field_simp [(Real.exp_pos (-t)).ne']
  ring

private theorem Recurrent.gate_left {p : Recurrent.Plane} (hp : p ∈ Recurrent.rayᶜ) {t : ℝ} (ht : (Recurrent.cutChart p).1 < t) :
    p.1 < Recurrent.parabola t p.2 := by
  change -Real.log (Recurrent.depth p) < t at ht
  have hb := Recurrent.depth_pos hp
  have he : Real.exp (-t) < Recurrent.depth p := by
    rw [← Real.exp_log hb]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hdiff : (Real.exp (-t))^2 - (Recurrent.depth p)^2 < 0 := by
    nlinarith [sq_nonneg (Recurrent.depth p - Real.exp (-t)), Real.exp_pos (-t)]
  have hfac : 0 < 1 + (Recurrent.rootReal p)^2 / (Real.exp (-t))^2 := by positivity
  have := mul_neg_of_neg_of_pos hdiff hfac
  rw [← Recurrent.parabola_compare hp t] at this
  linarith

private theorem Recurrent.gate_middle {p : Recurrent.Plane} {t : ℝ} (hp : p.1 = Recurrent.parabola t p.2) :
    p ∈ Recurrent.rayᶜ ∧ (Recurrent.cutChart p).1 = t := by
  have hpc : p ∈ Recurrent.rayᶜ := fun hr => (Recurrent.ray_right t hr).ne' hp
  refine ⟨hpc, ?_⟩
  have he := Recurrent.parabola_compare hpc t
  rw [sub_eq_zero.mpr hp] at he
  have hfac : 0 < 1 + (Recurrent.rootReal p)^2 / (Real.exp (-t))^2 := by positivity
  have hh : (Real.exp (-t))^2 - (Recurrent.depth p)^2 = 0 :=
    (mul_eq_zero.mp he.symm).resolve_right hfac.ne'
  have hd : Recurrent.depth p = Real.exp (-t) := by
    nlinarith [Recurrent.depth_pos hpc, Real.exp_pos (-t)]
  change -Real.log (Recurrent.depth p) = t
  simp [hd]

-- A proposed separation pulls back to disjoint open pieces after cutting at a gate.
private theorem Recurrent.gate_preserves {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {E : Set X} {f : X → Y} (hE : IsClosed E) (hcont : ContinuousOn f Eᶜ)
    (hon : ∀ C ⊆ E, IsConnected C → IsConnected (f '' C))
    (hgate : ∀ x ∈ E, ∀ z ∈ Eᶜ, ∀ U, IsOpen U → f x ∈ U →
      ∃ N M : Set X, IsOpen N ∧ IsOpen M ∧ E ⊆ N ∧ z ∈ M ∧ Disjoint N M ∧
        f '' (N ∪ M)ᶜ ⊆ U) : IsConnectedMap f := by
  classical
  intro C hc
  by_cases hCE : C ⊆ E
  · exact hon C hCE hc
  by_cases hCc : C ⊆ Eᶜ
  · exact hc.image _ (hcont.mono hCc)
  obtain ⟨x, hx, hxE'⟩ := Set.not_subset.mp hCc
  have hxE : x ∈ E := by simpa using hxE'
  obtain ⟨z, hz, hzE⟩ := Set.not_subset.mp hCE
  refine ⟨hc.nonempty.image _, ?_⟩
  intro U V hU hV hcover hu hv
  by_contra hnon
  have cover (p : X) (hp : p ∈ C) : f p ∈ U ∨ f p ∈ V :=
    hcover (Set.mem_image_of_mem _ hp)
  have prevent {U₁ V₁ : Set Y} (hU₁ : IsOpen U₁) (hV₁ : IsOpen V₁)
      (hcover₁ : ∀ p ∈ C, f p ∈ U₁ ∨ f p ∈ V₁)
      (hdis : ∀ p ∈ C, f p ∈ U₁ → f p ∈ V₁ → False)
      {a b : X} (ha : a ∈ C) (haE : a ∈ E) (haU : f a ∈ U₁)
      (hb : b ∈ C) (hbE : b ∈ Eᶜ) (hbV : f b ∈ V₁) : False := by
    obtain ⟨N, M, hN, hM, hEN, hbM, hNM, hrest⟩ := hgate a haE b hbE U₁ hU₁ haU
    let P := N ∪ (Eᶜ ∩ f ⁻¹' U₁)
    let Q := M ∩ f ⁻¹' V₁
    have hMc : M ⊆ Eᶜ := fun _ hm he => Set.disjoint_left.mp hNM (hEN he) hm
    have hP : IsOpen P := hN.union (hcont.isOpen_inter_preimage hE.isOpen_compl hU₁)
    have hQ : IsOpen Q := (hcont.mono hMc).isOpen_inter_preimage hM hV₁
    have hcoverPQ : C ⊆ P ∪ Q := by
      intro p hp
      by_cases hpN : p ∈ N
      · exact Or.inl (Or.inl hpN)
      have hpE : p ∈ Eᶜ := fun he => hpN (hEN he)
      rcases hcover₁ p hp with hpU | hpV
      · exact Or.inl (Or.inr ⟨hpE, hpU⟩)
      · by_cases hpM : p ∈ M
        · exact Or.inr ⟨hpM, hpV⟩
        · exact (hdis p hp (hrest (Set.mem_image_of_mem _ (show p ∈ (N ∪ M)ᶜ from
            fun h => h.elim hpN hpM))) hpV).elim
    obtain ⟨p, hp, hpP, hpQ⟩ := hc.isPreconnected P Q hP hQ hcoverPQ
      ⟨a, ha, Or.inl (hEN haE)⟩ ⟨b, hb, hbM, hbV⟩
    rcases hpP with hn | ⟨_, hpu⟩
    · exact Set.disjoint_left.mp hNM hn hpQ.1
    · exact hdis p hp hpu hpQ.2
  have hdis (p : X) (hp : p ∈ C) (hpU : f p ∈ U) (hpV : f p ∈ V) : False :=
    hnon ⟨f p, Set.mem_image_of_mem _ hp, hpU, hpV⟩
  have left {a b : X} (ha : a ∈ C) (haE : a ∈ E) (haU : f a ∈ U)
      (hb : b ∈ C) (hbE : b ∈ Eᶜ) (hbV : f b ∈ V) : False :=
    prevent hU hV cover hdis ha haE haU hb hbE hbV
  have right {a b : X} (ha : a ∈ C) (haE : a ∈ E) (haV : f a ∈ V)
      (hb : b ∈ C) (hbE : b ∈ Eᶜ) (hbU : f b ∈ U) : False :=
    prevent hV hU (fun p hp => (cover p hp).symm) (fun p hp h₁ h₂ => hdis p hp h₂ h₁)
      ha haE haV hb hbE hbU
  rcases cover x hx with hxU | hxV
  · rcases cover z hz with hzU | hzV
    · obtain ⟨_, ⟨b, hb, rfl⟩, hbV⟩ := hv
      by_cases hbE : b ∈ E
      · exact right hb hbE hbV hz hzE hzU
      · exact left hx hxE hxU hb hbE hbV
    · exact left hx hxE hxU hz hzE hzV
  · rcases cover z hz with hzU | hzV
    · exact right hx hxE hxV hz hzE hzU
    · obtain ⟨_, ⟨b, hb, rfl⟩, hbU⟩ := hu
      by_cases hbE : b ∈ E
      · exact left hb hbE hbU hz hzE hzV
      · exact right hx hxE hxV hb hbE hbU


-- The fresh representative and reserve argument is adapted from the checked
-- sibling proof of Gro-Tsen's MathOverflow 260589 example by MrSeizy.
private theorem Recurrent.freshPoint {α β : Type} (s : Set β) (g : α → β)
    (h : Cardinal.mk α < Cardinal.mk s) : ∃ x ∈ s, x ∉ Set.range g := by
  by_contra! hn
  exact h.not_ge ((Cardinal.mk_le_mk_of_subset hn).trans Cardinal.mk_range_le)

private theorem Recurrent.distinctRepresentatives {ι β : Type} (S : ι → Set β) (h : ∀ i, Cardinal.mk ι ≤ Cardinal.mk (S i)) :
    ∃ f : ι → β, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  obtain ⟨Cardinal.ord, wf, ho⟩ := Cardinal.exists_ord_eq_type_lt ι
  have step (i : ι) (g : ∀ j : ι, j < i → β) :
      ∃ x ∈ S i, x ∉ Set.range (fun j : Set.Iio i => g j.1 j.2) :=
    Recurrent.freshPoint _ _ ((Cardinal.mk_Iio_lt i ho).trans_le (h i))
  let choosePoint (i : ι) (g : ∀ j : ι, j < i → β) := (step i g).choose
  let f := wellFounded_lt.fix choosePoint
  have spec (i : ι) : f i ∈ S i ∧ f i ∉ Set.range (fun j : Set.Iio i => f j.1) := by
    have eqn : f i = choosePoint i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    exact eqn ▸ (step i (fun j _ => f j)).choose_spec
  have ne_of_before {i j : ι} (hij : i < j) : f i ≠ f j := fun he =>
    (spec j).2 ⟨⟨i, hij⟩, he⟩
  refine ⟨f, ?_, fun i => (spec i).1⟩
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (ne_of_before hij he).elim
  · exact hij
  · exact (ne_of_before hij he.symm).elim

private theorem Recurrent.reserveRepresentatives {ι β : Type} (S : ι → Set β) (hi : Cardinal.mk ι ≤ Cardinal.continuum)
    (hb : Cardinal.mk β = Cardinal.continuum) (h : ∀ i, Cardinal.continuum ≤ Cardinal.mk (S i)) :
    ∃ f : ι → β, Function.Injective f ∧ (∀ i, f i ∈ S i) ∧ Cardinal.mk ((Set.range f)ᶜ : Set β) = Cardinal.continuum := by
  classical
  let T : ι ⊕ ℝ → Set β := Sum.elim S (fun _ => Set.univ)
  have hc : Cardinal.mk (ι ⊕ ℝ) ≤ Cardinal.continuum := by
    simpa only [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_real, Cardinal.continuum_add_self] using
      (add_le_add hi (le_refl Cardinal.continuum))
  obtain ⟨g, hg, hgT⟩ := Recurrent.distinctRepresentatives T (fun i => hc.trans (by
    cases i with
    | inl i => exact h i
    | inr r => simp [T, hb]))
  let f (i : ι) := g (Sum.inl i)
  have hr (r : ℝ) : g (Sum.inr r) ∉ Set.range f := by
    rintro ⟨i, he⟩
    cases hg he
  let k (r : ℝ) : ((Set.range f)ᶜ : Set β) := ⟨g (Sum.inr r), hr r⟩
  have hk : Function.Injective k := fun _ _ he => Sum.inr.inj (hg (congrArg Subtype.val he))
  exact ⟨f, hg.comp Sum.inl_injective, fun i => hgT (.inl i),
    (Cardinal.mk_set_le _ |>.trans_eq hb).antisymm (Cardinal.mk_real ▸ Cardinal.mk_le_of_injective hk)⟩

private theorem Recurrent.completeRepresentatives {α β : Type} {S : Set β} (A : S → Set α)
    (hα : Cardinal.mk α = Cardinal.continuum) (hS : Cardinal.mk S ≤ Cardinal.continuum) (hSc : Cardinal.mk (Sᶜ : Set β) = Cardinal.continuum)
    (hA : ∀ s, Cardinal.continuum ≤ Cardinal.mk (A s)) :
    ∃ b : α ≃ β, ∀ s : S, b.symm s ∈ A s := by
  classical
  obtain ⟨a, hai, ha, hac⟩ := Recurrent.reserveRepresentatives A hS hα hA
  let ea := Equiv.ofInjective a hai
  let ec := (Cardinal.eq.mp (hac.trans hSc.symm)).some
  let b := (Equiv.Set.sumCompl (Set.range a)).symm.trans
    ((Equiv.sumCongr ea.symm ec).trans (Equiv.Set.sumCompl S))
  refine ⟨b, fun s => ?_⟩
  have he : b (a s) = (s : β) := by
    have hsplit : (Equiv.Set.sumCompl (Set.range a)).symm (a s) = Sum.inl (ea s) :=
      Equiv.Set.sumCompl_symm_apply_of_mem (Set.mem_range_self s)
    simp only [b, Equiv.trans_apply, hsplit, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_apply_apply, Equiv.Set.sumCompl_apply_inl]
  rw [← he, b.symm_apply_apply]
  exact ha s

private abbrev Recurrent.RayInterval := {q : ℚ × ℚ // 0 ≤ q.1 ∧ q.1 < q.2}

private def Recurrent.rayIntervalSet (i : Recurrent.RayInterval) : Set Recurrent.ray :=
  {p | (p.1.1 : ℝ) ∈ Set.Ioo (i.1.1 : ℝ) (i.1.2 : ℝ)}

private theorem Recurrent.rayInterval_lower (i : Recurrent.RayInterval) : Cardinal.continuum ≤ Cardinal.mk (Recurrent.rayIntervalSet i) := by
  let a : ℝ := i.1.1
  let b : ℝ := i.1.2
  have ha : 0 ≤ a := by
    dsimp [a]
    exact_mod_cast i.2.1
  have hab : a < b := by
    dsimp [a, b]
    exact_mod_cast i.2.2
  let f (x : Set.Ioo a b) : Recurrent.rayIntervalSet i :=
    ⟨⟨(x, 0), ⟨ha.trans x.2.1.le, rfl⟩⟩, x.2⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun p : Recurrent.rayIntervalSet i => p.1.1.1) he)
  exact (Cardinal.mk_Ioo_real hab).symm.le.trans (Cardinal.mk_le_of_injective hf)

private theorem Recurrent.ray_card : Cardinal.mk Recurrent.ray = Cardinal.continuum := by
  have hp : Cardinal.mk Recurrent.Plane = Cardinal.continuum := by simp [Recurrent.Plane, Cardinal.mk_prod, Cardinal.mk_real]
  let i : Recurrent.RayInterval := ⟨(0,1), by norm_num⟩
  exact ((Cardinal.mk_set_le Recurrent.ray).trans_eq hp).antisymm
    ((Recurrent.rayInterval_lower i).trans (Cardinal.mk_set_le _))

private theorem Recurrent.arcCardLower {a b : ℝ} (hab : a < b) :
    Cardinal.continuum ≤ Cardinal.mk (Recurrent.lateralArc Recurrent.recurrentMap a b) := by
  let f (x : Set.Ioo a b) : Recurrent.lateralArc Recurrent.recurrentMap a b :=
    ⟨Recurrent.recurrentMap (x, 1), ⟨x, Set.Ioo_subset_Icc_self x.2, rfl⟩⟩
  have hi : Function.Injective f := fun x y he =>
    Subtype.ext (Recurrent.lateral_injective (congrArg Subtype.val he))
  exact (Cardinal.mk_Ioo_real hab).symm.le.trans (Cardinal.mk_le_of_injective hi)

private noncomputable def Recurrent.assigned : Set Recurrent.residual :=
  {p | ∃ i : Recurrent.RayInterval, p.1 ∈ Recurrent.track (Encodable.encode i + 1)}

private theorem Recurrent.assigned_compl_card : Cardinal.mk ((Recurrent.assignedᶜ : Set Recurrent.residual)) = Cardinal.continuum := by
  have hp : Cardinal.mk Recurrent.Plane = Cardinal.continuum := by simp [Recurrent.Plane, Cardinal.mk_prod, Cardinal.mk_real]
  apply le_antisymm (((Cardinal.mk_set_le _).trans (Cardinal.mk_set_le Recurrent.residual)).trans_eq hp)
  have hR : (Recurrent.residual ∩ Set.univ).Nonempty := by simpa using Recurrent.residual_nonempty
  obtain ⟨j, hj, _, _⟩ := Recurrent.find_arc 0 isOpen_univ isOpen_univ hR hR
  let f (p : Recurrent.stageArc j) : (Recurrent.assignedᶜ : Set Recurrent.residual) :=
    ⟨⟨p, Recurrent.track_subset_residual 0 (Recurrent.arc_subset_track hj p.2)⟩, by
      rintro ⟨i, hi⟩
      exact Set.disjoint_left.mp (Recurrent.tracks_disjoint (show 0 ≠ Encodable.encode i + 1 by omega))
        (Recurrent.arc_subset_track hj p.2) hi⟩
  have hf : Function.Injective f := fun p q he =>
    Subtype.ext (congrArg (fun r : (Recurrent.assignedᶜ : Set Recurrent.residual) => r.1.1) he)
  exact (Recurrent.arcCardLower (a := 2*(j : ℝ)+1) (b := 2*(j : ℝ)+2) (by linarith)).trans
    (Cardinal.mk_le_of_injective hf)

private theorem Recurrent.ray_matching :
    ∃ b : Recurrent.ray ≃ Recurrent.residual, ∀ i : Recurrent.RayInterval, ∀ p : Recurrent.residual,
      p.1 ∈ Recurrent.track (Encodable.encode i + 1) → b.symm p ∈ Recurrent.rayIntervalSet i := by
  classical
  have hp : Cardinal.mk Recurrent.Plane = Cardinal.continuum := by simp [Recurrent.Plane, Cardinal.mk_prod, Cardinal.mk_real]
  have hS : Cardinal.mk Recurrent.assigned ≤ Cardinal.continuum := ((Cardinal.mk_set_le _).trans (Cardinal.mk_set_le Recurrent.residual)).trans_eq hp
  let iOf (p : Recurrent.assigned) : Recurrent.RayInterval := p.2.choose
  obtain ⟨b, hb⟩ := Recurrent.completeRepresentatives (fun p : Recurrent.assigned => Recurrent.rayIntervalSet (iOf p))
    Recurrent.ray_card hS Recurrent.assigned_compl_card (fun p => Recurrent.rayInterval_lower (iOf p))
  refine ⟨b, fun i p hp => ?_⟩
  let y : Recurrent.assigned := ⟨p, ⟨i, hp⟩⟩
  have hiy : iOf y = i := by
    by_contra h
    have hne : Encodable.encode (iOf y) + 1 ≠ Encodable.encode i + 1 := by
      intro heq
      exact h (Encodable.encode_injective (Nat.add_right_cancel heq))
    exact Set.disjoint_left.mp (Recurrent.tracks_disjoint hne) (show p.1 ∈ Recurrent.track
      (Encodable.encode (iOf y) + 1) from y.2.choose_spec) hp
  have h := hb y
  rw [hiy] at h
  exact h

private theorem Recurrent.containsInterval {C : Set Recurrent.Plane} (hC : C ⊆ Recurrent.ray) (hc : IsConnected C)
    (hn : C.Nontrivial) :
    ∃ i : Recurrent.RayInterval, ∀ p ∈ Recurrent.rayIntervalSet i, (p : Recurrent.Plane) ∈ C := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  have hx0 : x.2 = 0 := (hC hx).2
  have hy0 : y.2 = 0 := (hC hy).2
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Prod.ext h (hx0.trans hy0.symm))
  let a : ℝ := min x.1 y.1
  let b : ℝ := max x.1 y.1
  have hab : a < b := min_lt_max.mpr hxy'
  have ha : 0 ≤ a := le_min (hC hx).1 (hC hy).1
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  obtain ⟨r, hqr, hrb⟩ := exists_rat_btwn hqb
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast (ha.trans haq.le)
  have hqr' : q < r := by exact_mod_cast hqr
  let i : Recurrent.RayInterval := ⟨(q,r), hq, hqr'⟩
  refine ⟨i, fun p hp => ?_⟩
  have hproj : IsConnected (Prod.fst '' C) := hc.image _ continuous_fst.continuousOn
  have ham : a ∈ Prod.fst '' C := by
    rcases le_total x.1 y.1 with h | h
    · simpa [a, min_eq_left h] using Set.mem_image_of_mem Prod.fst hx
    · simpa [a, min_eq_right h] using Set.mem_image_of_mem Prod.fst hy
  have hbm : b ∈ Prod.fst '' C := by
    rcases le_total x.1 y.1 with h | h
    · simpa [b, max_eq_right h] using Set.mem_image_of_mem Prod.fst hy
    · simpa [b, max_eq_left h] using Set.mem_image_of_mem Prod.fst hx
  obtain ⟨z, hz, hzp⟩ := hproj.isPreconnected.ordConnected.out ham hbm
    (show (p : Recurrent.Plane).1 ∈ Set.Icc a b from ⟨haq.le.trans hp.1.le, hp.2.le.trans hrb.le⟩)
  have hz0 : z.2 = 0 := (hC hz).2
  have hp0 : (p : Recurrent.Plane).2 = 0 := p.2.2
  exact Prod.ext hzp (hz0.trans hp0.symm) ▸ hz

private theorem Recurrent.plane_counterexample_arc :
    ∃ (f : Recurrent.Plane ≃ Recurrent.Plane) (γ : ℝ → Recurrent.Plane), IsConnectedMap f ∧ Continuous γ ∧ Function.Injective γ ∧
      IsCompact (γ '' Set.Icc 0 1) ∧ IsConnected (γ '' Set.Icc 0 1) ∧ ¬ IsConnected (f ⁻¹' (γ '' Set.Icc 0 1)) := by
  classical
  obtain ⟨b, hb⟩ := Recurrent.ray_matching
  have hTube : Set.BijOn Recurrent.recurrentMap Recurrent.strip (Recurrent.recurrentMap '' Recurrent.strip) :=
    ⟨fun _ hp => Set.mem_image_of_mem _ hp,
      (Recurrent.tubeMap_inj Recurrent.scheduled Recurrent.scheduled_open).mono
        (show Recurrent.strip ⊆ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 from fun _ hp =>
          ⟨trivial, Set.Ioo_subset_Icc_self hp.2⟩),
      fun _ hp => hp⟩
  have hd : Set.BijOn (Recurrent.recurrentMap ∘ Recurrent.cutChart) Recurrent.rayᶜ Recurrent.residualᶜ := by
    change Set.BijOn (Recurrent.recurrentMap ∘ Recurrent.cutChart) Recurrent.rayᶜ (Recurrent.recurrentMap '' Recurrent.strip)ᶜᶜ
    rw [compl_compl]
    exact hTube.comp Recurrent.cutChart_bij
  let d := Set.BijOn.equiv (Recurrent.recurrentMap ∘ Recurrent.cutChart) hd
  let f := (Equiv.Set.sumCompl Recurrent.ray).symm.trans
    ((Equiv.sumCongr b d).trans (Equiv.Set.sumCompl Recurrent.residual))
  have hfr (p : Recurrent.Plane) (hp : p ∈ Recurrent.ray) : f p = (b ⟨p, hp⟩ : Recurrent.Plane) := by
    simp only [f, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hp,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
  have hfo (p : Recurrent.Plane) (hp : p ∈ Recurrent.rayᶜ) : f p = Recurrent.recurrentMap (Recurrent.cutChart p) := by
    simp only [f, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hp,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.Set.sumCompl_apply_inr]
    rfl
  have hcont : ContinuousOn f Recurrent.rayᶜ :=
    ((Recurrent.tubeMap_cont Recurrent.scheduled Recurrent.scheduled_open).comp Recurrent.cutChart_cont Recurrent.cutChart_bij.1).congr hfo
  have image_ray {C : Set Recurrent.Plane} (hC : C ⊆ Recurrent.ray) : f '' C ⊆ Recurrent.residual := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hfr p (hC hp)]
    exact (b ⟨p, hC hp⟩).2
  have track_in_image {C : Set Recurrent.Plane} (hC : C ⊆ Recurrent.ray) (hc : IsConnected C)
      (hn : C.Nontrivial) : ∃ m, Recurrent.track m ⊆ f '' C := by
    obtain ⟨i, hi⟩ := Recurrent.containsInterval hC hc hn
    refine ⟨Encodable.encode i + 1, ?_⟩
    intro p hp
    let q : Recurrent.residual := ⟨p, Recurrent.track_subset_residual _ hp⟩
    let x := b.symm q
    refine ⟨x, hi x (hb i q hp), ?_⟩
    rw [hfr (x : Recurrent.Plane) x.2]
    exact congrArg Subtype.val (b.apply_symm_apply q)
  have hf : IsConnectedMap f := by
    apply Recurrent.gate_preserves Recurrent.ray_closed hcont
    · intro C hC hc
      rcases C.subsingleton_or_nontrivial with hs | hn
      · exact ⟨hc.nonempty.image _, (hs.image f).isPreconnected⟩
      obtain ⟨m, hm⟩ := track_in_image hC hc hn
      exact (Recurrent.track_connected m).subset_closure hm ((image_ray hC).trans (Recurrent.track_dense m))
    · intro x hx z hz U hU hxU
      have hxL : f x ∈ Recurrent.residual := by
        rw [hfr x hx]
        exact (b ⟨x, hx⟩).2
      obtain ⟨t, htz, htU⟩ := Recurrent.recurrent_sections hU ⟨f x, hxU, hxL⟩ (Recurrent.cutChart z).1
      let N : Set Recurrent.Plane := {p | Recurrent.parabola t p.2 < p.1}
      let M : Set Recurrent.Plane := {p | p.1 < Recurrent.parabola t p.2}
      have hpcont := (Recurrent.parabola_cont t).comp (continuous_snd : Continuous (Prod.snd : Recurrent.Plane → ℝ))
      refine ⟨N, M, isOpen_lt hpcont continuous_fst, isOpen_lt continuous_fst hpcont,
        fun _ hp => Recurrent.ray_right t hp, Recurrent.gate_left hz htz,
        Set.disjoint_left.mpr (fun p hp hn => (show Recurrent.parabola t p.2 < p.1 from hp).not_gt hn), ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have heq : p.1 = Recurrent.parabola t p.2 := le_antisymm
        (le_of_not_gt (fun h => hp (Or.inl h))) (le_of_not_gt (fun h => hp (Or.inr h)))
      obtain ⟨hpc, hpt⟩ := Recurrent.gate_middle heq
      rw [hfo p hpc]
      apply htU
      exact Set.mem_image_of_mem _ ⟨hpt, Set.Ioo_subset_Icc_self (Recurrent.cutChart_bij.1 hpc).2⟩
  -- Every nondegenerate connected subset of the Recurrent.ray has dense Set.image in the Recurrent.residual set.
  let T := Recurrent.lateralArc Recurrent.recurrentMap 0 1
  have hT : IsConnected T := Recurrent.lateralArc_connected Recurrent.scheduled Recurrent.scheduled_open (by norm_num)
  have hTclosed : IsClosed T := Recurrent.lateralArc_closed Recurrent.scheduled Recurrent.scheduled_open 0 1
  have hTr : T ⊆ Recurrent.residual := by
    rintro _ ⟨x, _, rfl⟩
    exact Recurrent.tube_lateral Recurrent.scheduled Recurrent.scheduled_open x
  let C := f ⁻¹' T
  let s := Recurrent.tubeStage Recurrent.scheduled Recurrent.scheduled_open 1
  let γ : ℝ → Recurrent.Plane := fun x => s (x, 1)
  have hγ : Continuous γ := s.continuous.comp (continuous_id.prodMk continuous_const)
  have heq : T = γ '' Set.Icc 0 1 := Recurrent.lateralArc_eq_stage Recurrent.scheduled Recurrent.scheduled_open (n := 1) (by norm_num)
  refine ⟨f, γ, hf, hγ, ?_, isCompact_Icc.image hγ, heq ▸ hT, ?_⟩
  · intro a b hab
    exact congrArg Prod.fst (s.injective hab)
  rw [← heq]
  intro hC
  have hCr : C ⊆ Recurrent.ray := by
    intro p hp
    by_contra h
    have hpL := hTr hp
    rw [hfo p h] at hpL
    exact hpL (Set.mem_image_of_mem _ (Recurrent.cutChart_bij.1 h))
  have hn : C.Nontrivial := by
    let u := Recurrent.recurrentMap (0, 1)
    let v := Recurrent.recurrentMap (1, 1)
    have hu : u ∈ T := ⟨0, by simp, rfl⟩
    have hv : v ∈ T := ⟨1, by simp, rfl⟩
    refine ⟨f.symm u, by simpa [C] using hu, f.symm v, by simpa [C] using hv, ?_⟩
    intro h
    have huv := f.symm.injective h
    exact zero_ne_one (Recurrent.lateral_injective huv)
  obtain ⟨m, hm⟩ := track_in_image hCr hC hn
  have hsub : Recurrent.track m ⊆ T := hm.trans (Set.image_preimage_subset _ _)
  have hall : Recurrent.residual ⊆ T := (Recurrent.track_dense m).trans (closure_minimal hsub hTclosed)
  obtain ⟨x, hx, he⟩ := hall (Recurrent.tube_lateral Recurrent.scheduled Recurrent.scheduled_open 2)
  have hxe : x = 2 := Recurrent.lateral_injective he
  have hxle : x ≤ 1 := hx.2
  linarith


private theorem Recurrent.connected_map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hf : IsConnectedMap f) (hg : IsConnectedMap g) : IsConnectedMap (g ∘ f) := by
  intro s hs
  simpa only [Set.image_image, Function.comp_def] using hg (hf hs)

private theorem Recurrent.connected_map_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsConnectedMap e := by
  intro s hs
  exact hs.image e e.continuous.continuousOn

private theorem Recurrent.plane_counterexample : ∃ f : Recurrent.Plane ≃ Recurrent.Plane, IsConnectedMap f ∧ ¬ IsConnectedMap f.symm := by
  obtain ⟨f, γ, hf, _, _, _, hT, hbad⟩ := Recurrent.plane_counterexample_arc
  refine ⟨f, hf, fun hinv => hbad ?_⟩
  rw [← Equiv.image_symm_eq_preimage]
  exact hinv hT

theorem Opn.mathoverflow_235893_refuted :
    ¬ (∀ n > 1, ∀ (f : ℝ^n ≃ ℝ^n), IsConnectedMap f → IsConnectedMap f.symm) := by
  intro h
  obtain ⟨f, hf, hnf⟩ := Recurrent.plane_counterexample
  let e : (ℝ^2) ≃ₜ Recurrent.Plane :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  let F := e.toEquiv.trans (f.trans e.symm.toEquiv)
  have hF : IsConnectedMap F := by
    change IsConnectedMap (e.symm ∘ f ∘ e)
    exact Recurrent.connected_map_comp (Recurrent.connected_map_comp (Recurrent.connected_map_homeo e) hf)
      (Recurrent.connected_map_homeo e.symm)
  have hFs := h 2 (by decide) F hF
  have hback := Recurrent.connected_map_comp
    (Recurrent.connected_map_comp (Recurrent.connected_map_homeo e.symm) hFs) (Recurrent.connected_map_homeo e)
  apply hnf
  have heq : (⇑e ∘ ⇑F.symm ∘ ⇑e.symm) = (f.symm : Recurrent.Plane → Recurrent.Plane) := by
    funext p
    change e (e.symm (f.symm (e (e.symm p)))) = f.symm p
    simp
  rwa [heq] at hback
