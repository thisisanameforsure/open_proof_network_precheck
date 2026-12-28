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

/-! Beck–Fiala theorem and conjecture — imported from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/BeckFialaConjecture.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

/- Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under the Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0.
Source: https://github.com/gdahia/Komlos/tree/6a70b2b0ebef38d8363e5b2bf14c51159aae7d07.
Mathematics: Sankeerth Rao Karingula and Shachar Lovett, arXiv:2609.20979.
The Lean 4.33 compatibility changes and the incidence-matrix specialization
follow the Apache-2.0 Left to Solve file proofs/BeckFiala.beck_fiala_conjecture.lean
at commit cfc013403c8f4d01fca894a663a24bad8223e6b5. That port is credited
to @TheWaler (Rowan, adapting Codex's Sunstead version), Left to Solve PR 5699.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
OPN port by Haowei Li (https://orcid.org/0000-0002-1268-6586,
math-volunteer-bc355864) with OpenAI Codex. Restored Dahia's original
declaration names and adapted module-local helpers for OPN's kernel checker. -/

private def Komlos.IsColouring {n : Type*} (χ : n → ℝ) : Prop := ∀ j, χ j = 1 ∨ χ j = -1

private def Komlos.ofBool {n : Type*} (b : n → Bool) : n → ℝ := fun j ↦ if b j then 1 else -1

private lemma Komlos.isColouring_ofBool {n : Type*} (b : n → Bool) : Komlos.IsColouring (Komlos.ofBool b) := by
  intro j
  by_cases h : b j <;> simp [Komlos.ofBool, h]

private lemma Komlos.IsColouring.abs_eq_one {n : Type*} {χ : n → ℝ} (hχ : Komlos.IsColouring χ) (j : n) : |χ j| = 1 := by
  rcases hχ j with h | h <;> simp [h]

private lemma Komlos.exists_ofBool_eq {n : Type*} {χ : n → ℝ} (hχ : Komlos.IsColouring χ) : ∃ b, Komlos.ofBool b = χ := by
  classical
  refine ⟨fun j ↦ decide (χ j = 1), ?_⟩
  funext j
  rcases hχ j with h | h <;> rw [Komlos.ofBool, h] <;> norm_num

private noncomputable def Komlos.colouringDiscrepancy {m : Type*} {n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (χ : n → ℝ) : ℝ := ‖Matrix.mulVec A χ‖

private noncomputable def Komlos.discrepancy {m : Type*} {n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ⨅ b : n → Bool, Komlos.colouringDiscrepancy A (Komlos.ofBool b)

private lemma Komlos.colouringDiscrepancy_le_iff {m : Type*} {n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {χ : n → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    Komlos.colouringDiscrepancy A χ ≤ C ↔ ∀ i, |∑ j, A i j * χ j| ≤ C := by
  rw [Komlos.colouringDiscrepancy, pi_norm_le_iff_of_nonneg hC]
  simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]

private lemma Komlos.colouringDiscrepancy_nonneg {m : Type*} {n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (χ : n → ℝ) :
    0 ≤ Komlos.colouringDiscrepancy A χ := norm_nonneg _

private lemma Komlos.colouringDiscrepancy_add_le {m : Type*} {n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) (χ : n → ℝ) :
    Komlos.colouringDiscrepancy (A + B) χ ≤ Komlos.colouringDiscrepancy A χ + Komlos.colouringDiscrepancy B χ := by
  simpa [Komlos.colouringDiscrepancy, Matrix.add_mulVec] using norm_add_le (Matrix.mulVec A χ) (Matrix.mulVec B χ)

private lemma Komlos.colouringDiscrepancy_le_of_abs_le {m : Type*} {n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {χ : n → ℝ} (hχ : Komlos.IsColouring χ)
    {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, |A i j| ≤ c) :
    Komlos.colouringDiscrepancy A χ ≤ Fintype.card n * c := by
  rw [Komlos.colouringDiscrepancy_le_iff (by positivity)]
  intro i
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ c) ?_).trans_eq (by simp)
  intro j _
  rw [abs_mul, hχ.abs_eq_one, mul_one]
  exact hA i j

private lemma Komlos.colouringDiscrepancy_smul {m : Type*} {n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) (χ : n → ℝ) :
    Komlos.colouringDiscrepancy (c • A) χ = |c| * Komlos.colouringDiscrepancy A χ := by
  rw [Komlos.colouringDiscrepancy, Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs, Komlos.colouringDiscrepancy]

private lemma Komlos.discrepancy_smul {m : Type*} {n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) : Komlos.discrepancy (c • A) = |c| * Komlos.discrepancy A := by
  simp_rw [Komlos.discrepancy, Komlos.colouringDiscrepancy_smul, Real.mul_iInf_of_nonneg (abs_nonneg c)]

private lemma Komlos.discrepancy_le_colouringDiscrepancy {m : Type*} {n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {χ : n → ℝ} (hχ : Komlos.IsColouring χ) :
    Komlos.discrepancy A ≤ Komlos.colouringDiscrepancy A χ := by
  obtain ⟨b, rfl⟩ := Komlos.exists_ofBool_eq hχ
  exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) b

private lemma Komlos.exists_isColouring_colouringDiscrepancy_eq {m : Type*} {n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ∃ χ, Komlos.IsColouring χ ∧ Komlos.colouringDiscrepancy A χ = Komlos.discrepancy A := by
  obtain ⟨b, hb⟩ := Finite.exists_min fun b : n → Bool ↦ Komlos.colouringDiscrepancy A (Komlos.ofBool b)
  exact ⟨Komlos.ofBool b, Komlos.isColouring_ofBool b,
    le_antisymm (le_ciInf hb) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) b)⟩

private lemma Komlos.discrepancy_le_iff {m : Type*} {n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {C : ℝ} :
    Komlos.discrepancy A ≤ C ↔ ∃ χ, Komlos.IsColouring χ ∧ Komlos.colouringDiscrepancy A χ ≤ C := by
  constructor
  · intro h
    obtain ⟨χ, hχ, heq⟩ := Komlos.exists_isColouring_colouringDiscrepancy_eq A
    exact ⟨χ, hχ, heq.trans_le h⟩
  · rintro ⟨χ, hχ, h⟩
    exact (Komlos.discrepancy_le_colouringDiscrepancy hχ).trans h

private noncomputable def Komlos.mass {E : Type*} (P : E →₀ ℝ) : ℝ := P.sum fun _ r ↦ r

private noncomputable def Komlos.mean {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E →₀ ℝ) : E := P.sum fun x r ↦ r • x

private def Komlos.IsDist {E : Type*} (P : E →₀ ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ Komlos.mass P = 1
private theorem Komlos.IsDist.nonneg {E : Type*} {P : E →₀ ℝ} (h : Komlos.IsDist P) :
    ∀ x, 0 ≤ P x := h.1
private theorem Komlos.IsDist.mass_eq {E : Type*} {P : E →₀ ℝ} (h : Komlos.IsDist P) :
    Komlos.mass P = 1 := h.2

private lemma Komlos.mass_eq_sum {E : Type*} {P : E →₀ ℝ} {s : Finset E} (h : P.support ⊆ s) :
    Komlos.mass P = ∑ x ∈ s, P x :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

private lemma Komlos.mean_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {P : E →₀ ℝ} {s : Finset E} (h : P.support ⊆ s) :
    Komlos.mean P = ∑ x ∈ s, P x • x :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

private lemma Komlos.mass_add {E : Type*} (P Q : E →₀ ℝ) : Komlos.mass (P + Q) = Komlos.mass P + Komlos.mass Q :=
  Finsupp.sum_add_index' (by simp) (by simp)

private lemma Komlos.mass_smul {E : Type*} (c : ℝ) (P : E →₀ ℝ) : Komlos.mass (c • P) = c * Komlos.mass P := by
  simp [Komlos.mass, Finsupp.sum_smul_index', Finsupp.mul_sum]

private lemma Komlos.mean_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (P : E →₀ ℝ) :
    Komlos.mean (c • P) = c • Komlos.mean P := by
  simp [Komlos.mean, Finsupp.sum_smul_index', Finsupp.smul_sum, mul_smul]

private lemma Komlos.mass_nonneg {E : Type*} {P : E →₀ ℝ} (h : ∀ x, 0 ≤ P x) : 0 ≤ Komlos.mass P := by
  apply Finset.sum_nonneg
  intro x _
  exact h x

private lemma Komlos.mass_mono {E : Type*} {P Q : E →₀ ℝ} (h : P ≤ Q) : Komlos.mass P ≤ Komlos.mass Q := by
  rw [← add_sub_cancel P Q, Komlos.mass_add, le_add_iff_nonneg_right]
  apply Komlos.mass_nonneg
  intro x
  exact sub_nonneg.mpr (Finsupp.le_def.1 h x)

private lemma Komlos.support_inf_subset {E : Type*} {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s)
    (hQ : Q.support ⊆ s) : (P ⊓ Q).support ⊆ s := by
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.inf_apply] at hx
  rcases eq_or_ne (P x) 0 with h | h
  · exact hQ (Finsupp.mem_support_iff.2 (by grind))
  · exact hP (Finsupp.mem_support_iff.2 h)

private lemma Komlos.support_sup_subset {E : Type*} {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s)
    (hQ : Q.support ⊆ s) : (P ⊔ Q).support ⊆ s := by
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.sup_apply] at hx
  rcases eq_or_ne (P x) 0 with h | h
  · exact hQ (Finsupp.mem_support_iff.2 (by grind))
  · exact hP (Finsupp.mem_support_iff.2 h)

private lemma Komlos.mass_sup_add_mass_inf {E : Type*} (P Q : E →₀ ℝ) :
    Komlos.mass (P ⊔ Q) + Komlos.mass (P ⊓ Q) = Komlos.mass P + Komlos.mass Q := by
  classical
  rw [Komlos.mass_eq_sum (Komlos.support_sup_subset (P := P) (Q := Q) Finset.subset_union_left Finset.subset_union_right),
    Komlos.mass_eq_sum (Komlos.support_inf_subset (P := P) (Q := Q) Finset.subset_union_left Finset.subset_union_right),
    Komlos.mass_eq_sum (P := P) (s := P.support ∪ Q.support) Finset.subset_union_left,
    Komlos.mass_eq_sum (P := Q) (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr with x
  rw [Finsupp.sup_apply, Finsupp.inf_apply, add_comm, min_add_max]

private lemma Komlos.mean_sup_add_mean_inf {E : Type*} [AddCommGroup E] [Module ℝ E] (P Q : E →₀ ℝ) :
    Komlos.mean (P ⊔ Q) + Komlos.mean (P ⊓ Q) = Komlos.mean P + Komlos.mean Q := by
  classical
  rw [Komlos.mean_eq_sum (Komlos.support_sup_subset (P := P) (Q := Q) Finset.subset_union_left Finset.subset_union_right),
    Komlos.mean_eq_sum (Komlos.support_inf_subset (P := P) (Q := Q) Finset.subset_union_left Finset.subset_union_right),
    Komlos.mean_eq_sum (P := P) (s := P.support ∪ Q.support) Finset.subset_union_left,
    Komlos.mean_eq_sum (P := Q) (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr with x
  rw [Finsupp.sup_apply, Finsupp.inf_apply, ← add_smul, ← add_smul, add_comm, min_add_max]

private lemma Komlos.mean_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {S : E →₀ ℝ} (hS : Komlos.IsDist S)
    {s : Finset E} (h : S.support ⊆ s) : Komlos.mean S ∈ convexHull ℝ (s : Set E) := by
  refine Finset.mem_convexHull'.2 ⟨S, ?_, ?_, (Komlos.mean_eq_sum h).symm⟩
  · intro x _
    exact hS.nonneg x
  · rw [← Komlos.mass_eq_sum h, hS.mass_eq]

private noncomputable def Komlos.tr {E : Type*} [AddCommGroup E] (u : E) (P : E →₀ ℝ) : E →₀ ℝ :=
  Finsupp.equivMapDomain (Equiv.addRight u) P

private lemma Komlos.tr_apply {E : Type*} [AddCommGroup E] (u : E) (P : E →₀ ℝ) (x : E) : Komlos.tr u P x = P (x - u) := by
  simp [Komlos.tr, Equiv.addRight, sub_eq_add_neg]

private lemma Komlos.sum_tr {E : Type*} [AddCommGroup E] (u : E) (P : E →₀ ℝ) {N : Type*} [AddCommMonoid N] (g : E → ℝ → N) :
    (Komlos.tr u P).sum g = P.sum fun x r ↦ g (x + u) r :=
  Finsupp.sum_equivMapDomain _ _ _

private lemma Komlos.tr_tr {E : Type*} [AddCommGroup E] (a b : E) (P : E →₀ ℝ) : Komlos.tr a (Komlos.tr b P) = Komlos.tr (a + b) P := by
  ext x
  simp [Komlos.tr_apply, sub_sub]

private lemma Komlos.tr_zero {E : Type*} [AddCommGroup E] (P : E →₀ ℝ) : Komlos.tr 0 P = P := by
  ext x
  simp [Komlos.tr_apply]

private lemma Komlos.tr_inf {E : Type*} [AddCommGroup E] (u : E) (P Q : E →₀ ℝ) : Komlos.tr u P ⊓ Komlos.tr u Q = Komlos.tr u (P ⊓ Q) := by
  ext x
  simp [Komlos.tr_apply, Komlos.tr_zero, Finsupp.inf_apply]

private lemma Komlos.mass_tr {E : Type*} [AddCommGroup E] (u : E) (P : E →₀ ℝ) : Komlos.mass (Komlos.tr u P) = Komlos.mass P := by
  rw [Komlos.mass, Komlos.sum_tr, Komlos.mass]

private lemma Komlos.IsDist.tr {E : Type*} [AddCommGroup E] {P : E →₀ ℝ} (hP : Komlos.IsDist P) (u : E) : Komlos.IsDist (Komlos.tr u P) where
  left x := by rw [Komlos.tr_apply]; exact hP.nonneg _
  right := by rw [Komlos.mass_tr, hP.mass_eq]

private lemma Komlos.mean_tr {E : Type*} [AddCommGroup E] [Module ℝ E] (u : E) (P : E →₀ ℝ) :
    Komlos.mean (Komlos.tr u P) = Komlos.mean P + Komlos.mass P • u := by
  rw [Komlos.mean, Komlos.sum_tr, Komlos.mean, Komlos.mass]
  simp only [smul_add, Finsupp.sum, Finset.sum_smul, Finset.sum_add_distrib]

private noncomputable def Komlos.tvDist {E : Type*} (P Q : E →₀ ℝ) : ℝ := 2⁻¹ * (P - Q).sum fun _ r ↦ |r|

private noncomputable def Komlos.overlap {E : Type*} (P Q : E →₀ ℝ) : ℝ := Komlos.mass (P ⊓ Q)

private noncomputable def Komlos.shiftDist {E : Type*} [AddCommGroup E] (P : E →₀ ℝ) (u : E) : ℝ := Komlos.tvDist P (Komlos.tr u P)

private lemma Komlos.tvDist_nonneg {E : Type*} (P Q : E →₀ ℝ) : 0 ≤ Komlos.tvDist P Q := by
  rw [Komlos.tvDist]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg ?_)
  intros
  exact abs_nonneg _

private lemma Komlos.tvDist_eq_sum {E : Type*} {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s) (hQ : Q.support ⊆ s) :
    Komlos.tvDist P Q = 2⁻¹ * ∑ x ∈ s, |P x - Q x| := by
  classical
  rw [Komlos.tvDist, Finsupp.sum_of_support_subset _ (Finsupp.support_sub.trans (Finset.union_subset hP hQ)) _
    (by simp [Komlos.tr_apply, Komlos.tr_zero])]
  congr

private lemma Komlos.overlap_eq_sum {E : Type*} {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s) (hQ : Q.support ⊆ s) :
    Komlos.overlap P Q = ∑ x ∈ s, min (P x) (Q x) := by
  rw [Komlos.overlap, Komlos.mass_eq_sum (Komlos.support_inf_subset hP hQ)]
  congr

private lemma Komlos.overlap_tr {E : Type*} [AddCommGroup E] (u : E) (P Q : E →₀ ℝ) :
    Komlos.overlap (Komlos.tr u P) (Komlos.tr u Q) = Komlos.overlap P Q := by
  rw [Komlos.overlap, Komlos.tr_inf, Komlos.mass_tr, Komlos.overlap]

private lemma Komlos.mass_le_overlap {E : Type*} {P Q R : E →₀ ℝ} (hP : R ≤ P) (hQ : R ≤ Q) : Komlos.mass R ≤ Komlos.overlap P Q :=
  Komlos.mass_mono (le_inf hP hQ)

private lemma Komlos.overlap_eq_one_sub_tvDist {E : Type*} {P Q : E →₀ ℝ} (hP : Komlos.IsDist P) (hQ : Komlos.IsDist Q) :
    Komlos.overlap P Q = 1 - Komlos.tvDist P Q := by
  classical
  have hmin (x) : min (P x) (Q x) = 2⁻¹ * (P x + Q x - |P x - Q x|) := by
    grind
  rw [Komlos.overlap_eq_sum Finset.subset_union_left Finset.subset_union_right,
    Komlos.tvDist_eq_sum Finset.subset_union_left Finset.subset_union_right, Finset.sum_congr rfl (by intro x _; exact hmin x),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Komlos.mass_eq_sum Finset.subset_union_left,
    ← Komlos.mass_eq_sum Finset.subset_union_right, hP.mass_eq, hQ.mass_eq]
  ring

private lemma Komlos.shiftDist_eq_one_sub_overlap {E : Type*} [AddCommGroup E] {P : E →₀ ℝ} (hP : Komlos.IsDist P) (u : E) :
    Komlos.shiftDist P u = 1 - Komlos.overlap P (Komlos.tr u P) := by
  rw [Komlos.overlap_eq_one_sub_tvDist hP (hP.tr u), Komlos.shiftDist]
  ring

private def Komlos.incl {E : Type*} (b : ℝ) : E ↪ E × ℝ := ⟨fun x ↦ (x, b), Prod.mk_left_injective b⟩

private lemma Komlos.incl_apply {E : Type*} (b : ℝ) (x : E) : Komlos.incl b x = (x, b) := rfl

private lemma Komlos.embDomain_incl_self {E : Type*} (b : ℝ) (A : E →₀ ℝ) (x : E) : Finsupp.embDomain (Komlos.incl b) A (x, b) = A x :=
  Finsupp.embDomain_apply_self _ _ _

private lemma Komlos.embDomain_incl_of_ne {E : Type*} {b c : ℝ} (hbc : b ≠ c) (A : E →₀ ℝ) (x : E) :
    Finsupp.embDomain (Komlos.incl c) A (x, b) = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨a, ha⟩
  exact hbc (congrArg Prod.snd ha).symm

private lemma Komlos.sum_smul_mk {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E →₀ ℝ) (c : ℝ) :
    (A.sum fun x r ↦ r • ((x, c) : E × ℝ)) = (Komlos.mean A, Komlos.mass A * c) := by
  rw [Komlos.mean, Komlos.mass, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_mul, Prod.ext_iff,
    Prod.fst_sum, Prod.snd_sum]
  refine ⟨?_, ?_⟩ <;> congr

private lemma Komlos.sum_smul_inl {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (v : ι → E) : ∑ i ∈ s, ε i • ((v i, 0) : E × ℝ) = (∑ i ∈ s, ε i • v i, 0) := by
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  refine ⟨?_, ?_⟩ <;> simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply]

private noncomputable def Komlos.split {E : Type*} [AddCommGroup E] (v : E) (P : E →₀ ℝ) : (E × ℝ) →₀ ℝ :=
  Finsupp.embDomain (Komlos.incl 0) ((2⁻¹ : ℝ) • (Komlos.tr (-v) P ⊔ Komlos.tr v P)) +
    Finsupp.embDomain (Komlos.incl 1) ((2⁻¹ : ℝ) • (Komlos.tr (-v) P ⊓ Komlos.tr v P))

private lemma Komlos.split_apply_zero {E : Type*} [AddCommGroup E] (v : E) (P : E →₀ ℝ) (x : E) :
    Komlos.split v P (x, 0) = 2⁻¹ * max (P (x + v)) (P (x - v)) := by
  rw [Komlos.split, Finsupp.add_apply, Komlos.embDomain_incl_self,
    Komlos.embDomain_incl_of_ne (b := 0) (c := 1) (by norm_num)]
  simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Finsupp.sup_apply, sub_neg_eq_add]

private lemma Komlos.split_apply_one {E : Type*} [AddCommGroup E] (v : E) (P : E →₀ ℝ) (x : E) :
    Komlos.split v P (x, 1) = 2⁻¹ * min (P (x + v)) (P (x - v)) := by
  rw [Komlos.split, Finsupp.add_apply, Komlos.embDomain_incl_of_ne (b := 1) (c := 0) (by norm_num),
    Komlos.embDomain_incl_self]
  simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Finsupp.inf_apply, sub_neg_eq_add]

private lemma Komlos.split_apply_of_ne {E : Type*} [AddCommGroup E] (v : E) (P : E →₀ ℝ) {b : ℝ} (h0 : b ≠ 0) (h1 : b ≠ 1) (x : E) :
    Komlos.split v P (x, b) = 0 := by
  rw [Komlos.split, Finsupp.add_apply, Komlos.embDomain_incl_of_ne h0, Komlos.embDomain_incl_of_ne h1, add_zero]

private lemma Komlos.snd_eq_zero_or_one_of_mem_support_split {E : Type*} [AddCommGroup E] {v : E} {P : E →₀ ℝ} {y : E × ℝ}
    (hy : y ∈ (Komlos.split v P).support) : y.2 = 0 ∨ y.2 = 1 := by
  obtain ⟨x, b⟩ := y
  by_contra! h
  exact Finsupp.mem_support_iff.1 hy (Komlos.split_apply_of_ne v P h.1 h.2 x)

private lemma Komlos.mk_zero_mem_support_split {E : Type*} [AddCommGroup E] {P : E →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (v x : E) :
    (x, 0) ∈ (Komlos.split v P).support ↔ x + v ∈ P.support ∨ x - v ∈ P.support := by
  simp only [Finsupp.mem_support_iff, Komlos.split_apply_zero]
  grind [hP (x + v), hP (x - v)]

private lemma Komlos.mk_one_mem_support_split {E : Type*} [AddCommGroup E] {P : E →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (v x : E) :
    (x, 1) ∈ (Komlos.split v P).support ↔ x + v ∈ P.support ∧ x - v ∈ P.support := by
  simp only [Finsupp.mem_support_iff, Komlos.split_apply_one]
  grind [hP (x + v), hP (x - v)]

private lemma Komlos.split_nonneg {E : Type*} [AddCommGroup E] {P : E →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (v : E) (y : E × ℝ) : 0 ≤ Komlos.split v P y := by
  obtain ⟨x, b⟩ := y
  rcases eq_or_ne b 0 with rfl | h0
  · rw [Komlos.split_apply_zero]
    exact mul_nonneg (by norm_num) ((hP _).trans (le_max_left _ _))
  rcases eq_or_ne b 1 with rfl | h1
  · rw [Komlos.split_apply_one]
    exact mul_nonneg (by norm_num) (le_min (hP _) (hP _))
  · rw [Komlos.split_apply_of_ne _ _ h0 h1]

private lemma Komlos.sum_split {E : Type*} [AddCommGroup E] {N : Type*} [AddCommMonoid N] (v : E) (P : E →₀ ℝ) (g : E × ℝ → ℝ → N)
    (h0 : ∀ y, g y 0 = 0) (hadd : ∀ y r s, g y (r + s) = g y r + g y s) :
    (Komlos.split v P).sum g
      = (((2 : ℝ)⁻¹ • (Komlos.tr (-v) P ⊔ Komlos.tr v P)).sum fun x r ↦ g (x, 0) r)
        + ((2 : ℝ)⁻¹ • (Komlos.tr (-v) P ⊓ Komlos.tr v P)).sum fun x r ↦ g (x, 1) r := by
  rw [Komlos.split, Finsupp.sum_add_index' h0 hadd, Finsupp.sum_embDomain,
    Finsupp.sum_embDomain]
  simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one]

private lemma Komlos.mass_split {E : Type*} [AddCommGroup E] (v : E) (P : E →₀ ℝ) : Komlos.mass (Komlos.split v P) = Komlos.mass P := by
  rw [Komlos.mass, Komlos.sum_split v P (fun _ r ↦ r) (by grind) (by grind), ← Komlos.mass, ← Komlos.mass,
    Komlos.mass_smul, Komlos.mass_smul, ← mul_add, Komlos.mass_sup_add_mass_inf, Komlos.mass_tr, Komlos.mass_tr]
  ring

private lemma Komlos.IsDist.split {E : Type*} [AddCommGroup E] {P : E →₀ ℝ} (hP : Komlos.IsDist P) (v : E) : Komlos.IsDist (Komlos.split v P) where
  left := Komlos.split_nonneg hP.nonneg v
  right := by rw [Komlos.mass_split, hP.mass_eq]

private noncomputable def Komlos.splitBit {E : Type*} [AddCommGroup E] (v : E) (P : E →₀ ℝ) : ℝ := 2⁻¹ * Komlos.overlap (Komlos.tr (-v) P) (Komlos.tr v P)

private lemma Komlos.splitBit_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {P : E →₀ ℝ} (hP : Komlos.IsDist P) (v : E) :
    Komlos.splitBit v P = 2⁻¹ * (1 - Komlos.shiftDist P ((2 : ℝ) • v)) := by
  rw [Komlos.splitBit, ← Komlos.overlap_tr v, Komlos.tr_tr, Komlos.tr_tr, add_neg_cancel, Komlos.tr_zero,
    Komlos.shiftDist_eq_one_sub_overlap hP, two_smul]
  ring

private lemma Komlos.mean_split {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) (P : E →₀ ℝ) : Komlos.mean (Komlos.split v P) = (Komlos.mean P, Komlos.splitBit v P) := by
  rw [Komlos.mean, Komlos.sum_split v P (fun y r ↦ r • y) (zero_smul ℝ)
    (by intro y r s; exact add_smul r s y), Komlos.sum_smul_mk, Komlos.sum_smul_mk, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [Komlos.mean_smul, Komlos.mean_smul, ← smul_add, Komlos.mean_sup_add_mean_inf, Komlos.mean_tr, Komlos.mean_tr]
    match_scalars <;> ring1
  · rw [Komlos.mass_smul, Komlos.mass_smul, Komlos.splitBit, Komlos.overlap]
    ring

private lemma Komlos.split_mono {E : Type*} [AddCommGroup E] (v : E) {P Q : E →₀ ℝ} (h : P ≤ Q) : Komlos.split v P ≤ Komlos.split v Q := by
  rw [Finsupp.le_def]
  rintro ⟨x, b⟩
  rcases eq_or_ne b 0 with rfl | h0
  · rw [Komlos.split_apply_zero, Komlos.split_apply_zero]
    gcongr <;> exact Finsupp.le_def.1 h _
  rcases eq_or_ne b 1 with rfl | h1
  · rw [Komlos.split_apply_one, Komlos.split_apply_one]
    gcongr <;> exact Finsupp.le_def.1 h _
  · rw [Komlos.split_apply_of_ne _ _ h0 h1, Komlos.split_apply_of_ne _ _ h0 h1]

private lemma Komlos.split_tr {E : Type*} [AddCommGroup E] (v u : E) (P : E →₀ ℝ) : Komlos.split v (Komlos.tr u P) = Komlos.tr ((u, 0) : E × ℝ) (Komlos.split v P) := by
  ext ⟨x, b⟩
  rw [Komlos.tr_apply, Prod.mk_sub_mk, sub_zero]
  rcases eq_or_ne b 0 with rfl | h0
  · rw [Komlos.split_apply_zero, Komlos.split_apply_zero, Komlos.tr_apply, Komlos.tr_apply, sub_add_eq_add_sub x u v,
      sub_right_comm x u v]
  rcases eq_or_ne b 1 with rfl | h1
  · rw [Komlos.split_apply_one, Komlos.split_apply_one, Komlos.tr_apply, Komlos.tr_apply, sub_add_eq_add_sub x u v,
      sub_right_comm x u v]
  · rw [Komlos.split_apply_of_ne _ _ h0 h1, Komlos.split_apply_of_ne _ _ h0 h1]

private lemma Komlos.shiftDist_split_le {E : Type*} [AddCommGroup E] {P : E →₀ ℝ} (hP : Komlos.IsDist P) (u v : E) :
    Komlos.shiftDist (Komlos.split v P) ((u, 0) : E × ℝ) ≤ Komlos.shiftDist P u := by
  rw [Komlos.shiftDist_eq_one_sub_overlap (hP.split v), Komlos.shiftDist_eq_one_sub_overlap hP, ← Komlos.split_tr,
    sub_le_sub_iff_left, Komlos.overlap, ← Komlos.mass_split v (P ⊓ Komlos.tr u P)]
  exact Komlos.mass_le_overlap (Komlos.split_mono v inf_le_left) (Komlos.split_mono v inf_le_right)

private lemma Komlos.exists_sign_mul_add_eq {β a : ℝ} (hβ : 3⁻¹ ≤ β) (ha : |a| ≤ 1 - β) :
    ∃ e c : ℝ, (e = 1 ∨ e = -1) ∧ |c| ≤ 1 ∧ c * β + a = e / 3 := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
  rcases le_total 0 a with h | h
  · refine ⟨1, (3⁻¹ - a) / β, by norm_num, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hβ0, div_le_one hβ0, abs_le]
    constructor <;> linarith
  · refine ⟨-1, (-3⁻¹ - a) / β, by norm_num, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hβ0, div_le_one hβ0, abs_le]
    constructor <;> linarith

private lemma Komlos.add_smul_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {x v : E} (h₁ : x - v ∈ s) (h₂ : x + v ∈ s) {c : ℝ}
    (hc : |c| ≤ 1) : x + c • v ∈ convexHull ℝ s := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  convert (convex_convexHull ℝ s).add_smul_sub_mem (subset_convexHull ℝ s h₁)
    (subset_convexHull ℝ s h₂) (t := (1 + c) / 2) ⟨by linarith, by linarith⟩ using 1
  match_scalars <;> ring1

private lemma Komlos.pullback {E : Type*} [AddCommGroup E] [Module ℝ E] {P : E →₀ ℝ} (hP : Komlos.IsDist P) (w : E) {β : ℝ} (hβ : 3⁻¹ ≤ β) {z : E}
    (hmem : ((z, β) : E × ℝ) ∈ convexHull ℝ ((Komlos.split ((3 : ℝ) • w) P).support : Set (E × ℝ))) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ z + e • w ∈ convexHull ℝ (P.support : Set E) := by
  classical
  set v : E := (3 : ℝ) • w
  set Q := Komlos.split v P
  obtain ⟨R, hR0, hR1, hRc⟩ := Finset.mem_convexHull'.1 hmem
  have hz : ∑ y ∈ Q.support, R y • y.1 = z := by simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Prod.fst_sum] using congrArg Prod.fst hRc
  have hb : ∑ y ∈ Q.support, R y * y.2 = β := by simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Prod.snd_sum] using congrArg Prod.snd hRc
  set σ : E × ℝ → ℝ := fun y ↦ if y.1 + v ∈ P.support then 1 else -1
  have ha : |∑ y ∈ Q.support, R y * ((1 - y.2) * σ y)| ≤ 1 - β := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun y ↦ R y * (1 - y.2)) ?_).trans_eq ?_
    · intro y hy
      rcases Komlos.snd_eq_zero_or_one_of_mem_support_split hy with h | h <;> simp only [h, σ] <;>
        split_ifs <;> simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, abs_of_nonneg (hR0 y hy)]
    · simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, mul_sub, Finset.sum_sub_distrib, hR1, hb]
  obtain ⟨e, c, he, hc, hce⟩ := Komlos.exists_sign_mul_add_eq hβ ha
  refine ⟨e, he, ?_⟩
  have hsum : ∑ y ∈ Q.support, R y * (y.2 * c + (1 - y.2) * σ y) = e / 3 := by
    rw [← hce, ← hb, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr with y
    ring
  have hzw : z + e • w = ∑ y ∈ Q.support, R y • (y.1 + (y.2 * c + (1 - y.2) * σ y) • v) := by
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, ← mul_assoc, hz, v]
    rw [← Finset.sum_mul, hsum]
    match_scalars <;> ring1
  rw [hzw]
  refine (convex_convexHull ℝ _).sum_mem hR0 hR1 ?_
  rintro ⟨x, b⟩ hy
  rcases Komlos.snd_eq_zero_or_one_of_mem_support_split hy with rfl | rfl
  · rw [Komlos.mk_zero_mem_support_split hP.nonneg] at hy
    simp only [σ]
    split_ifs with h
    · simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one] using subset_convexHull ℝ _ h
    · simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, ← sub_eq_add_neg] using subset_convexHull ℝ _ (hy.resolve_left h)
  · rw [Komlos.mk_one_mem_support_split hP.nonneg] at hy
    simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one] using Komlos.add_smul_mem_convexHull hy.2 hy.1 hc

private theorem Komlos.exists_isColouring_mean_add_sum_mem_convexHull (n : ℕ) :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P : E →₀ ℝ),
    Komlos.IsDist P → ∀ v : Fin n → E, (∀ i, Komlos.shiftDist P ((6 : ℝ) • v i) ≤ 3⁻¹) →
    ∃ ε : Fin n → ℝ, Komlos.IsColouring ε ∧
      Komlos.mean P + ∑ i, ε i • v i ∈ convexHull ℝ (P.support : Set E) := by
  induction n with
  | zero =>
    intro E _ _ P hP v _
    refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · intro i
      exact i.elim0
    · simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one] using Komlos.mean_mem_convexHull hP le_rfl
  | succ n ih =>
    intro E _ _ P hP v hv
    have hsh : ∀ i : Fin n,
        Komlos.shiftDist (Komlos.split ((3 : ℝ) • v (Fin.last n)) P) ((6 : ℝ) • ((v i.castSucc, 0) : E × ℝ))
          ≤ 3⁻¹ := by
      intro i
      rw [Prod.smul_mk, smul_zero]
      exact (Komlos.shiftDist_split_le hP _ _).trans (hv i.castSucc)
    obtain ⟨ε', hε', hmem⟩ := ih (Komlos.split ((3 : ℝ) • v (Fin.last n)) P) (hP.split _)
      (fun i ↦ ((v i.castSucc, 0) : E × ℝ)) hsh
    rw [Komlos.mean_split, Komlos.sum_smul_inl, Prod.mk_add_mk, add_zero] at hmem
    have hβ : 3⁻¹ ≤ Komlos.splitBit ((3 : ℝ) • v (Fin.last n)) P := by
      rw [Komlos.splitBit_eq hP, smul_smul, (by norm_num : (2 : ℝ) * 3 = 6)]
      linarith [hv (Fin.last n)]
    obtain ⟨e, he, hfinal⟩ := Komlos.pullback hP (v (Fin.last n)) hβ hmem
    refine ⟨Fin.snoc ε' e, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one] using he
      | cast j => simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one] using hε' j
    · simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Fin.sum_univ_castSucc, add_assoc] using hfinal

private noncomputable def Komlos.tent (M : ℕ) (j : ℤ) : ℝ := max ((M : ℝ) - |(j : ℝ)|) 0

private lemma Komlos.tent_nonneg (M : ℕ) (j : ℤ) : 0 ≤ Komlos.tent M j := le_max_right _ _

private lemma Komlos.tent_neg (M : ℕ) (j : ℤ) : Komlos.tent M (-j) = Komlos.tent M j := by simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent]

private lemma Komlos.tent_zero (M : ℕ) : Komlos.tent M 0 = M := by simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent]

private lemma Komlos.tent_eq_zero {M : ℕ} {j : ℤ} (h : (M : ℤ) ≤ |j|) : Komlos.tent M j = 0 := by
  rw [Komlos.tent, max_eq_right_iff, sub_nonpos, ← Int.cast_abs]
  exact_mod_cast h

private lemma Komlos.tent_of_abs_le {M : ℕ} {j : ℤ} (h : |j| ≤ (M : ℤ)) : Komlos.tent M j = (M : ℝ) - |(j : ℝ)| := by
  rw [Komlos.tent, max_eq_left_iff, sub_nonneg, ← Int.cast_abs]
  exact_mod_cast h

private lemma Komlos.support_tent_subset (M : ℕ) : Function.support (Komlos.tent M) ⊆ Finset.Icc (-(M : ℤ)) M := by
  intro j hj
  by_contra h
  exact hj (Komlos.tent_eq_zero (by grind))

private lemma Komlos.abs_tent_sub_le (M : ℕ) (j k : ℤ) : |Komlos.tent M j - Komlos.tent M k| ≤ |(j : ℝ) - (k : ℝ)| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  grind

private lemma Komlos.tent_add_one {M : ℕ} {j : ℤ} (h : |j| ≤ (M : ℤ)) : Komlos.tent (M + 1) j = Komlos.tent M j + 1 := by
  rw [Komlos.tent_of_abs_le h, Komlos.tent_of_abs_le (by omega)]
  grind

private lemma Komlos.card_Icc_neg (M : ℕ) : Finset.card (Finset.Icc (-(M : ℤ)) M) = 2 * M + 1 := by
  simp only [Int.card_Icc]
  omega

private lemma Komlos.Icc_neg_add_one (M : ℕ) :
    Finset.Icc (-(M + 1 : ℤ)) (M + 1) = insert (-(M + 1 : ℤ)) (insert (M + 1 : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
  grind

private lemma Komlos.sum_Icc_comp_tent_add_one (M : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ j ∈ Finset.Icc (-(M + 1 : ℤ)) (M + 1), f (Komlos.tent (M + 1) j)
      = ∑ j ∈ Finset.Icc (-(M : ℤ)) M, f (Komlos.tent M j + 1) := by
  rw [Komlos.Icc_neg_add_one, Finset.sum_insert (by grind),
    Finset.sum_insert (by grind), Komlos.tent_eq_zero (le_abs'.2 (by grind)),
    Komlos.tent_eq_zero (le_abs'.2 (by grind)), hf, zero_add, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Komlos.tent_add_one (abs_le.2 (Finset.mem_Icc.1 hj))]

private lemma Komlos.sum_tent (M : ℕ) : ∑ j ∈ Finset.Icc (-(M : ℤ)) M, Komlos.tent M j = (M : ℝ) ^ 2 := by
  induction M with
  | zero => simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero]
  | succ M ih =>
    push_cast
    apply (Komlos.sum_Icc_comp_tent_add_one M id rfl).trans
    simp only [id, Finset.sum_add_distrib, ih, Finset.sum_const, Komlos.card_Icc_neg, nsmul_eq_mul]
    grind

private lemma Komlos.sum_tent_sq (M : ℕ) :
    (∑ j ∈ Finset.Icc (-(M : ℤ)) M, Komlos.tent M j ^ 2) * 3 = (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) := by
  induction M with
  | zero => simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero]
  | succ M ih =>
    push_cast
    apply ((congrArg (· * 3) (Komlos.sum_Icc_comp_tent_add_one M (· ^ 2) (by simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero])))).trans
    simp only [add_sq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Komlos.sum_tent, Finset.sum_const, Komlos.card_Icc_neg,
      nsmul_eq_mul]
    grind

private noncomputable def Komlos.step (M : ℕ) (j : ℤ) : ℝ := Komlos.tent M j - Komlos.tent M (j - 1)

private lemma Komlos.abs_step_le_one (M : ℕ) (j : ℤ) : |Komlos.step M j| ≤ 1 := by
  simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.step] using Komlos.abs_tent_sub_le M j (j - 1)

private lemma Komlos.step_eq_zero {M : ℕ} {j : ℤ} (h : j ∉ Finset.Icc (1 - (M : ℤ)) M) : Komlos.step M j = 0 := by
  rw [Finset.mem_Icc] at h
  rw [Komlos.step, Komlos.tent_eq_zero (by grind), Komlos.tent_eq_zero (by grind), sub_zero]

private lemma Komlos.sum_step_sq_le (M : ℕ) (s : Finset ℤ) : ∑ j ∈ s, Komlos.step M j ^ 2 ≤ 2 * M := by
  rw [← Finset.sum_subset (s₁ := s ∩ Finset.Icc (1 - (M : ℤ)) M) Finset.inter_subset_left ?_]
  · refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · intro j _
      exact (sq_le_one_iff_abs_le_one _).2 (Komlos.abs_step_le_one M j)
    · rw [nsmul_eq_mul, mul_one, ← Nat.cast_two, ← Nat.cast_mul, Nat.cast_le]
      apply (Finset.card_le_card Finset.inter_subset_right).trans_eq
      rw [Int.card_Icc]
      omega
  · intro j hj hj'
    rw [Finset.mem_inter, and_iff_right hj] at hj'
    rw [Komlos.step_eq_zero hj', zero_pow two_ne_zero]

private lemma Komlos.tent_sub_tent_eq_sum_step (M k : ℕ) (j : ℤ) :
    Komlos.tent M j - Komlos.tent M (j - k) = ∑ i ∈ Finset.range k, Komlos.step M (j - i) := by
  simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.step, sub_sub] using (Finset.sum_range_sub' (fun i : ℕ ↦ Komlos.tent M (j - i)) k).symm

private lemma Komlos.sum_tent_sub_sq_le_nat (M k : ℕ) (s : Finset ℤ) :
    ∑ j ∈ s, (Komlos.tent M j - Komlos.tent M (j - k)) ^ 2 ≤ 2 * M * (k : ℝ) ^ 2 := by
  simp_rw [Komlos.tent_sub_tent_eq_sum_step]
  calc ∑ j ∈ s, (∑ i ∈ Finset.range k, Komlos.step M (j - i)) ^ 2
      ≤ ∑ j ∈ s, k * ∑ i ∈ Finset.range k, Komlos.step M (j - i) ^ 2 := by
        gcongr with j
        simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero] using sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun i ↦ Komlos.step M (j - i))
    _ = k * ∑ i ∈ Finset.range k, ∑ j ∈ s, Komlos.step M (j - i) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ k * ∑ i ∈ Finset.range k, (2 * M : ℝ) := by
        gcongr with i
        simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero] using Komlos.sum_step_sq_le M (s.map (Equiv.subRight (i : ℤ)).toEmbedding)
    _ = 2 * M * (k : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma Komlos.sum_tent_sub_sq_le (M : ℕ) (m : ℤ) (s : Finset ℤ) :
    ∑ j ∈ s, (Komlos.tent M j - Komlos.tent M (j - m)) ^ 2 ≤ 2 * M * (m : ℝ) ^ 2 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero] using Komlos.sum_tent_sub_sq_le_nat M k s
  · convert Komlos.sum_tent_sub_sq_le_nat M k (s.map (Equiv.addRight (k : ℤ)).toEmbedding) using 1
    · rw [Finset.sum_map]
      congr with j
      simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, sub_sq_comm (Komlos.tent M j)]
    · simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero]

private def Komlos.gridM (N : ℕ) : ℕ := 6 * N

private noncomputable def Komlos.gridZ (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(Komlos.gridM N : ℤ)) (Komlos.gridM N), Komlos.tent (Komlos.gridM N) j ^ 2

private noncomputable def Komlos.gridF (N : ℕ) (j : ℤ) : ℝ := Komlos.tent (Komlos.gridM N) j / Real.sqrt (Komlos.gridZ N)

private lemma Komlos.cast_gridM (N : ℕ) : (Komlos.gridM N : ℝ) = 6 * N := by
  rw [Komlos.gridM, Nat.cast_mul, Nat.cast_ofNat]

private lemma Komlos.gridZ_eq (N : ℕ) : Komlos.gridZ N = 144 * (N : ℝ) ^ 3 + 2 * N := by
  have := Komlos.sum_tent_sq (Komlos.gridM N)
  rw [← Komlos.gridZ, Komlos.cast_gridM] at this
  linarith

private lemma Komlos.gridZ_pos {N : ℕ} (hN : 0 < N) : 0 < Komlos.gridZ N := by
  rw [Komlos.gridZ_eq]
  positivity

private lemma Komlos.gridF_nonneg (N : ℕ) (j : ℤ) : 0 ≤ Komlos.gridF N j :=
  div_nonneg (Komlos.tent_nonneg _ _) (Real.sqrt_nonneg _)

private lemma Komlos.support_gridF_subset (N : ℕ) :
    Function.support (Komlos.gridF N) ⊆ Finset.Icc (-(Komlos.gridM N : ℤ)) (Komlos.gridM N) := by
  intro j hj
  apply Komlos.support_tent_subset
  intro h
  exact hj (by rw [Komlos.gridF, h, zero_div])

private lemma Komlos.finsum_gridF_sq {N : ℕ} (hN : 0 < N) : ∑ᶠ j, Komlos.gridF N j ^ 2 = 1 := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (-(Komlos.gridM N : ℤ)) (Komlos.gridM N)) _ ?_]
  · simp_rw [Komlos.gridF, div_pow, Real.sq_sqrt (Komlos.gridZ_pos hN).le]
    rw [← Finset.sum_div, ← Komlos.gridZ, div_self (Komlos.gridZ_pos hN).ne']
  · rw [Function.support_pow _ two_ne_zero]
    exact Komlos.support_gridF_subset N

private lemma Komlos.sum_gridF_sub_sq {N : ℕ} (hN : 0 < N) (m : ℤ) {K : Finset ℤ}
    (hK : Function.support (fun j ↦ Komlos.gridF N (j - m)) ⊆ K) : ∑ j ∈ K, Komlos.gridF N (j - m) ^ 2 = 1 := by
  rw [← finsum_eq_sum_of_support_subset _ ?_]
  · exact (finsum_comp_equiv (Equiv.subRight m) (f := fun j ↦ Komlos.gridF N j ^ 2)).trans
      (Komlos.finsum_gridF_sq hN)
  · rwa [Function.support_pow _ two_ne_zero]

private lemma Komlos.sum_gridF_sq {N : ℕ} (hN : 0 < N) {K : Finset ℤ} (hK : Function.support (Komlos.gridF N) ⊆ K) :
    ∑ j ∈ K, Komlos.gridF N j ^ 2 = 1 := by
  rw [← finsum_eq_sum_of_support_subset _ ?_]
  · exact Komlos.finsum_gridF_sq hN
  · rwa [Function.support_pow _ two_ne_zero]

private lemma Komlos.sum_gridF_sub_sq_le {N : ℕ} (hN : 0 < N) (m : ℤ) (K : Finset ℤ) :
    ∑ j ∈ K, (Komlos.gridF N j - Komlos.gridF N (j - m)) ^ 2 ≤ (m : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) := by
  have htent := Komlos.sum_tent_sub_sq_le (Komlos.gridM N) m K
  rw [Komlos.cast_gridM] at htent
  simp_rw [Komlos.gridF, div_sub_div_same, div_pow, Real.sq_sqrt (Komlos.gridZ_pos hN).le]
  rw [← Finset.sum_div, div_le_div_iff₀ (Komlos.gridZ_pos hN) (by positivity), Komlos.gridZ_eq]
  nlinarith [mul_le_mul_of_nonneg_right htent (by positivity : (0 : ℝ) ≤ 12 * (N : ℝ) ^ 2),
    sq_nonneg (m : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private lemma Komlos.sum_sub_sq_eq {ι : Type*} {s : Finset ι} {p q : ι → ℝ} (hp : ∑ i ∈ s, p i ^ 2 = 1)
    (hq : ∑ i ∈ s, q i ^ 2 = 1) : ∑ i ∈ s, (p i - q i) ^ 2 = 2 - 2 * ∑ i ∈ s, p i * q i := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp, hq, mul_assoc, ← Finset.mul_sum]
  ring

private lemma Komlos.tvDist_sq_le {E : Type*} {P Q : E →₀ ℝ} {s : Finset E} (hPs : P.support ⊆ s) (hQs : Q.support ⊆ s)
    {p q : E → ℝ} (hP : ∀ x ∈ s, P x = p x ^ 2) (hQ : ∀ x ∈ s, Q x = q x ^ 2)
    (hp : ∑ x ∈ s, p x ^ 2 = 1) (hq : ∑ x ∈ s, q x ^ 2 = 1) :
    Komlos.tvDist P Q ^ 2 ≤ ∑ x ∈ s, (p x - q x) ^ 2 := by
  rw [Komlos.tvDist_eq_sum hPs hQs, Finset.sum_congr rfl (by
    intro x hx
    rw [hP x hx, hQ x hx, sq_sub_sq, abs_mul])]
  rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 2)]
  refine (Finset.sum_mul_sq_le_sq_mul_sq s (fun x ↦ |p x + q x|)
    (fun x ↦ |p x - q x|)).trans ?_
  simp only [sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · refine (Finset.sum_le_sum (g := fun x ↦ 2 * (p x ^ 2 + q x ^ 2)) ?_).trans_eq ?_
    · intro x _
      exact add_sq_le
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, hp, hq]
      norm_num
  · refine Finset.sum_nonneg ?_
    intro x _
    exact sq_nonneg _

private lemma Komlos.one_sub_sum_le_prod {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  rw [Finset.prod_one_sub_ordered]
  gcongr with i hi
  refine mul_le_of_le_one_right (h0 i hi) (Finset.prod_le_one ?_ ?_)
  · intro j hj
    exact sub_nonneg.mpr (h1 j (Finset.mem_filter.1 hj).1)
  · intro j hj
    exact sub_le_self _ (h0 j (Finset.mem_filter.1 hj).1)

private noncomputable def Komlos.cubeF (d N : ℕ) (g : Fin d → ℤ) : ℝ := ∏ k, Komlos.gridF N (g k)

private lemma Komlos.support_cubeF_sub_subset {d N : ℕ} {a : Fin d → ℤ} {K : Finset ℤ}
    (hK : ∀ k, Function.support (fun j ↦ Komlos.gridF N (j - a k)) ⊆ K) :
    Function.support (fun g ↦ Komlos.cubeF d N (g - a)) ⊆
      (Fintype.piFinset fun _ : Fin d ↦ K : Set (Fin d → ℤ)) := by
  intro g hg
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  exact hK k (Finset.prod_ne_zero_iff.1 hg k (Finset.mem_univ k))

private lemma Komlos.support_cubeF_subset {d N : ℕ} {K : Finset ℤ} (hK : Function.support (Komlos.gridF N) ⊆ K) :
    Function.support (Komlos.cubeF d N) ⊆ (Fintype.piFinset fun _ : Fin d ↦ K : Set (Fin d → ℤ)) := by
  intro g hg
  refine Komlos.support_cubeF_sub_subset (N := N) (a := 0) ?_ ?_
  · intro k
    simpa only [Pi.zero_apply, sub_zero] using hK
  · simpa only [sub_zero] using hg

private noncomputable def Komlos.cubeP (d N : ℕ) : (Fin d → ℤ) →₀ ℝ :=
  Finsupp.onFinset (Fintype.piFinset fun _ ↦ Finset.Icc (-(Komlos.gridM N : ℤ)) (Komlos.gridM N))
    (fun g ↦ Komlos.cubeF d N g ^ 2)
    (by
      intro g hg
      exact Komlos.support_cubeF_subset (Komlos.support_gridF_subset N) (ne_zero_pow two_ne_zero hg))

private lemma Komlos.cubeP_apply (d N : ℕ) (g : Fin d → ℤ) : Komlos.cubeP d N g = Komlos.cubeF d N g ^ 2 :=
  Finsupp.onFinset_apply

private lemma Komlos.support_cubeP_subset {d N : ℕ} {K : Finset ℤ} (hK : Function.support (Komlos.gridF N) ⊆ K) :
    (Komlos.cubeP d N).support ⊆ Fintype.piFinset fun _ ↦ K := by
  intro g hg
  refine Komlos.support_cubeF_subset hK (ne_zero_pow two_ne_zero ?_)
  simpa only [Finsupp.mem_support_iff, Komlos.cubeP_apply] using hg

private lemma Komlos.sum_cubeF_sub_mul_cubeF_sub (d N : ℕ) (K : Finset ℤ) (a b : Fin d → ℤ) :
    ∑ g ∈ Fintype.piFinset (fun _ ↦ K), Komlos.cubeF d N (g - a) * Komlos.cubeF d N (g - b)
      = ∏ k, ∑ j ∈ K, Komlos.gridF N (j - a k) * Komlos.gridF N (j - b k) := by
  simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Finset.prod_univ_sum, Komlos.cubeF, Finset.prod_mul_distrib]

private lemma Komlos.sum_cubeF_sub_sq {d N : ℕ} (hN : 0 < N) (a : Fin d → ℤ) {K : Finset ℤ}
    (hK : ∀ k, Function.support (fun j ↦ Komlos.gridF N (j - a k)) ⊆ K) :
    ∑ g ∈ Fintype.piFinset (fun _ ↦ K), Komlos.cubeF d N (g - a) ^ 2 = 1 := by
  simp_rw [sq, Komlos.sum_cubeF_sub_mul_cubeF_sub, ← sq, Komlos.sum_gridF_sub_sq hN _ (hK _), Finset.prod_const_one]

private lemma Komlos.cubeP_isDist {d N : ℕ} (hN : 0 < N) : Komlos.IsDist (Komlos.cubeP d N) where
  left g := by
    rw [Komlos.cubeP_apply]
    positivity
  right := by
    rw [Komlos.mass_eq_sum (Komlos.support_cubeP_subset (Komlos.support_gridF_subset N))]
    have hmass := Komlos.sum_cubeF_sub_sq hN (0 : Fin d → ℤ)
      (K := Finset.Icc (-(Komlos.gridM N : ℤ)) (Komlos.gridM N))
    simp only [Pi.zero_apply, sub_zero] at hmass
    apply hmass
    intro k
    exact Komlos.support_gridF_subset N

private noncomputable def Komlos.shiftBox {d : ℕ} (N : ℕ) (h : Fin d → ℤ) : Finset ℤ :=
  Finset.Icc (-(Komlos.gridM N : ℤ)) (Komlos.gridM N) ∪
    Finset.univ.biUnion fun k ↦ (Finset.Icc (-(Komlos.gridM N : ℤ)) (Komlos.gridM N)).map (Equiv.addRight (h k)).toEmbedding

private lemma Komlos.support_gridF_subset_shiftBox {d : ℕ} (N : ℕ) (h : Fin d → ℤ) :
    Function.support (Komlos.gridF N) ⊆ Komlos.shiftBox N h :=
  (Komlos.support_gridF_subset N).trans (by simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.shiftBox])

private lemma Komlos.support_gridF_sub_subset_shiftBox {d : ℕ} (N : ℕ) (h : Fin d → ℤ) (k : Fin d) :
    Function.support (fun j ↦ Komlos.gridF N (j - h k)) ⊆ Komlos.shiftBox N h := by
  intro j hj
  simp only [Komlos.shiftBox, Finset.coe_union, Finset.coe_biUnion, Finset.coe_map, Set.mem_union, Set.mem_iUnion]
  right
  exact ⟨k, Finset.mem_coe.2 (Finset.mem_univ k), j - h k, Komlos.support_gridF_subset N hj, by simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply]⟩

private lemma Komlos.shiftDist_cubeP_sq_le {d N : ℕ} (hN : 0 < N) (h : Fin d → ℤ) :
    Komlos.shiftDist (Komlos.cubeP d N) h ^ 2 ≤ (∑ k, ((h k : ℝ) / N) ^ 2) / 12 := by
  set K := Komlos.shiftBox N h
  set A : Fin d → ℝ := fun k ↦ ∑ j ∈ K, Komlos.gridF N j * Komlos.gridF N (j - h k)
  have hp : ∑ g ∈ Fintype.piFinset (fun _ ↦ K), Komlos.cubeF d N (g - 0) ^ 2 = 1 := by
    refine Komlos.sum_cubeF_sub_sq hN 0 ?_
    intro k
    simpa only [Pi.zero_apply, sub_zero] using Komlos.support_gridF_subset_shiftBox N h
  have hq := Komlos.sum_cubeF_sub_sq hN h (Komlos.support_gridF_sub_subset_shiftBox N h)
  refine (Komlos.tvDist_sq_le (Komlos.support_cubeP_subset (Komlos.support_gridF_subset_shiftBox N h))
    ?_ ?_ ?_ hp hq).trans ?_
  · intro g hg
    refine Komlos.support_cubeF_sub_subset (Komlos.support_gridF_sub_subset_shiftBox N h)
      (ne_zero_pow two_ne_zero ?_)
    simpa only [Finsupp.mem_support_iff, Komlos.tr_apply, Komlos.cubeP_apply] using hg
  · intro g _
    simp only [sub_zero, Komlos.cubeP_apply]
  · intro g _
    rw [Komlos.tr_apply, Komlos.cubeP_apply]
  · rw [Komlos.sum_sub_sq_eq hp hq, Komlos.sum_cubeF_sub_mul_cubeF_sub]
    simp only [Pi.zero_apply, sub_zero]
    refine le_trans (b := ∑ k, 2 * (1 - A k)) ?_ ?_
    · suffices 1 - ∏ k, A k ≤ ∑ k, (1 - A k) by
        simpa only [Finset.mul_sum, mul_sub, mul_one] using
          mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
      rw [sub_le_comm]
      refine (Komlos.one_sub_sum_le_prod Finset.univ (fun k ↦ 1 - A k) ?_ ?_).trans_eq ?_
      · intro k _
        apply sub_nonneg.mpr
        apply (Real.sum_mul_le_sqrt_mul_sqrt K (Komlos.gridF N) (fun j ↦ Komlos.gridF N (j - h k))).trans
        rw [Komlos.sum_gridF_sq hN (Komlos.support_gridF_subset_shiftBox N h),
          Komlos.sum_gridF_sub_sq hN (h k) (Komlos.support_gridF_sub_subset_shiftBox N h k),
          Real.sqrt_one, mul_one]
      · intro k _
        refine sub_le_self _ (Finset.sum_nonneg ?_)
        intro j _
        exact mul_nonneg (Komlos.gridF_nonneg N j) (Komlos.gridF_nonneg N (j - h k))
      · simp only [sub_sub_cancel]
    · rw [Finset.sum_div]
      refine Finset.sum_le_sum ?_
      intro k _
      rw [mul_sub, mul_one, ← Komlos.sum_sub_sq_eq
        (Komlos.sum_gridF_sq hN (Komlos.support_gridF_subset_shiftBox N h))
        (Komlos.sum_gridF_sub_sq hN (h k) (Komlos.support_gridF_sub_subset_shiftBox N h k))]
      simpa only [div_pow, div_div, mul_comm (12 : ℝ)] using Komlos.sum_gridF_sub_sq_le hN (h k) K

private noncomputable def Komlos.push {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] (e : E →+ F) (he : Function.Injective e) (P : E →₀ ℝ) : F →₀ ℝ :=
  Finsupp.embDomain ⟨e, he⟩ P

private lemma Komlos.push_apply {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} (P : E →₀ ℝ) (x : E) : Komlos.push e he P (e x) = P x :=
  Finsupp.embDomain_apply_self _ _ _

private lemma Komlos.sum_push {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} {N : Type*} [AddCommMonoid N] (P : E →₀ ℝ) (g : F → ℝ → N) :
    (Komlos.push e he P).sum g = P.sum fun x r ↦ g (e x) r := Finsupp.sum_embDomain

private lemma Komlos.support_push {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} (P : E →₀ ℝ) : (Komlos.push e he P).support = P.support.map ⟨e, he⟩ :=
  Finsupp.support_embDomain _ _

private lemma Komlos.mass_push {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} (P : E →₀ ℝ) : Komlos.mass (Komlos.push e he P) = Komlos.mass P := by
  rw [Komlos.mass, Komlos.sum_push, Komlos.mass]

private lemma Komlos.IsDist.push {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} {P : E →₀ ℝ} (hP : Komlos.IsDist P) : Komlos.IsDist (Komlos.push e he P) where
  left y := by
    rw [Komlos.push, Finsupp.embDomain_apply]
    split_ifs
    exacts [hP.nonneg _, le_rfl]
  right := by rw [Komlos.mass_push, hP.mass_eq]

private lemma Komlos.push_sub {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} (P Q : E →₀ ℝ) : Komlos.push e he (P - Q) = Komlos.push e he P - Komlos.push e he Q := by
  simp only [Komlos.push, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_sub]

private lemma Komlos.tvDist_push {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} (P Q : E →₀ ℝ) : Komlos.tvDist (Komlos.push e he P) (Komlos.push e he Q) = Komlos.tvDist P Q := by
  rw [Komlos.tvDist, ← Komlos.push_sub, Komlos.sum_push, Komlos.tvDist]

private lemma Komlos.tr_push {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} (u : E) (P : E →₀ ℝ) : Komlos.tr (e u) (Komlos.push e he P) = Komlos.push e he (Komlos.tr u P) := by
  simp only [Komlos.tr, Komlos.push, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  congr 1
  ext x
  simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.push_apply]

private lemma Komlos.shiftDist_push {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} (u : E) (P : E →₀ ℝ) : Komlos.shiftDist (Komlos.push e he P) (e u) = Komlos.shiftDist P u := by
  rw [Komlos.shiftDist, Komlos.tr_push, Komlos.tvDist_push, Komlos.shiftDist]

private lemma Komlos.mean_push {E : Type*} {F : Type*} [AddCommGroup E] [AddCommGroup F] {e : E →+ F} {he : Function.Injective e} [Module ℝ F] (P : E →₀ ℝ) : Komlos.mean (Komlos.push e he P) = P.sum fun x r ↦ r • e x := by
  rw [Komlos.mean, Komlos.sum_push]

private noncomputable def Komlos.gridEmb (d N : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun g k := (g k : ℝ) / N
  map_zero' := by
    ext k
    simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.push_apply]
  map_add' g g' := by
    ext k
    simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.push_apply, add_div]

private lemma Komlos.gridEmb_apply (d N : ℕ) (g : Fin d → ℤ) (k : Fin d) :
    Komlos.gridEmb d N g k = (g k : ℝ) / N := rfl

private lemma Komlos.gridEmb_injective {d N : ℕ} (hN : 0 < N) : Function.Injective (Komlos.gridEmb d N) := by
  intro g g' h
  ext k
  exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 hN.ne')).1 (congrFun h k)

private lemma Komlos.gridF_neg (N : ℕ) (j : ℤ) : Komlos.gridF N (-j) = Komlos.gridF N j := by simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.push_apply, Komlos.gridEmb_apply, Komlos.gridF]

private lemma Komlos.cubeP_neg (d N : ℕ) (g : Fin d → ℤ) : Komlos.cubeP d N (-g) = Komlos.cubeP d N g := by
  simp [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.push_apply, Komlos.gridEmb_apply, Komlos.gridF_neg, Komlos.cubeF]

private lemma Komlos.sum_smul_eq_zero_of_neg {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ F]
    (f : E →+ F) {P : E →₀ ℝ} (hP : ∀ x, P (-x) = P x) : (P.sum fun x r ↦ r • f x) = 0 := by
  have hP' : Finsupp.equivMapDomain (Equiv.neg E) P = P := by
    ext x
    simp only [Finsupp.equivMapDomain_apply, Equiv.neg_symm, Equiv.neg_apply, hP]
  apply (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
  rw [two_smul, ← eq_neg_iff_add_eq_zero]
  simpa only [hP', Equiv.neg_apply, map_neg, smul_neg, Finsupp.sum_neg] using
    Finsupp.sum_equivMapDomain (Equiv.neg E) P (fun x r ↦ r • f x)

private theorem Komlos.exists_nearInvariant {d N : ℕ} (hN : 0 < N) :
    ∃ P : (Fin d → ℝ) →₀ ℝ, Komlos.IsDist P ∧ Komlos.mean P = 0 ∧ (∀ x ∈ P.support, ‖x‖ ≤ 6) ∧
      ∀ g : Fin d → ℤ, (∑ k, ((g k : ℝ) / N) ^ 2) ≤ 1 →
        Komlos.shiftDist P (Komlos.gridEmb d N g) ≤ 3⁻¹ := by
  refine ⟨Komlos.push (Komlos.gridEmb d N) (Komlos.gridEmb_injective hN) (Komlos.cubeP d N), (Komlos.cubeP_isDist hN).push, ?_, ?_,
    ?_⟩
  · rw [Komlos.mean_push]
    exact Komlos.sum_smul_eq_zero_of_neg _ (Komlos.cubeP_neg d N)
  · intro x hx
    rw [Komlos.support_push, Finset.mem_map] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_
    intro k
    rw [Function.Embedding.coeFn_mk, Komlos.gridEmb_apply, Real.norm_eq_abs, abs_div, Nat.abs_cast,
      div_le_iff₀ (by positivity), abs_le, ← Komlos.cast_gridM]
    exact_mod_cast Finset.mem_Icc.1
      (Fintype.mem_piFinset.1 (Komlos.support_cubeP_subset (Komlos.support_gridF_subset N) hg) k)
  · intro g hg
    refine (Komlos.shiftDist_push (e := Komlos.gridEmb d N) g (Komlos.cubeP d N)).trans_le ?_
    apply le_of_sq_le_sq _ (by norm_num)
    apply (Komlos.shiftDist_cubeP_sq_le hN g).trans
    apply (div_le_div_of_nonneg_right hg (by norm_num)).trans (by norm_num)

private theorem Komlos.discrepancy_le_of_grid {d n N : ℕ} (hN : 0 < N) (g : Fin n → Fin d → ℤ)
    (hg : ∀ i, ∑ k, ((g i k : ℝ) / N) ^ 2 ≤ 1) :
    Komlos.discrepancy (Matrix.of fun (k : Fin d) (i : Fin n) ↦ (g i k : ℝ) / N) ≤ 36 := by
  obtain ⟨P, hP, hmean, hbox, hshift⟩ := Komlos.exists_nearInvariant (d := d) hN
  have hshift_scaled (i : Fin n) :
      Komlos.shiftDist P ((6 : ℝ) • (6 : ℝ)⁻¹ • Komlos.gridEmb d N (g i)) ≤ 3⁻¹ := by
    simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.push_apply, Komlos.gridEmb_apply, Komlos.gridF_neg, Komlos.cubeP_neg, smul_smul] using hshift (g i) (hg i)
  obtain ⟨ε, hε, hmem⟩ := Komlos.exists_isColouring_mean_add_sum_mem_convexHull n P hP
    (fun i ↦ (6 : ℝ)⁻¹ • Komlos.gridEmb d N (g i)) hshift_scaled
  rw [hmean, zero_add] at hmem
  have hball := convexHull_min (by
    intro x hx
    exact mem_closedBall_zero_iff.2 (hbox x hx)) (convex_closedBall 0 6) hmem
  have hsum : Matrix.mulVec (Matrix.of (fun (k : Fin d) (i : Fin n) ↦ (g i k : ℝ) / N)) ε
      = (6 : ℝ) • ∑ i, ε i • (6 : ℝ)⁻¹ • Komlos.gridEmb d N (g i) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
      Komlos.gridEmb_apply, Finset.mul_sum]
    congr with i
    ring
  refine Komlos.discrepancy_le_iff.2 ⟨ε, hε, ?_⟩
  rw [Komlos.colouringDiscrepancy, hsum, norm_smul, Real.norm_ofNat]
  linarith [mem_closedBall_zero_iff.1 hball]

private lemma Komlos.exists_int_approx (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ m : ℤ, |(m : ℝ) / N| ≤ |x| ∧ |x - (m : ℝ) / N| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  wlog hx : 0 ≤ x generalizing x
  · obtain ⟨m, h1, h2⟩ := this (-x) (by linarith)
    refine ⟨-m, ?_, ?_⟩
    · simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.push_apply, Komlos.gridEmb_apply, Komlos.gridF_neg, Komlos.cubeP_neg, neg_div] using h1
    · rwa [Int.cast_neg, neg_div, sub_neg_eq_add, ← abs_neg, neg_add']
  have h0 : (0 : ℝ) ≤ ⌊x * N⌋ := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
  refine ⟨⌊x * N⌋, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg hx, div_le_iff₀ hN']
    exact Int.floor_le _
  · rw [sub_div' hN'.ne', Int.self_sub_floor, abs_div, Nat.abs_cast,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le hN'.le

private lemma Komlos.exists_grid_approx {d n : ℕ} (v : Fin n → Fin d → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (g : Fin n → Fin d → ℤ), 0 < N ∧ (∀ i k, |(g i k : ℝ) / N| ≤ |v i k|) ∧
      ∀ i k, |v i k - (g i k : ℝ) / N| ≤ η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN0 : 0 < N := Nat.cast_pos.1 ((one_div_pos.2 hη).trans hN)
  have happ (i : Fin n) (k : Fin d) := Komlos.exists_int_approx (v i k) hN0
  choose g hg1 hg2 using happ
  refine ⟨N, g, hN0, hg1, ?_⟩
  intro i k
  exact (hg2 i k).trans ((one_div_le (Nat.cast_pos.2 hN0) hη).2 hN.le)

private theorem Komlos.discrepancy_le_of_forall_sum_sq_le_one_fin {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) : Komlos.discrepancy A ≤ 36 := by
  refine le_of_forall_pos_le_add ?_
  intro η hη
  obtain ⟨N, g, hN, happ1, happ2⟩ :=
    Komlos.exists_grid_approx (fun j i => A i j) (by positivity : 0 < η / (n + 1))
  set B := Matrix.of fun (i : Fin d) (j : Fin n) ↦ (g j i : ℝ) / N
  have hgrid (j) : ∑ i, ((g j i : ℝ) / N) ^ 2 ≤ 1 := by
    refine (Finset.sum_le_sum ?_).trans (hA j)
    intro i _
    exact sq_le_sq.2 (happ1 j i)
  obtain ⟨ε, hε, hB⟩ := Komlos.discrepancy_le_iff.1 (Komlos.discrepancy_le_of_grid hN g hgrid)
  refine Komlos.discrepancy_le_iff.2 ⟨ε, hε, ?_⟩
  rw [← add_sub_cancel B A]
  refine (Komlos.colouringDiscrepancy_add_le _ _ _).trans (add_le_add hB ?_)
  refine (Komlos.colouringDiscrepancy_le_of_abs_le hε (c := η / (n + 1)) (by positivity) ?_).trans ?_
  · intro i j
    simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.push_apply, Komlos.gridEmb_apply, Komlos.gridF_neg, Komlos.cubeP_neg, B] using happ2 j i
  · rw [Fintype.card_fin, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith

private theorem Komlos.discrepancy_le_of_forall_sum_sq_le_one {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) : Komlos.discrepancy A ≤ 36 := by
  classical
  set e := Fintype.equivFin m
  set f := Fintype.equivFin n
  have hA' (j) : ∑ i, (A.reindex e f) i j ^ 2 ≤ 1 :=
    (e.symm.sum_comp fun i ↦ A i (f.symm j) ^ 2).trans_le (hA _)
  obtain ⟨ε, hε, hbd⟩ := Komlos.discrepancy_le_iff.1
    (Komlos.discrepancy_le_of_forall_sum_sq_le_one_fin (A.reindex e f) hA')
  refine Komlos.discrepancy_le_iff.2 ⟨ε ∘ f, ?_, ?_⟩
  · intro j
    exact hε (f j)
  · rw [Komlos.colouringDiscrepancy_le_iff (by norm_num)] at hbd ⊢
    intro i
    rw [← f.symm.sum_comp]
    simpa [Komlos.tr_apply, Komlos.tr_zero, Komlos.incl_apply, Komlos.split_apply_zero, Komlos.split_apply_one, Komlos.tent_neg, Komlos.tent_zero, Komlos.cubeP_apply, Komlos.push_apply, Komlos.gridEmb_apply, Komlos.gridF_neg, Komlos.cubeP_neg] using hbd (e i)

private theorem Komlos.discrepancy_le_of_forall_sum_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ j, ∑ i, A i j ^ 2 ≤ C ^ 2) :
    Komlos.discrepancy A ≤ 36 * C := by
  refine le_of_forall_pos_le_add ?_
  intro δ hδ
  rw [show 36 * C + δ = (C + δ / 36) * 36 by ring,
    ← inv_mul_le_iff₀ (by positivity : 0 < C + δ / 36),
    ← abs_of_pos (by positivity : 0 < (C + δ / 36)⁻¹), ← Komlos.discrepancy_smul]
  apply Komlos.discrepancy_le_of_forall_sum_sq_le_one
  intro j
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [inv_pow, inv_mul_le_one₀ (by positivity)]
  refine (hA j).trans (pow_le_pow_left₀ hC ?_ 2)
  exact le_add_of_nonneg_right (by positivity)

theorem Opn.beck_fiala_conjecture :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m t : ℕ) (S : Fin m → Finset (Fin n)),
      (∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ t) →
      ∃ χ : Fin n → ℝ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
        ∀ i, |∑ j ∈ S i, χ j| ≤ C * Real.sqrt t := by
  classical
  refine ⟨36, by norm_num, ?_⟩
  intro n m t S hdeg
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if j ∈ S i then 1 else 0
  have hcol (j : Fin n) : ∑ i, A i j ^ 2 ≤ Real.sqrt t ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i, A i j ^ 2 = ∑ i : Fin m, if j ∈ S i then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : j ∈ S i <;> simp [A, h]
      _ = ((Finset.univ.filter fun i => j ∈ S i).card : ℝ) := Finset.sum_boole _ _
      _ ≤ (t : ℝ) := by exact_mod_cast hdeg j
  obtain ⟨χ, hχ, hbd⟩ := Komlos.discrepancy_le_iff.1
    (Komlos.discrepancy_le_of_forall_sum_sq_le A (Real.sqrt_nonneg _) hcol)
  refine ⟨χ, hχ, fun i ↦ ?_⟩
  have hi := (Komlos.colouringDiscrepancy_le_iff (by positivity)).1 hbd i
  have heq : (∑ j, A i j * χ j) = ∑ j ∈ S i, χ j := by
    calc
      (∑ j, A i j * χ j) = ∑ j, if j ∈ S i then χ j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j ∈ S i <;> simp [A, h]
      _ = ∑ j ∈ S i, χ j := by rw [← Finset.sum_filter]; simp
  rwa [heq] at hi
