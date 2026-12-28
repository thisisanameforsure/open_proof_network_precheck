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
import Defs.CombinatoricsAPBasic
import Defs.CombinatoricsBasic
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Erdős problem 156: Does there exist a maximal Sidon set $A\subset \{1,\ldots,N\}$ of size $O(N^{1/3})$? — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/156.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Finset Filter
open Erdos156

/- Adaptation by Haowei Li, https://orcid.org/0000-0002-1268-6586,
math-volunteer-bc355864, with OpenAI Codex. The small maximal Sidon set construction is credited to Will Howe, Grant Huffman,
Jensen Kohlmeyer and Liam Kruer. Conjectures.io entry 86a1df7c-3b48-45e9-b28c-1690a27a8570
and its Left to Solve port provide the source proof. The parity-sensitive finite
count and its minimum-size consequence were added for this contribution. Copyright 2026 Guillaume Baud and the Left to Solve
contributors, Apache License 2.0. -/

/-!
Proof of Erdős Problem 156 (maximal Sidon sets of size O(N^{1/3})). Ported from the
certified conjectures.io result 86a1df7c-3b48-45e9-b28c-1690a27a8570 (solver credited in the PR body;
Lean-verified 2 Nov 2026, certified 6 Nov 2026). Changes: wrapped in a namespace and
restated the final theorem against the catalogue declaration.
-/

/-!
# Erdős problem 156: a small maximal Sidon set

This file proves the Conjectures.io target `target` using finite
sign-pattern selection, quadratic Sidon sets, two separated covering alphabets,
periodic tagged anchors, Bertrand's postulate, and maximal completion.

Upload this file as the proof payload. The site supplies the trusted imports
and the enclosing Bounty namespace. All auxiliary proofs are included below.
-/

private theorem independent_of_all_patterns {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → Module.Dual ℝ V)
    (hpatterns : ∀ S : Finset ι, ∃ x : V, ∀ i, 0 < f i x ↔ i ∈ S) :
    LinearIndependent ℝ f := by
  classical
  have hnonpos : ∀ g : ι → ℝ, ∑ i, g i • f i = 0 → ∀ i, g i ≤ 0 := by
    intro g hg i
    by_contra! hi
    let S := univ.filter fun j => 0 < g j
    obtain ⟨x, hx⟩ := hpatterns S
    have hterms : ∀ j ∈ (univ : Finset ι), 0 ≤ g j * f j x := by
      intro j _
      by_cases hj : 0 < g j
      · exact (mul_pos hj ((hx j).mpr (mem_filter.mpr ⟨mem_univ _, hj⟩))).le
      · have hfx : f j x ≤ 0 := by
          by_contra! hfx
          exact hj (mem_filter.mp ((hx j).mp hfx)).2
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hj) hfx
    have hip : 0 < g i * f i x :=
      mul_pos hi ((hx i).mpr (mem_filter.mpr ⟨mem_univ _, hi⟩))
    have hsum : 0 < ∑ j, g j * f j x :=
      sum_pos' hterms ⟨i, mem_univ _, hip⟩
    have heval := congrArg (fun L : Module.Dual ℝ V => L x) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at heval
    linarith
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hneg : ∑ j, (-g j) • f j = 0 := by
    have hterm : ∀ j, (-g j) • f j = -(g j • f j) := fun j => neg_smul (g j) (f j)
    simp_rw [hterm]
    rw [sum_neg_distrib, hg, neg_zero]
  have h₁ := hnonpos g hg i
  have h₂ := hnonpos (fun j => -g j) hneg i
  linarith

private noncomputable def positiveFamily {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → Module.Dual ℝ V) : Finset (Finset ι) := by
  classical
  exact univ.filter fun S => ∃ x : V, ∀ i, 0 < f i x ↔ i ∈ S

private theorem mem_positiveFamily {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] {f : ι → Module.Dual ℝ V} {S : Finset ι} :
    S ∈ positiveFamily f ↔ ∃ x : V, ∀ i, 0 < f i x ↔ i ∈ S := by
  classical
  simp [positiveFamily]

private theorem independent_of_shattered {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] {f : ι → Module.Dual ℝ V} {S : Finset ι}
    (hS : (positiveFamily f).Shatters S) :
    LinearIndependent ℝ (fun i : S => f i) := by
  classical
  apply independent_of_all_patterns
  intro T
  let T' := T.image (fun i : S => (i : ι))
  have hsub : T' ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact j.property
  obtain ⟨U, hU, heq⟩ := hS hsub
  obtain ⟨x, hx⟩ := mem_positiveFamily.mp hU
  refine ⟨x, fun i => ?_⟩
  have himem : (i : ι) ∈ T' ↔ i ∈ T := by
    simp [T', mem_image]
  have hiU : (i : ι) ∈ U ↔ (i : ι) ∈ T' := by
    have h := congrArg (fun A : Finset ι => (i : ι) ∈ A) heq
    simpa only [mem_inter, i.property, true_and] using Iff.of_eq h
  exact (hx i).trans (hiU.trans himem)

private theorem positiveFamily_vcDim_le {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (f : ι → Module.Dual ℝ V) :
    (positiveFamily f).vcDim ≤ Module.finrank ℝ V := by
  classical
  apply Finset.sup_le
  intro S hS
  have hi := independent_of_shattered (mem_shatterer.mp hS)
  have hc := hi.fintype_card_le_finrank
  simpa only [Fintype.card_coe, Subspace.dual_finrank_eq] using hc

private theorem family_card_le_of_vcDim_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) {d : ℕ} (hd : F.vcDim ≤ d) :
    F.card ≤ (d + 1) * (Fintype.card ι + 1) ^ d := by
  calc
    F.card ≤ F.shatterer.card := card_le_card_shatterer F
    _ ≤ ∑ k ∈ Iic F.vcDim, (Fintype.card ι).choose k := card_shatterer_le_sum_vcDim
    _ ≤ ∑ _k ∈ Iic F.vcDim, (Fintype.card ι + 1) ^ d := by
      apply sum_le_sum
      intro k hk
      have hkd : k ≤ d := (mem_Iic.mp hk).trans hd
      calc
        (Fintype.card ι).choose k ≤ (Fintype.card ι) ^ k := Nat.choose_le_pow _ _
        _ ≤ (Fintype.card ι + 1) ^ k := Nat.pow_le_pow_left (by omega) k
        _ ≤ (Fintype.card ι + 1) ^ d := Nat.pow_le_pow_right (by omega) hkd
    _ = (F.vcDim + 1) * (Fintype.card ι + 1) ^ d := by simp
    _ ≤ (d + 1) * (Fintype.card ι + 1) ^ d := by gcongr

private theorem positiveFamily_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (f : ι → Module.Dual ℝ V) :
    (positiveFamily f).card ≤
      (Module.finrank ℝ V + 1) * (Fintype.card ι + 1) ^ (Module.finrank ℝ V) :=
  family_card_le_of_vcDim_le _ (positiveFamily_vcDim_le f)

private noncomputable def positiveSet {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → Module.Dual ℝ V) (x : V) : Finset ι := by
  classical
  exact univ.filter fun i => 0 < f i x

private theorem positiveSet_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → Module.Dual ℝ V) (x : V) :
    positiveSet f x ∈ positiveFamily f := by
  classical
  apply mem_positiveFamily.mpr
  exact ⟨x, fun i => by simp [positiveSet]⟩

/-- Finite labels determined by signs have a polynomial cardinality bound, including zeros. -/
private theorem sign_determined_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] {X α : Type*} [DecidableEq α]
    (f : ι → Module.Dual ℝ V) (embed : X → V) (label : X → α) (F : Finset α)
    (hrealize : ∀ a ∈ F, ∃ x : X, label x = a)
    (hdet : ∀ x y, (∀ i,
      (0 < f i (embed x) ↔ 0 < f i (embed y)) ∧
      (f i (embed x) < 0 ↔ f i (embed y) < 0)) → label x = label y) :
    F.card ≤ ((Module.finrank ℝ V + 1) *
      (Fintype.card ι + 1) ^ (Module.finrank ℝ V)) ^ 2 := by
  classical
  let rep (a : F) : X := Classical.choose (hrealize a a.property)
  have hrep (a : F) : label (rep a) = a := Classical.choose_spec (hrealize a a.property)
  let g : F → (positiveFamily f) × (positiveFamily (fun i => -f i)) := fun a =>
    (⟨positiveSet f (embed (rep a)), positiveSet_mem _ _⟩,
      ⟨positiveSet (fun i => -f i) (embed (rep a)), positiveSet_mem _ _⟩)
  have hginj : Function.Injective g := by
    intro a b hab
    have hpos : positiveSet f (embed (rep a)) = positiveSet f (embed (rep b)) :=
      congrArg (fun z : (positiveFamily f) × (positiveFamily (fun i => -f i)) => z.1.val) hab
    have hneg : positiveSet (fun i => -f i) (embed (rep a)) =
        positiveSet (fun i => -f i) (embed (rep b)) :=
      congrArg (fun z : (positiveFamily f) × (positiveFamily (fun i => -f i)) => z.2.val) hab
    apply Subtype.ext
    rw [← hrep a, ← hrep b]
    apply hdet
    intro i
    constructor
    · have h := congrArg (fun S : Finset ι => i ∈ S) hpos
      simpa [positiveSet] using Iff.of_eq h
    · have h := congrArg (fun S : Finset ι => i ∈ S) hneg
      simpa [positiveSet] using Iff.of_eq h
  have hcard : F.card ≤ (positiveFamily f).card * (positiveFamily (fun i => -f i)).card := by
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective g hginj
  exact hcard.trans (by
    simpa only [pow_two] using Nat.mul_le_mul (positiveFamily_card_le f)
      (positiveFamily_card_le (fun i => -f i)))

private def augmentForm {V : Type*} [AddCommGroup V] [Module ℝ V] (a : Module.Dual ℝ V) (c : ℝ) : Module.Dual ℝ (ℝ × V) :=
  c • LinearMap.fst ℝ ℝ V + a.comp (LinearMap.snd ℝ ℝ V)

private theorem augmentForm_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (a : Module.Dual ℝ V) (c : ℝ) (x : V) :
    augmentForm a c (1, x) = c + a x := by
  simp [augmentForm]

/-- An explicit uniform bound for labels determined by finitely many affine signs. -/
private theorem affine_sign_determined_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] {X α : Type*} [DecidableEq α]
    (a : ι → Module.Dual ℝ V) (c : ι → ℝ) (embed : X → V) (label : X → α) (F : Finset α)
    (hrealize : ∀ y ∈ F, ∃ x : X, label x = y)
    (hdet : ∀ x y, (∀ i,
      (0 < c i + a i (embed x) ↔ 0 < c i + a i (embed y)) ∧
      (c i + a i (embed x) < 0 ↔ c i + a i (embed y) < 0)) → label x = label y) :
    F.card ≤ ((Module.finrank ℝ V + 2) *
      (Fintype.card ι + 1) ^ (Module.finrank ℝ V + 1)) ^ 2 := by
  have h := sign_determined_card_le (fun i => augmentForm (a i) (c i))
    (fun x => (1, embed x)) label F hrealize (by simpa only [augmentForm_apply] using hdet)
  simpa [Module.finrank_prod, add_assoc, add_comm, add_left_comm] using h

private theorem floor_mem_cut_interval {B : ℕ} {x : ℝ}
    (hx : -(B : ℝ) ≤ x ∧ x ≤ B) : ⌊x⌋ ∈ Icc (-(B : ℤ)) B := by
  apply mem_Icc.mpr
  constructor
  · apply Int.le_floor.mpr
    simpa using hx.1
  · apply Int.floor_le_iff.mpr
    push_cast
    linarith [hx.2]

private theorem floor_eq_of_integer_cuts {B : ℕ} {x y : ℝ}
    (hx : -(B : ℝ) ≤ x ∧ x ≤ B) (hy : -(B : ℝ) ≤ y ∧ y ≤ B)
    (hcuts : ∀ k ∈ Icc (-(B : ℤ)) B, (x - k < 0 ↔ y - k < 0)) :
    ⌊x⌋ = ⌊y⌋ := by
  apply le_antisymm
  · apply Int.le_floor.mpr
    have hcut := hcuts ⌊x⌋ (floor_mem_cut_interval hx)
    have hfloor := Int.floor_le x
    by_contra! h
    have hycut : y - (⌊x⌋ : ℝ) < 0 := by linarith
    have := hcut.mpr hycut
    linarith
  · apply Int.le_floor.mpr
    have hcut := hcuts ⌊y⌋ (floor_mem_cut_interval hy)
    have hfloor := Int.floor_le y
    by_contra! h
    have hxcut : x - (⌊y⌋ : ℝ) < 0 := by linarith
    have := hcut.mp hxcut
    linarith

private theorem fract_lt_iff_of_integer_cuts {B : ℕ} {x y u v : ℝ}
    (hx : -(B : ℝ) ≤ x ∧ x ≤ B) (hy : -(B : ℝ) ≤ y ∧ y ≤ B)
    (hcuts : ∀ k ∈ Icc (-(B : ℤ)) B, (x - k < 0 ↔ y - k < 0))
    (hcomp : ∀ k ∈ Icc (-(B : ℤ)) B, (x - u - k < 0 ↔ y - v - k < 0)) :
    Int.fract x < u ↔ Int.fract y < v := by
  have hfloor := floor_eq_of_integer_cuts hx hy hcuts
  have h := hcomp ⌊x⌋ (floor_mem_cut_interval hx)
  change x - (⌊x⌋ : ℝ) < u ↔ y - (⌊y⌋ : ℝ) < v
  rw [← hfloor]
  constructor
  · intro hx'
    have hx'' : x - u - (⌊x⌋ : ℝ) < 0 := by linarith
    have hy' := h.mp hx''
    linarith
  · intro hy'
    have hy'' : y - v - (⌊x⌋ : ℝ) < 0 := by linarith
    have hx' := h.mpr hy''
    linarith

/-- Fractional affine phases with a bounded range still have polynomially many labels. -/
private theorem fractional_phase_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] {X α : Type*} [DecidableEq α]
    (f g : ι → Module.Dual ℝ V) (cf cg : ι → ℝ)
    (embed : X → V) (label : X → α) (F : Finset α) (B : ℕ)
    (hbound : ∀ x i, -(B : ℝ) ≤ cf i + f i (embed x) ∧ cf i + f i (embed x) ≤ B)
    (hrealize : ∀ y ∈ F, ∃ x : X, label x = y)
    (hdet : ∀ x y, (∀ i,
      (Int.fract (cf i + f i (embed x)) < cg i + g i (embed x) ↔
       Int.fract (cf i + f i (embed y)) < cg i + g i (embed y))) → label x = label y) :
    F.card ≤ ((Module.finrank ℝ V + 2) *
      (2 * Fintype.card ι * (2 * B + 1) + 1) ^ (Module.finrank ℝ V + 1)) ^ 2 := by
  classical
  let J := Bool × ι × ↥(Icc (-(B : ℤ)) B)
  let af : J → Module.Dual ℝ V := fun j => if j.1 then f j.2.1 - g j.2.1 else f j.2.1
  let ac : J → ℝ := fun j =>
    if j.1 then cf j.2.1 - cg j.2.1 - (j.2.2 : ℤ) else cf j.2.1 - (j.2.2 : ℤ)
  have hdet' : ∀ x y, (∀ j : J,
      (0 < ac j + af j (embed x) ↔ 0 < ac j + af j (embed y)) ∧
      (ac j + af j (embed x) < 0 ↔ ac j + af j (embed y) < 0)) → label x = label y := by
    intro x y hsign
    apply hdet
    intro i
    apply fract_lt_iff_of_integer_cuts (hbound x i) (hbound y i)
    · intro k hk
      have h := (hsign (false, i, ⟨k, hk⟩)).2
      simp only [af, ac, Bool.false_eq_true, ite_false] at h
      constructor
      · intro h'
        have hh := h.mp (by linarith)
        linarith
      · intro h'
        have hh := h.mpr (by linarith)
        linarith
    · intro k hk
      have h := (hsign (true, i, ⟨k, hk⟩)).2
      simp only [af, ac, ite_true, LinearMap.sub_apply] at h
      constructor
      · intro h'
        have hh := h.mp (by linarith)
        linarith
      · intro h'
        have hh := h.mpr (by linarith)
        linarith
  have hc := affine_sign_determined_card_le af ac embed label F hrealize hdet'
  have hcutcard : Fintype.card ↥(Icc (-(B : ℤ)) B) = 2 * B + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  have hJ : Fintype.card J = 2 * Fintype.card ι * (2 * B + 1) := by
    simp [J, hcutcard, mul_assoc]
  simpa only [hJ] using hc

/-- Finite union-bound form of the manuscript's random-word argument. -/
private theorem exists_hitting_word {m b : ℕ} (patterns : Finset (Fin m → Finset (Fin b)))
    (hne : ∀ G ∈ patterns, ∀ i, (G i).Nonempty)
    (hsize : patterns.card * (b - 1) ^ m < b ^ m) :
    ∃ w : Fin m → Fin b, ∀ G ∈ patterns, ∃ i, w i ∈ G i := by
  classical
  let bad (G : Fin m → Finset (Fin b)) : Finset (Fin m → Fin b) :=
    Fintype.piFinset fun i => univ \ G i
  have hbad (G) (hG : G ∈ patterns) : (bad G).card ≤ (b - 1) ^ m := by
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _ : Fin m, (b - 1) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        have hi : 1 ≤ (G i).card := card_pos.mpr (hne G hG i)
        simp only [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        omega
      _ = (b - 1) ^ m := by simp
  let excluded := patterns.biUnion bad
  have hexcluded : excluded.card < Fintype.card (Fin m → Fin b) := by
    calc
      excluded.card ≤ ∑ G ∈ patterns, (bad G).card := card_biUnion_le
      _ ≤ ∑ _G ∈ patterns, (b - 1) ^ m := sum_le_sum hbad
      _ = patterns.card * (b - 1) ^ m := by simp
      _ < b ^ m := hsize
      _ = Fintype.card (Fin m → Fin b) := by simp
  have houtside : ∃ w : Fin m → Fin b, w ∉ excluded := by
    by_contra! h
    have hu : (univ : Finset (Fin m → Fin b)) ⊆ excluded := fun w _ => h w
    have := card_le_card hu
    simp only [card_univ] at this
    omega
  obtain ⟨w, hw⟩ := houtside
  refine ⟨w, ?_⟩
  intro G hG
  by_contra! h
  apply hw
  apply mem_biUnion.mpr
  refine ⟨G, hG, Fintype.mem_piFinset.mpr ?_⟩
  intro i
  exact mem_sdiff.mpr ⟨mem_univ _, h i⟩

/-- One word can hit every pattern under each member of a finite set of permutations. -/
private theorem exists_hitting_word_permutations {m b : ℕ}
    (patterns : Finset (Fin m → Finset (Fin b))) (perms : Finset (Equiv.Perm (Fin m)))
    (hne : ∀ G ∈ patterns, ∀ i, (G i).Nonempty)
    (hsize : perms.card * patterns.card * (b - 1) ^ m < b ^ m) :
    ∃ w : Fin m → Fin b, ∀ e ∈ perms, ∀ G ∈ patterns, ∃ i, w (e i) ∈ G i := by
  classical
  let transformed := (perms ×ˢ patterns).image fun (e, G) i => G (e.symm i)
  have hnonempty : ∀ G ∈ transformed, ∀ i, (G i).Nonempty := by
    intro G hG i
    obtain ⟨⟨e, H⟩, hEH, rfl⟩ := mem_image.mp hG
    exact hne H (mem_product.mp hEH).2 (e.symm i)
  have hcard : transformed.card ≤ perms.card * patterns.card := by
    exact (card_image_le).trans_eq (card_product _ _)
  obtain ⟨w, hw⟩ := exists_hitting_word transformed hnonempty
    (lt_of_le_of_lt (Nat.mul_le_mul_right ((b - 1) ^ m) hcard) hsize)
  refine ⟨w, ?_⟩
  intro e he G hG
  have hmem : (fun i => G (e.symm i)) ∈ transformed :=
    mem_image.mpr ⟨(e, G), mem_product.mpr ⟨he, hG⟩, rfl⟩
  obtain ⟨i, hi⟩ := hw _ hmem
  exact ⟨e.symm i, by simpa using hi⟩

/-- Every fixed polynomial times `(b - 1)^m` is eventually smaller than `b^m`. -/
private theorem polynomial_geometric_eventually_lt (A B b : ℕ) (hb : 1 < b) :
    ∀ᶠ m : ℕ in atTop, A * m ^ B * (b - 1) ^ m < b ^ m := by
  have hnorm : ‖((b - 1 : ℕ) : ℝ)‖ < (b : ℝ) := by
    rw [Real.norm_natCast]
    exact_mod_cast (by omega : b - 1 < b)
  have hsmall :=
    (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (R := ℝ) B hnorm).const_mul_left
      (A : ℝ)
  have hbound := hsmall.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hbound] with m hm
  have hle : ((A * m ^ B * (b - 1) ^ m : ℕ) : ℝ) ≤ 1 / 2 * (b : ℝ) ^ m := by
    simpa [norm_mul, norm_pow, Real.norm_natCast, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hm
  have hpos : (0 : ℝ) < (b : ℝ) ^ m := by
    apply pow_pos
    exact_mod_cast (by omega : 0 < b)
  have hlt : ((A * m ^ B * (b - 1) ^ m : ℕ) : ℝ) < (b : ℝ) ^ m := by linarith
  exact_mod_cast hlt

/-- Polynomially many nonempty choice matrices admit a common hitting word. -/
private theorem exists_hitting_word_of_polynomial_bound {A B b : ℕ} (hb : 1 < b)
    (patterns : (m : ℕ) → Finset (Fin m → Finset (Fin b)))
    (hne : ∀ m, ∀ G ∈ patterns m, ∀ i, (G i).Nonempty)
    (hcard : ∀ m, (patterns m).card ≤ A * m ^ B) (lower : ℕ) :
    ∃ m ≥ lower, ∃ w : Fin m → Fin b, ∀ G ∈ patterns m, ∃ i, w i ∈ G i := by
  obtain ⟨m, hm, hlower⟩ :=
    ((polynomial_geometric_eventually_lt A B b hb).and (eventually_ge_atTop lower)).exists
  refine ⟨m, hlower, exists_hitting_word (patterns m) (hne m) ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right ((b - 1) ^ m) (hcard m)) hm

private theorem pair_of_sum_sq {F : Type*} [Field F] {x y z w : F}
    (h2 : (2 : F) ≠ 0) (hs : x + y = z + w)
    (hq : x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hp : x * y = z * w := by
    apply mul_left_cancel₀ h2
    linear_combination (x + y + z + w) * hs - hq
  have hr : (x - z) * (x - w) = 0 := by
    linear_combination x * hs - hp
  rcases mul_eq_zero.mp hr with h | h
  · left
    have hx := sub_eq_zero.mp h
    exact ⟨hx, add_left_cancel (hx ▸ hs)⟩
  · right
    have hx := sub_eq_zero.mp h
    refine ⟨hx, ?_⟩
    rw [hx, add_comm z w] at hs
    exact add_left_cancel hs

/-- The integer representative used for the manuscript's quadratic seed. -/
private def quadraticMark (p t : ℕ) : ℕ := t + 2 * p * (t ^ 2 % p)

/-- The seed has one mark for every residue modulo `p`. -/
private def quadraticSeed (p : ℕ) : Finset ℕ := (range p).image (quadraticMark p)

private theorem quadraticMark_mod (p t : ℕ) :
    quadraticMark p t % (2 * p) = t % (2 * p) := by
  simp [quadraticMark, Nat.add_mod]

/-- Equality of seed pair sums determines the unordered pair of parameters. -/
private theorem quadraticMark_pair {p i j k l : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hi : i < p) (hj : j < p) (hk : k < p) (hl : l < p)
    (h : quadraticMark p i + quadraticMark p j =
      quadraticMark p k + quadraticMark p l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hsum : i + j = k + l := by
    have hm := congrArg (fun n : ℕ => n % (2 * p)) h
    have hpair (a b : ℕ) : (quadraticMark p a + quadraticMark p b) % (2 * p) =
        (a + b) % (2 * p) := by
      calc
        _ = (quadraticMark p a % (2 * p) + quadraticMark p b % (2 * p)) %
            (2 * p) := Nat.add_mod _ _ _
        _ = (a % (2 * p) + b % (2 * p)) % (2 * p) := by
          rw [quadraticMark_mod, quadraticMark_mod]
        _ = (a + b) % (2 * p) := (Nat.add_mod _ _ _).symm
    have hm' : (i + j) % (2 * p) = (k + l) % (2 * p) := by
      rwa [hpair, hpair] at hm
    rwa [Nat.mod_eq_of_lt (by omega : i + j < 2 * p),
      Nat.mod_eq_of_lt (by omega : k + l < 2 * p)] at hm'
  have hres : i ^ 2 % p + j ^ 2 % p = k ^ 2 % p + l ^ 2 % p := by
    have hpos := hp.pos
    dsimp [quadraticMark] at h
    nlinarith
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro heq
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp heq
    have := (Nat.dvd_prime Nat.prime_two).mp hd
    rcases this with h | h
    · exact hp.ne_one h
    · exact hodd h
  have hs : (i : ZMod p) + j = (k : ZMod p) + l := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) hsum
  have hq : (i : ZMod p) ^ 2 + (j : ZMod p) ^ 2 =
      (k : ZMod p) ^ 2 + (l : ZMod p) ^ 2 := by
    have heq := congrArg (fun n : ℕ => (n : ZMod p)) hres
    simpa using heq
  have hinj : ∀ {a b : ℕ}, a < p → b < p →
      (a : ZMod p) = b → a = b := by
    intro a b ha hb hab
    have heq := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using heq
  rcases pair_of_sum_sq htwo hs hq with h | h
  · exact Or.inl ⟨hinj hi hk h.1, hinj hj hl h.2⟩
  · exact Or.inr ⟨hinj hi hl h.1, hinj hj hk h.2⟩

/-- A field difference lifts to an actual integer difference with two binary carries. -/
private theorem quadratic_difference_lift {p d H : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hd0 : 0 < d) (hdp : d < p) (hH0 : 0 < H) (hHp : H < p) :
    ∃ t < p, ∃ u < p, ∃ σ : ℕ, σ ≤ 1 ∧ ∃ ε : ℕ, ε ≤ 1 ∧
      (quadraticMark p t : ℤ) - quadraticMark p u =
        d - (p : ℤ) * σ + 2 * p * H - 2 * (p : ℤ) ^ 2 * ε := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro heq
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp heq
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact hp.ne_one h
    · exact hodd h
  have hd : (d : ZMod p) ≠ 0 := by
    intro heq
    have hm := (ZMod.natCast_eq_natCast_iff' d 0 p).mp (by simpa using heq)
    simp only [Nat.mod_eq_of_lt hdp, Nat.zero_mod] at hm
    omega
  have hden : (2 * (d : ZMod p)) ≠ 0 := mul_ne_zero htwo hd
  let t := (((H : ZMod p) + (d : ZMod p) ^ 2) / (2 * d)).val
  have ht : t < p := ZMod.val_lt _
  have htf : (t : ZMod p) = ((H : ZMod p) + (d : ZMod p) ^ 2) / (2 * d) :=
    ZMod.natCast_zmod_val _
  have hlin : 2 * (d : ZMod p) * t = H + (d : ZMod p) ^ 2 := by
    rw [htf]
    field_simp
  let σ : ℕ := if d ≤ t then 0 else 1
  let u : ℕ := if d ≤ t then t - d else t + p - d
  have hσ : σ ≤ 1 := by dsimp [σ]; split_ifs <;> omega
  have hu : u < p := by dsimp [u]; split_ifs <;> omega
  have husum : u + d = t + p * σ := by
    dsimp [u, σ]
    split_ifs <;> simp <;> omega
  have hsub : (t : ℤ) - u = d - (p : ℤ) * σ := by
    have hz : (u : ℤ) + d = t + (p : ℤ) * σ := by exact_mod_cast husum
    omega
  have huf : (u : ZMod p) = (t : ZMod p) - d := by
    apply eq_sub_of_add_eq
    have hz := congrArg (fun n : ℕ => (n : ZMod p)) husum
    simpa using hz
  have hq : (t : ZMod p) ^ 2 - (u : ZMod p) ^ 2 = H := by
    rw [huf]
    linear_combination hlin
  have hdiv : (p : ℤ) ∣ ((t ^ 2 % p : ℕ) : ℤ) - (u ^ 2 % p : ℕ) - H := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    simpa using sub_eq_zero.mpr hq
  obtain ⟨z, hz⟩ := hdiv
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have htq0 : (0 : ℤ) ≤ (t ^ 2 % p : ℕ) := Nat.cast_nonneg _
  have huq0 : (0 : ℤ) ≤ (u ^ 2 % p : ℕ) := Nat.cast_nonneg _
  have htq : ((t ^ 2 % p : ℕ) : ℤ) < p := by exact_mod_cast Nat.mod_lt (t ^ 2) hp.pos
  have huq : ((u ^ 2 % p : ℕ) : ℤ) < p := by exact_mod_cast Nat.mod_lt (u ^ 2) hp.pos
  have hHz0 : (0 : ℤ) < H := by exact_mod_cast hH0
  have hHzp : (H : ℤ) < p := by exact_mod_cast hHp
  have hzlo : -1 ≤ z := by
    by_contra! h
    have : z ≤ -2 := by omega
    nlinarith
  have hzhi : z ≤ 0 := by
    by_contra! h
    have : 1 ≤ z := h
    nlinarith
  have hzcases : z = -1 ∨ z = 0 := by omega
  refine ⟨t, ht, u, hu, σ, hσ, ?_⟩
  rcases hzcases with rfl | rfl
  · refine ⟨1, by decide, ?_⟩
    simp only [quadraticMark, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one]
    nlinarith
  · refine ⟨0, by decide, ?_⟩
    simp only [quadraticMark, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, mul_zero,
      sub_zero]
    nlinarith

/-- Six translates already suffice for the local step called the eight-option fact. -/
private theorem quadratic_six_option_cover {p d H k τ : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hd0 : 0 < d) (hdp : d < p) (hH0 : 0 < H) (hHp : H < p) (hτ : τ ≤ 1) :
    ∃ s : ℕ, s ≤ 2 ∧ ∃ ε : ℕ, ε ≤ 1 ∧ ∃ a ∈ quadraticSeed p,
      ∃ b ∈ quadraticSeed p,
        (d : ℤ) + p * τ + 2 * p * (H + k) =
          a - b + (p : ℤ) * (2 * k + s) + ε * (2 * (p : ℤ) ^ 2) := by
  obtain ⟨t, ht, u, hu, σ, hσ, ε, hε, hid⟩ :=
    quadratic_difference_lift hp hodd hd0 hdp hH0 hHp
  refine ⟨τ + σ, by omega, ε, hε, quadraticMark p t,
    mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩, quadraticMark p u,
    mem_image.mpr ⟨u, mem_range.mpr hu, rfl⟩, ?_⟩
  push_cast
  nlinarith [hid]

/-- The quadratic seed is a strong Sidon set, including diagonal pair sums. -/
private theorem quadraticSeed_isSidon {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    IsSidon (quadraticSeed p : Set ℕ) := by
  intro x hx y hy z hz w hw h
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hw
  rcases quadraticMark_pair hp hodd (mem_range.mp hi) (mem_range.mp hk)
      (mem_range.mp hj) (mem_range.mp hl) h with h | h
  · exact Or.inl ⟨congrArg (quadraticMark p) h.1, congrArg (quadraticMark p) h.2⟩
  · exact Or.inr ⟨congrArg (quadraticMark p) h.1, congrArg (quadraticMark p) h.2⟩

/-- There are exactly `p` distinct marks in the quadratic seed. -/
private theorem quadraticSeed_card (p : ℕ) : (quadraticSeed p).card = p := by
  rw [quadraticSeed, card_image_iff.mpr, card_range]
  intro a ha b hb heq
  have hm := congrArg (fun n : ℕ => n % (2 * p)) heq
  rw [quadraticMark_mod, quadraticMark_mod,
    Nat.mod_eq_of_lt (by have := mem_range.mp ha; omega),
    Nat.mod_eq_of_lt (by have := mem_range.mp hb; omega)] at hm
  exact hm

/-- Every seed mark lies in the manuscript's interval `[0, 2 p²)`. -/
private theorem quadraticMark_lt {p t : ℕ} (ht : t < p) : quadraticMark p t < 2 * p ^ 2 := by
  have hp : 0 < p := by omega
  have hq := Nat.mod_lt (t ^ 2) hp
  have hq' : t ^ 2 % p + 1 ≤ p := by omega
  dsimp [quadraticMark]
  nlinarith

/-- Distinct ordered pairs in a Sidon set have distinct nonzero differences. -/
private theorem sidon_difference_injective {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) :
    Set.InjOn (fun q : ℕ × ℕ => (q.1 : ℤ) - q.2) (A.offDiag : Set (ℕ × ℕ)) := by
  intro q hq r hr heq
  obtain ⟨hq₁, hq₂, hqne⟩ := mem_offDiag.mp hq
  obtain ⟨hr₁, hr₂, _⟩ := mem_offDiag.mp hr
  change (q.1 : ℤ) - (q.2 : ℤ) = (r.1 : ℤ) - (r.2 : ℤ) at heq
  have hsum : q.1 + r.2 = r.1 + q.2 := by omega
  rcases hA q.1 hq₁ r.1 hr₁ r.2 hr₂ q.2 hq₂ hsum with h | h
  · exact Prod.ext h.1 h.2.symm
  · exact (hqne h.1).elim

/-- A cardinality bound obtained by counting differences in an interval. -/
private theorem sidon_interval_count {A : Finset ℕ} {u L : ℕ}
    (hA : IsSidon (A : Set ℕ))
    (hinterval : ∀ x ∈ A, u ≤ x ∧ x ≤ u + L) :
    A.card * A.card - A.card ≤ 2 * L + 1 := by
  let differences := A.offDiag.image fun q : ℕ × ℕ => (q.1 : ℤ) - q.2
  have hcard : differences.card = A.offDiag.card :=
    card_image_iff.mpr (sidon_difference_injective hA)
  have hsub : differences ⊆ Icc (-(L : ℤ)) L := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    have hq₁ := hinterval q.1 (mem_offDiag.mp hq).1
    have hq₂ := hinterval q.2 (mem_offDiag.mp hq).2.1
    apply mem_Icc.mpr
    constructor <;> omega
  have hlength : (Icc (-(L : ℤ)) L).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  have hc := card_le_card hsub
  rwa [hcard, offDiag_card, hlength] at hc

/-- An interval of diameter at most `10 p²` contains at most `5 p` Sidon marks. -/
private theorem sidon_interval_count_five_mul {A : Finset ℕ} {u L p : ℕ}
    (hp : 1 ≤ p) (hL : L ≤ 10 * p ^ 2) (hA : IsSidon (A : Set ℕ))
    (hinterval : ∀ x ∈ A, u ≤ x ∧ x ≤ u + L) : A.card ≤ 5 * p := by
  have hc := sidon_interval_count hA hinterval
  by_contra! hgt
  have hlow : 5 * p + 1 ≤ A.card := hgt
  have hprod : (5 * p + 1) * (5 * p) ≤ A.card * (A.card - 1) :=
    Nat.mul_le_mul hlow (by omega)
  rw [Nat.mul_sub_left_distrib, mul_one] at hprod
  nlinarith

/-- At most `2 p` marks can lie among multiples of `p` when `N / p ≤ p²`. -/
private theorem sidon_multiples_count {A : Finset ℕ} {N p : ℕ}
    (hp : 1 ≤ p) (hN : N / p ≤ p ^ 2) (hA : IsSidon (A : Set ℕ))
    (hdiv : ∀ x ∈ A, p ∣ x) (hbound : ∀ x ∈ A, x ≤ N) : A.card ≤ 2 * p := by
  let U := A.image fun x => x / p
  have hcard : U.card = A.card := by
    apply card_image_iff.mpr
    intro x hx y hy heq
    calc
      x = p * (x / p) := (Nat.mul_div_cancel' (hdiv x hx)).symm
      _ = p * (y / p) := congrArg (fun n => p * n) heq
      _ = y := Nat.mul_div_cancel' (hdiv y hy)
  have hU : IsSidon (U : Set ℕ) := by
    intro a ha b hb c hc d hd heq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    have hmul := congrArg (fun n => p * n) heq
    simp only [Nat.mul_add, Nat.mul_div_cancel' (hdiv x hx),
      Nat.mul_div_cancel' (hdiv y hy), Nat.mul_div_cancel' (hdiv z hz),
      Nat.mul_div_cancel' (hdiv w hw)] at hmul
    rcases hA x hx y hy z hz w hw hmul with h | h
    · exact Or.inl ⟨congrArg (fun n => n / p) h.1, congrArg (fun n => n / p) h.2⟩
    · exact Or.inr ⟨congrArg (fun n => n / p) h.1, congrArg (fun n => n / p) h.2⟩
  have hUbound : ∀ q ∈ U, 0 ≤ q ∧ q ≤ 0 + p ^ 2 := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    refine ⟨Nat.zero_le _, ?_⟩
    simpa only [zero_add] using (Nat.div_le_div_right (hbound x hx)).trans hN
  have hc := sidon_interval_count hU hUbound
  rw [← hcard]
  by_contra! hgt
  have hlow : 2 * p + 1 ≤ U.card := hgt
  have hprod : (2 * p + 1) * (2 * p) ≤ U.card * (U.card - 1) :=
    Nat.mul_le_mul hlow (by omega)
  rw [Nat.mul_sub_left_distrib, mul_one] at hprod
  nlinarith

/-- Every Sidon seed in the finite host has a maximal Sidon completion. -/
private theorem exists_maximal_completion {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Icc 1 N) (hs : IsSidon (S : Set ℕ)) :
    ∃ A : Finset ℕ, S ⊆ A ∧ Set.IsMaximalSidonSetIn (A : Set ℕ) N := by
  classical
  let candidates := (Icc 1 N).powerset.filter fun A : Finset ℕ =>
    S ⊆ A ∧ IsSidon (A : Set ℕ)
  have hmem : S ∈ candidates := by simp [candidates, hS, hs]
  obtain ⟨A, hA, hmax⟩ := candidates.exists_max_image card ⟨S, hmem⟩
  have hparts : A ⊆ Icc 1 N ∧ S ⊆ A ∧ IsSidon (A : Set ℕ) := by
    simpa [candidates] using hA
  refine ⟨A, hparts.2.1, ?_, hparts.2.2, ?_⟩
  · intro x hx
    exact mem_Icc.mp (hparts.1 hx)
  · intro x hx hxA hinsert
    have hxA' : x ∉ A := hxA
    have hcand : insert x A ∈ candidates := by
      simp only [candidates, mem_filter, mem_powerset]
      refine ⟨insert_subset (mem_Icc.mpr hx) hparts.1,
        hparts.2.1.trans (subset_insert x A), ?_⟩
      simpa only [coe_insert, Set.insert_eq, Set.union_comm] using hinsert
    have hcard := hmax (insert x A) hcand
    simp [card_insert_of_notMem hxA'] at hcard

/-- A completion only adds unblocked points; three exception bounds control its size. -/
private theorem exists_maximal_completion_with_exception_bounds
    {N b₁ b₂ b₃ : ℕ} {S E₁ E₂ E₃ : Finset ℕ}
    (hS : S ⊆ Icc 1 N) (hs : IsSidon (S : Set ℕ))
    (hblocked : ∀ x ∈ Icc 1 N, x ∉ S → x ∉ E₁ → x ∉ E₂ → x ∉ E₃ →
      ¬ IsSidon ((S : Set ℕ) ∪ {x}))
    (h₁ : ∀ T : Finset ℕ, T ⊆ E₁ → IsSidon (T : Set ℕ) → T.card ≤ b₁)
    (h₂ : ∀ T : Finset ℕ, T ⊆ E₂ → IsSidon (T : Set ℕ) → T.card ≤ b₂)
    (h₃ : ∀ T : Finset ℕ, T ⊆ E₃ → IsSidon (T : Set ℕ) → T.card ≤ b₃) :
    ∃ A : Finset ℕ, S ⊆ A ∧ Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧
      A.card ≤ S.card + b₁ + b₂ + b₃ := by
  obtain ⟨A, hSA, hA⟩ := exists_maximal_completion hS hs
  have hcover : ∀ x ∈ A, x ∈ S ∨ x ∈ E₁ ∨ x ∈ E₂ ∨ x ∈ E₃ := by
    intro x hx
    by_contra! h
    apply hblocked x (mem_Icc.mpr (hA.1 hx)) h.1 h.2.1 h.2.2.1 h.2.2.2
    apply Set.IsSidon.subset hA.2.1
    intro y hy
    rcases hy with hy | hy
    · exact hSA hy
    · have hxy : y = x := Set.mem_singleton_iff.mp hy
      simpa [hxy] using hx
  have hsub : A ⊆ S ∪ (A ∩ E₁) ∪ (A ∩ E₂) ∪ (A ∩ E₃) := by
    intro x hx
    rcases hcover x hx with h | h | h | h <;> simp [hx, h]
  have hb₁ : (A ∩ E₁).card ≤ b₁ :=
    h₁ _ inter_subset_right (Set.IsSidon.subset hA.2.1 (by intro x hx; exact (mem_inter.mp hx).1))
  have hb₂ : (A ∩ E₂).card ≤ b₂ :=
    h₂ _ inter_subset_right (Set.IsSidon.subset hA.2.1 (by intro x hx; exact (mem_inter.mp hx).1))
  have hb₃ : (A ∩ E₃).card ≤ b₃ :=
    h₃ _ inter_subset_right (Set.IsSidon.subset hA.2.1 (by intro x hx; exact (mem_inter.mp hx).1))
  have hc := card_le_card hsub
  have hu₁ := card_union_le S (A ∩ E₁)
  have hu₂ := card_union_le (S ∪ (A ∩ E₁)) (A ∩ E₂)
  have hu₃ := card_union_le (S ∪ (A ∩ E₁) ∪ (A ∩ E₂)) (A ∩ E₃)
  exact ⟨A, hSA, hA, by omega⟩

/-- The manuscript's two short boundary intervals and one residue class cost `12 p` marks. -/
private theorem maximal_completion_card_le_fourteen_mul
    {N p u₁ u₂ L₁ L₂ : ℕ} {S : Finset ℕ}
    (hp : 1 ≤ p) (hN : N / p ≤ p ^ 2)
    (hL₁ : L₁ ≤ 10 * p ^ 2) (hL₂ : L₂ ≤ 10 * p ^ 2)
    (hS : S ⊆ Icc 1 N) (hs : IsSidon (S : Set ℕ)) (hcard : S.card ≤ 2 * p)
    (hblocked : ∀ x ∈ Icc 1 N, x ∉ S →
      x ∉ Icc u₁ (u₁ + L₁) → x ∉ Icc u₂ (u₂ + L₂) → ¬ p ∣ x →
      ¬ IsSidon ((S : Set ℕ) ∪ {x})) :
    ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧ A.card ≤ 14 * p := by
  let E₃ := (Icc 1 N).filter fun x => p ∣ x
  have h₁ : ∀ T : Finset ℕ, T ⊆ Icc u₁ (u₁ + L₁) →
      IsSidon (T : Set ℕ) → T.card ≤ 5 * p := by
    intro T hT hsid
    exact sidon_interval_count_five_mul hp hL₁ hsid fun x hx => mem_Icc.mp (hT hx)
  have h₂ : ∀ T : Finset ℕ, T ⊆ Icc u₂ (u₂ + L₂) →
      IsSidon (T : Set ℕ) → T.card ≤ 5 * p := by
    intro T hT hsid
    exact sidon_interval_count_five_mul hp hL₂ hsid fun x hx => mem_Icc.mp (hT hx)
  have h₃ : ∀ T : Finset ℕ, T ⊆ E₃ → IsSidon (T : Set ℕ) → T.card ≤ 2 * p := by
    intro T hT hsid
    apply sidon_multiples_count hp hN hsid
    · intro x hx
      exact (mem_filter.mp (hT hx)).2
    · intro x hx
      exact (mem_Icc.mp (mem_filter.mp (hT hx)).1).2
  have hb : ∀ x ∈ Icc 1 N, x ∉ S → x ∉ Icc u₁ (u₁ + L₁) →
      x ∉ Icc u₂ (u₂ + L₂) → x ∉ E₃ → ¬ IsSidon ((S : Set ℕ) ∪ {x}) := by
    intro x hx hxS hx₁ hx₂ hx₃
    apply hblocked x hx hxS hx₁ hx₂
    intro hdiv
    exact hx₃ (mem_filter.mpr ⟨hx, hdiv⟩)
  obtain ⟨A, _, hA, hbound⟩ :=
    exists_maximal_completion_with_exception_bounds hS hs hb h₁ h₂ h₃
  exact ⟨A, hA, by omega⟩

/-- A maximal set gives an upper bound on the challenge's minimum cardinality. -/
private theorem minMaximalSidonSet_le {N : ℕ} {A : Finset ℕ}
    (hA : Set.IsMaximalSidonSetIn (A : Set ℕ) N) :
    Erdos156.minMaximalSidonSet N ≤ A.card := by
  classical
  apply Nat.sInf_le
  change A.card ∈ ((Icc 1 N).powerset.filter fun B : Finset ℕ =>
    Set.IsMaximalSidonSetIn (B : Set ℕ) N).image card
  apply mem_image.mpr
  refine ⟨A, mem_filter.mpr ⟨mem_powerset.mpr ?_, hA⟩, rfl⟩
  intro x hx
  exact mem_Icc.mpr (hA.1 hx)

/-- The minimum in the problem statement is attained by a maximal Sidon set. -/
private theorem minMaximalSidonSet_attained (N : ℕ) :
    ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧
      A.card = Erdos156.minMaximalSidonSet N := by
  classical
  obtain ⟨S, _, hS⟩ := exists_maximal_completion (N := N) (S := ∅)
    (empty_subset _) (by simp [IsSidon])
  let candidates := (Icc 1 N).powerset.filter fun A : Finset ℕ =>
    Set.IsMaximalSidonSetIn (A : Set ℕ) N
  have hmem : S ∈ candidates := by
    simp only [candidates, mem_filter, mem_powerset]
    exact ⟨fun x hx => mem_Icc.mpr (hS.1 hx), hS⟩
  have hne : ((candidates.image card : Finset ℕ) : Set ℕ).Nonempty :=
    ⟨S.card, mem_image.mpr ⟨S, hmem, rfl⟩⟩
  obtain ⟨A, hA, heq⟩ := mem_image.mp (Nat.sInf_mem hne)
  exact ⟨A, (mem_filter.mp hA).2, heq⟩

/-- Exact reformulation of the challenge as the manuscript's construction goal. -/
private theorem target_iff_small_maximal_sets :
    (((fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[Filter.atTop] (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ)))) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ,
        Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧
        (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 / 3 : ℝ) := by
  rw [Asymptotics.isBigO_iff']
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, h.mono fun N hN => ?_⟩
    obtain ⟨A, hA, heq⟩ := minMaximalSidonSet_attained N
    refine ⟨A, hA, ?_⟩
    simpa [heq, Real.norm_eq_abs, abs_of_nonneg, Real.rpow_nonneg] using hN
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, h.mono fun N hN => ?_⟩
    obtain ⟨A, hA, hbound⟩ := hN
    have hmin : (Erdos156.minMaximalSidonSet N : ℝ) ≤ A.card := by
      exact_mod_cast minMaximalSidonSet_le hA
    simpa [Real.norm_eq_abs, abs_of_nonneg, Real.rpow_nonneg] using hmin.trans hbound

private def parameterSigma (d t : ℕ) : ℕ := if t < d then 1 else 0

private def parameterEpsilon (p H t : ℕ) : ℕ := if t ^ 2 % p < H then 1 else 0

private def parameterPartner (p d t : ℕ) : ℕ := if t < d then t + p - d else t - d

/-- The winding choices are exactly the two comparisons used in the phase count. -/
private theorem quadratic_difference_canonical {p d H t : ℕ}
    (hp : 0 < p) (hd : d < p) (hH0 : 0 < H) (hH : H < p) (ht : t < p)
    (heq : 2 * (d : ZMod p) * t = H + (d : ZMod p) ^ 2) :
    parameterPartner p d t < p ∧
      (quadraticMark p t : ℤ) - quadraticMark p (parameterPartner p d t) =
        d - (p : ℤ) * parameterSigma d t + 2 * p * H -
          2 * (p : ℤ) ^ 2 * parameterEpsilon p H t := by
  let u := parameterPartner p d t
  have hu : u < p := by dsimp [u, parameterPartner]; split_ifs <;> omega
  have hs : u + d = t + p * parameterSigma d t := by
    dsimp [u, parameterPartner, parameterSigma]
    split_ifs <;> simp <;> omega
  have hsub : (t : ℤ) - u = d - (p : ℤ) * parameterSigma d t := by
    have hz : (u : ℤ) + d = t + (p : ℤ) * parameterSigma d t := by exact_mod_cast hs
    omega
  have huf : (u : ZMod p) = (t : ZMod p) - d := by
    apply eq_sub_of_add_eq
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) hs
  have hq : (t : ZMod p) ^ 2 - (u : ZMod p) ^ 2 = H := by
    rw [huf]
    linear_combination heq
  have hdiv : (p : ℤ) ∣ ((t ^ 2 % p : ℕ) : ℤ) - (u ^ 2 % p : ℕ) - H := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    simpa using sub_eq_zero.mpr hq
  obtain ⟨z, hz⟩ := hdiv
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have htq0 : (0 : ℤ) ≤ (t ^ 2 % p : ℕ) := Nat.cast_nonneg _
  have huq0 : (0 : ℤ) ≤ (u ^ 2 % p : ℕ) := Nat.cast_nonneg _
  have htq : ((t ^ 2 % p : ℕ) : ℤ) < p := by exact_mod_cast Nat.mod_lt (t ^ 2) hp
  have huq : ((u ^ 2 % p : ℕ) : ℤ) < p := by exact_mod_cast Nat.mod_lt (u ^ 2) hp
  have hH0z : (0 : ℤ) < H := by exact_mod_cast hH0
  have hHz : (H : ℤ) < p := by exact_mod_cast hH
  have hzlo : -1 ≤ z := by
    by_contra! h
    have : z ≤ -2 := by omega
    nlinarith
  have hzhi : z ≤ 0 := by
    by_contra! h
    have : 1 ≤ z := h
    nlinarith
  refine ⟨hu, ?_⟩
  change (quadraticMark p t : ℤ) - quadraticMark p u = _
  by_cases hsmall : t ^ 2 % p < H
  · have heps : parameterEpsilon p H t = 1 := by simp [parameterEpsilon, hsmall]
    have hz' : z = -1 := by
      have hsmallz : ((t ^ 2 % p : ℕ) : ℤ) < H := by exact_mod_cast hsmall
      have : z = -1 ∨ z = 0 := by omega
      rcases this with h | h
      · exact h
      · rw [h] at hz
        nlinarith
    rw [heps]
    simp only [quadraticMark, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one]
    rw [hz'] at hz
    nlinarith
  · have heps : parameterEpsilon p H t = 0 := by simp [parameterEpsilon, hsmall]
    have hz' : z = 0 := by
      have hsmallz : (H : ℤ) ≤ (t ^ 2 % p : ℕ) := by exact_mod_cast Nat.le_of_not_lt hsmall
      have : z = -1 ∨ z = 0 := by omega
      rcases this with h | h
      · rw [h] at hz
        nlinarith
      · exact h
    rw [heps]
    simp only [quadraticMark, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, mul_zero,
      sub_zero]
    rw [hz'] at hz
    nlinarith

private noncomputable def residueReal {p : ℕ} (z : ZMod p) : ℝ := (z.val : ℝ) / p

private theorem residueReal_nonneg {p : ℕ} (z : ZMod p) : 0 ≤ residueReal z := by
  unfold residueReal
  positivity

private theorem residueReal_lt_one {p : ℕ} (hp : 0 < p) (z : ZMod p) : residueReal z < 1 := by
  let : NeZero p := ⟨by omega⟩
  rw [residueReal, div_lt_one (by exact_mod_cast hp)]
  exact_mod_cast ZMod.val_lt z

private theorem fract_int_div_eq_residueReal {p : ℕ} (hp : 0 < p) (z : ℤ) :
    Int.fract ((z : ℝ) / p) = residueReal (z : ZMod p) := by
  let : NeZero p := ⟨by omega⟩
  rw [Int.fract_div_intCast_eq_div_intCast_mod, residueReal]
  congr 1
  exact_mod_cast (ZMod.val_intCast z).symm

private theorem fract_linear_phase {p : ℕ} (hp : 0 < p) (u r : ZMod p) (k : ℕ) :
    Int.fract (residueReal u - residueReal r * k) = residueReal (u - r * (k : ZMod p)) := by
  let : NeZero p := ⟨by omega⟩
  have h := fract_int_div_eq_residueReal hp ((u.val : ℤ) - r.val * k)
  convert h using 1
  · congr 1
    simp only [residueReal, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  · congr 1
    simp

private theorem fract_quadratic_phase {p : ℕ} (hp : 0 < p) (u r : ZMod p) (k : ℕ) :
    Int.fract (residueReal (u ^ 2) + residueReal (-2 * u * r) * k +
      residueReal (r ^ 2) * (k : ℝ) ^ 2) = residueReal ((u - r * (k : ZMod p)) ^ 2) := by
  let : NeZero p := ⟨by omega⟩
  let z : ℤ := ((u ^ 2).val : ℤ) + (-2 * u * r).val * k + (r ^ 2).val * (k : ℤ) ^ 2
  have h := fract_int_div_eq_residueReal hp z
  convert h using 1
  · congr 1
    simp only [z, residueReal, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    ring
  · congr 1
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      ZMod.natCast_zmod_val]
    ring

private abbrev PhaseVector := Fin 8 → ℝ

private abbrev PhaseBox := {v : PhaseVector // ∀ i, 0 ≤ v i ∧ v i ≤ 1}

private noncomputable def firstPhase (k : ℕ) : Module.Dual ℝ PhaseVector :=
  LinearMap.proj 0 - (k : ℝ) • LinearMap.proj 1

private noncomputable def secondPhase (k : ℕ) : Module.Dual ℝ PhaseVector :=
  LinearMap.proj 2 + (k : ℝ) • LinearMap.proj 3 + ((k : ℝ) ^ 2) • LinearMap.proj 4

private noncomputable def firstThreshold : Module.Dual ℝ PhaseVector := LinearMap.proj 5

private noncomputable def secondThreshold (k : ℕ) : Module.Dual ℝ PhaseVector :=
  LinearMap.proj 6 - (k : ℝ) • LinearMap.proj 7

private theorem firstPhase_apply (k : ℕ) (v : PhaseVector) :
    firstPhase k v = v 0 - (k : ℝ) * v 1 := rfl

private theorem secondPhase_apply (k : ℕ) (v : PhaseVector) :
    secondPhase k v = v 2 + (k : ℝ) * v 3 + (k : ℝ) ^ 2 * v 4 := rfl

private theorem firstThreshold_apply (v : PhaseVector) : firstThreshold v = v 5 := rfl

private theorem secondThreshold_apply (k : ℕ) (v : PhaseVector) :
    secondThreshold k v = v 6 - (k : ℝ) * v 7 := rfl

private noncomputable def phaseChoice (k : ℕ) (τ : Fin 2) (v : PhaseVector) : Fin 6 :=
  ⟨2 * (τ.val + if Int.fract (firstPhase k v) < firstThreshold v then 1 else 0) +
      if Int.fract (secondPhase k v) < secondThreshold k v then 1 else 0,
    by split_ifs <;> omega⟩

private noncomputable def phaseMatrix {m : ℕ} (k : Fin m → ℕ) (τ : Fin 2)
    (v : PhaseVector) : Fin m → Finset (Fin 6) := fun i => {phaseChoice (k i) τ v}

private noncomputable def phaseFamily {m : ℕ} (k : Fin m → ℕ) (τ : Fin 2) :
    Finset (Fin m → Finset (Fin 6)) := by
  classical
  exact univ.filter fun F => ∃ v : PhaseBox, phaseMatrix k τ v = F

private theorem phaseFamily_rows_nonempty {m : ℕ} (k : Fin m → ℕ) (τ : Fin 2)
    {F : Fin m → Finset (Fin 6)} (hF : F ∈ phaseFamily k τ) (i : Fin m) :
    (F i).Nonempty := by
  classical
  obtain ⟨v, rfl⟩ := (mem_filter.mp hF).2
  exact singleton_nonempty _

/-- The local quadratic choice matrices have a uniform polynomial phase bound. -/
private theorem phaseFamily_card_le {m K : ℕ} (k : Fin m → ℕ) (hk : ∀ i, k i ≤ K) (τ : Fin 2) :
    (phaseFamily k τ).card ≤
      (10 * (2 * (m * 2) * (2 * (1 + K + K ^ 2) + 1) + 1) ^ 9) ^ 2 := by
  classical
  let fs : (Fin m × Bool) → Module.Dual ℝ PhaseVector := fun i =>
    if i.2 then secondPhase (k i.1) else firstPhase (k i.1)
  let gs : (Fin m × Bool) → Module.Dual ℝ PhaseVector := fun i =>
    if i.2 then secondThreshold (k i.1) else firstThreshold
  have hbound : ∀ v : PhaseBox, ∀ i : Fin m × Bool,
      -((1 + K + K ^ 2 : ℕ) : ℝ) ≤ fs i v ∧ fs i v ≤ (1 + K + K ^ 2 : ℕ) := by
    intro v i
    obtain ⟨i, b⟩ := i
    have hk0 : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hkK : (k i : ℝ) ≤ K := by exact_mod_cast hk i
    have hksq : (k i : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith
    cases b
    · change -((1 + K + K ^ 2 : ℕ) : ℝ) ≤ v.val 0 - (k i : ℝ) * v.val 1 ∧
        v.val 0 - (k i : ℝ) * v.val 1 ≤ (1 + K + K ^ 2 : ℕ)
      have ht0 := v.property 0
      have ht1 := v.property 1
      have hm0 : 0 ≤ (k i : ℝ) * v.val 1 := mul_nonneg hk0 ht1.1
      have hm1 : (k i : ℝ) * v.val 1 ≤ k i := mul_le_of_le_one_right hk0 ht1.2
      push_cast
      constructor <;> nlinarith [sq_nonneg (K : ℝ)]
    · change -((1 + K + K ^ 2 : ℕ) : ℝ) ≤
        v.val 2 + (k i : ℝ) * v.val 3 + (k i : ℝ) ^ 2 * v.val 4 ∧
        v.val 2 + (k i : ℝ) * v.val 3 + (k i : ℝ) ^ 2 * v.val 4 ≤ (1 + K + K ^ 2 : ℕ)
      have ht2 := v.property 2
      have ht3 := v.property 3
      have ht4 := v.property 4
      have hm0 : 0 ≤ (k i : ℝ) * v.val 3 := mul_nonneg hk0 ht3.1
      have hm1 : (k i : ℝ) * v.val 3 ≤ k i := mul_le_of_le_one_right hk0 ht3.2
      have hq0 : 0 ≤ (k i : ℝ) ^ 2 * v.val 4 := mul_nonneg (sq_nonneg _) ht4.1
      have hq1 : (k i : ℝ) ^ 2 * v.val 4 ≤ (k i : ℝ) ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg _) ht4.2
      push_cast
      constructor <;> nlinarith
  have hdet : ∀ x y : PhaseBox,
      (∀ i : Fin m × Bool, (Int.fract (fs i x) < gs i x ↔ Int.fract (fs i y) < gs i y)) →
      phaseMatrix k τ x = phaseMatrix k τ y := by
    intro x y hxy
    funext i
    have hs : (Int.fract (firstPhase (k i) x) < firstThreshold x ↔
        Int.fract (firstPhase (k i) y) < firstThreshold y) := by
      simpa [fs, gs] using hxy (i, false)
    have he : (Int.fract (secondPhase (k i) x) < secondThreshold (k i) x ↔
        Int.fract (secondPhase (k i) y) < secondThreshold (k i) y) := by
      simpa [fs, gs] using hxy (i, true)
    have hc : phaseChoice (k i) τ x = phaseChoice (k i) τ y := by
      apply Fin.ext
      simp only [phaseChoice, hs, he]
    simp only [phaseMatrix, hc]
  have h := fractional_phase_card_le fs gs (fun _ => 0) (fun _ => 0)
    Subtype.val (fun v : PhaseBox => phaseMatrix k τ v) (phaseFamily k τ)
    (1 + K + K ^ 2) (by simpa only [zero_add] using hbound)
    (by intro F hF; exact (mem_filter.mp hF).2) (by simpa only [zero_add] using hdet)
  simpa only [Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, show 8 + 2 = 10 from rfl, show 8 + 1 = 9 from rfl] using h

private noncomputable def phaseFamilyAll {m : ℕ} (k : Fin m → ℕ) :
    Finset (Fin m → Finset (Fin 6)) := by
  classical
  exact univ.biUnion (phaseFamily k)

private theorem phaseFamilyAll_card_le {m K : ℕ} (k : Fin m → ℕ) (hk : ∀ i, k i ≤ K) :
    (phaseFamilyAll k).card ≤
      2 * (10 * (2 * (m * 2) * (2 * (1 + K + K ^ 2) + 1) + 1) ^ 9) ^ 2 := by
  classical
  exact (card_biUnion_le_card_mul univ (phaseFamily k) _
    (fun τ _ => phaseFamily_card_le k hk τ)).trans_eq (by simp)

private def rulerIndex (m : ℕ) (i : Fin m) : ℕ := 4 * (i.val + 2 * m * i.val ^ 2)

private theorem rulerIndex_le {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : rulerIndex m i ≤ 12 * m ^ 3 := by
  have hi : i.val ≤ m := Nat.le_of_lt i.isLt
  have hm3 : m ≤ m ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hm (show 1 ≤ 3 by decide)
  calc
    rulerIndex m i ≤ 4 * (m ^ 3 + 2 * m * m ^ 2) := by
      unfold rulerIndex
      gcongr
      · exact hi.trans hm3
    _ = 12 * m ^ 3 := by ring

private theorem phaseFamilyAll_card_polynomial {m : ℕ} (hm : 1 ≤ m) :
    (phaseFamilyAll (rulerIndex m)).card ≤ (200 * 2048 ^ 18) * m ^ 126 := by
  let B := 1 + 12 * m ^ 3 + (12 * m ^ 3) ^ 2
  let q := 2 * (m * 2) * (2 * B + 1) + 1
  have hm6 : 1 ≤ m ^ 6 := by simpa using Nat.pow_le_pow_left hm 6
  have hm7 : 1 ≤ m ^ 7 := by simpa using Nat.pow_le_pow_left hm 7
  have hm36 : m ^ 3 ≤ m ^ 6 := Nat.pow_le_pow_right hm (by decide)
  have hB : B ≤ 169 * m ^ 6 := by dsimp [B]; nlinarith
  have hB' : 2 * B + 1 ≤ 339 * m ^ 6 := by omega
  have hq : q ≤ 2048 * m ^ 7 := by
    calc
      q = 4 * m * (2 * B + 1) + 1 := by dsimp [q]; ring
      _ ≤ 4 * m * (339 * m ^ 6) + m ^ 7 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hB') hm7
      _ = 1357 * m ^ 7 := by ring
      _ ≤ 2048 * m ^ 7 := Nat.mul_le_mul_right _ (by decide)
  have hc : (phaseFamilyAll (rulerIndex m)).card ≤ 2 * (10 * q ^ 9) ^ 2 :=
    phaseFamilyAll_card_le _ (rulerIndex_le hm)
  have hid (n : ℕ) : 2 * (10 * n ^ 9) ^ 2 = 200 * n ^ 18 := by ring
  calc
    (phaseFamilyAll (rulerIndex m)).card ≤ 200 * q ^ 18 := by simpa only [hid] using hc
    _ ≤ 200 * (2048 * m ^ 7) ^ 18 := by gcongr
    _ = (200 * 2048 ^ 18) * m ^ 126 := by
      rw [mul_pow, ← pow_mul]
      ac_rfl

private noncomputable def rulerFamily (m : ℕ) : Finset (Fin m → Finset (Fin 6)) :=
  if m = 0 then ∅ else phaseFamilyAll (rulerIndex m)

private theorem exists_sparse_phase_word :
    ∃ m ≥ 1, ∃ w : Fin m → Fin 6, ∀ v : PhaseBox, ∀ τ : Fin 2,
      ∃ i, w i = phaseChoice (rulerIndex m i) τ v := by
  classical
  have hne : ∀ m, ∀ G ∈ rulerFamily m, ∀ i, (G i).Nonempty := by
    intro m G hG i
    by_cases hm : m = 0
    · simp [rulerFamily, hm] at hG
    · simp only [rulerFamily, hm, ite_false, phaseFamilyAll, mem_biUnion, mem_univ,
        true_and] at hG
      obtain ⟨τ, hτ⟩ := hG
      exact phaseFamily_rows_nonempty _ τ hτ i
  have hc : ∀ m, (rulerFamily m).card ≤ (200 * 2048 ^ 18) * m ^ 126 := by
    intro m
    by_cases hm : m = 0
    · simp [rulerFamily, hm]
    · simpa only [rulerFamily, hm, ite_false] using phaseFamilyAll_card_polynomial (by omega : 1 ≤ m)
  obtain ⟨m, hm, w, hw⟩ := exists_hitting_word_of_polynomial_bound (by decide : 1 < 6)
    rulerFamily hne hc 1
  refine ⟨m, hm, w, ?_⟩
  intro v τ
  have hmem : phaseMatrix (rulerIndex m) τ v ∈ rulerFamily m := by
    simp only [rulerFamily, show m ≠ 0 by omega, ite_false, phaseFamilyAll, mem_biUnion,
      mem_univ, true_and]
    refine ⟨τ, mem_filter.mpr ⟨mem_univ _, v, rfl⟩⟩
  obtain ⟨i, hi⟩ := hw _ hmem
  exact ⟨i, mem_singleton.mp hi⟩

private noncomputable def modularVector {p : ℕ} (u r : ZMod p) (d Y : ℕ) : PhaseVector :=
  ![residueReal u, residueReal r, residueReal (u ^ 2), residueReal (-2 * u * r),
    residueReal (r ^ 2), (d : ℝ) / p, (Y : ℝ) / p, 1 / (p : ℝ)]

private theorem modularVector_inBox {p : ℕ} (hp : 0 < p) (u r : ZMod p)
    {d Y : ℕ} (hd : d ≤ p) (hY : Y ≤ p) :
    ∀ i, 0 ≤ modularVector u r d Y i ∧ modularVector u r d Y i ≤ 1 := by
  have hnat (a : ℕ) (ha : a ≤ p) : 0 ≤ (a : ℝ) / p ∧ (a : ℝ) / p ≤ 1 := by
    constructor
    · positivity
    · apply (div_le_one (by exact_mod_cast hp : (0 : ℝ) < p)).mpr
      exact_mod_cast ha
  have hres (z : ZMod p) : 0 ≤ residueReal z ∧ residueReal z ≤ 1 :=
    ⟨residueReal_nonneg z, (residueReal_lt_one hp z).le⟩
  intro i
  fin_cases i
  · simpa [modularVector] using hres u
  · simpa [modularVector] using hres r
  · simpa [modularVector] using hres (u ^ 2)
  · simpa [modularVector] using hres (-2 * u * r)
  · simpa [modularVector] using hres (r ^ 2)
  · simpa [modularVector] using hnat d hd
  · simpa [modularVector] using hnat Y hY
  · simpa [modularVector] using hnat 1 (by omega)

private theorem residueReal_lt_div {p a : ℕ} (hp : 0 < p) (z : ZMod p) :
    residueReal z < (a : ℝ) / p ↔ z.val < a := by
  rw [residueReal, div_lt_div_iff_of_pos_right (by exact_mod_cast hp : (0 : ℝ) < p)]
  exact Nat.cast_lt

private theorem phaseChoice_modular {p : ℕ} (hp : 0 < p) (u r : ZMod p)
    (d Y k : ℕ) (hk : k ≤ Y) (τ : Fin 2) :
    (phaseChoice k τ (modularVector u r d Y)).val =
      2 * (τ.val + parameterSigma d (u - r * (k : ZMod p)).val) +
        parameterEpsilon p (Y - k) (u - r * (k : ZMod p)).val := by
  let : NeZero p := ⟨by omega⟩
  let t : ZMod p := u - r * (k : ZMod p)
  change (phaseChoice k τ (modularVector u r d Y)).val =
    2 * (τ.val + parameterSigma d t.val) + parameterEpsilon p (Y - k) t.val
  have hfirst : Int.fract (firstPhase k (modularVector u r d Y)) = residueReal t := by
    simpa [firstPhase_apply, modularVector, t, mul_comm] using fract_linear_phase hp u r k
  have hsecond : Int.fract (secondPhase k (modularVector u r d Y)) = residueReal (t ^ 2) := by
    simpa [secondPhase_apply, modularVector, t, mul_comm] using fract_quadratic_phase hp u r k
  have hthreshold : secondThreshold k (modularVector u r d Y) = ((Y - k : ℕ) : ℝ) / p := by
    change (Y : ℝ) / p - (k : ℝ) * (1 / (p : ℝ)) = ((Y - k : ℕ) : ℝ) / p
    rw [Nat.cast_sub hk]
    ring
  have hval : (t ^ 2).val = t.val ^ 2 % p := by
    calc
      (t ^ 2).val = (((t.val ^ 2 : ℕ) : ZMod p)).val := by congr 1; simp
      _ = _ := ZMod.val_natCast _ _
  have hs : (Int.fract (firstPhase k (modularVector u r d Y)) <
      firstThreshold (modularVector u r d Y)) ↔ t.val < d := by
    rw [hfirst]
    simpa [firstThreshold_apply, modularVector] using residueReal_lt_div hp (a := d) t
  have he : (Int.fract (secondPhase k (modularVector u r d Y)) <
      secondThreshold k (modularVector u r d Y)) ↔ t.val ^ 2 % p < Y - k := by
    rw [hsecond, hthreshold]
    exact (residueReal_lt_div hp (a := Y - k) (t ^ 2)).trans (by rw [hval])
  simp only [phaseChoice, hs, he, parameterSigma, parameterEpsilon]

/-- The normalized phase labels produce actual differences of the integer seed. -/
private theorem phaseChoice_covers {p d Y k : ℕ} (hp : 0 < p) (hd : d < p)
    (hY : Y < p) (hk : k < Y) (τ : Fin 2) (r : ZMod p)
    (hr : 2 * (d : ZMod p) * r = 1) (w : Fin 6)
    (hw : w = phaseChoice k τ (modularVector (r * ((Y : ZMod p) + (d : ZMod p) ^ 2)) r d Y)) :
    ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (d : ℤ) + p * τ.val + 2 * p * Y =
        a - b + (p : ℤ) * ((2 * k + w.val / 2 : ℕ) : ℤ) +
          ((w.val % 2 : ℕ) : ℤ) * (2 * (p : ℤ) ^ 2) := by
  let : NeZero p := ⟨by omega⟩
  let u : ZMod p := r * ((Y : ZMod p) + (d : ZMod p) ^ 2)
  let t : ZMod p := u - r * (k : ZMod p)
  have ht : t.val < p := ZMod.val_lt _
  have hH0 : 0 < Y - k := by omega
  have hHp : Y - k < p := by omega
  have hfield : 2 * (d : ZMod p) * t.val = ((Y - k : ℕ) : ZMod p) + (d : ZMod p) ^ 2 := by
    rw [ZMod.natCast_zmod_val, Nat.cast_sub (Nat.le_of_lt hk)]
    change 2 * (d : ZMod p) * (r * ((Y : ZMod p) + (d : ZMod p) ^ 2) - r * (k : ZMod p)) = _
    calc
      _ = (2 * (d : ZMod p) * r) * ((Y : ZMod p) - (k : ZMod p) + (d : ZMod p) ^ 2) := by ring
      _ = _ := by rw [hr]; ring
  have hcanon := quadratic_difference_canonical hp hd hH0 hHp ht hfield
  have hwval : w.val = 2 * (τ.val + parameterSigma d t.val) + parameterEpsilon p (Y - k) t.val := by
    rw [hw]
    exact phaseChoice_modular hp u r d Y k (Nat.le_of_lt hk) τ
  have hσ : parameterSigma d t.val ≤ 1 := by unfold parameterSigma; split_ifs <;> omega
  have hε : parameterEpsilon p (Y - k) t.val ≤ 1 := by
    unfold parameterEpsilon
    split_ifs <;> omega
  have hwdiv : w.val / 2 = τ.val + parameterSigma d t.val := by omega
  have hwmod : w.val % 2 = parameterEpsilon p (Y - k) t.val := by omega
  refine ⟨quadraticMark p t.val, mem_image.mpr ⟨t.val, mem_range.mpr ht, rfl⟩,
    quadraticMark p (parameterPartner p d t.val),
    mem_image.mpr ⟨_, mem_range.mpr hcanon.1, rfl⟩, ?_⟩
  rw [hwdiv, hwmod]
  have hid := hcanon.2
  rw [Nat.cast_sub (Nat.le_of_lt hk)] at hid
  push_cast
  nlinarith [hid]

private theorem natural_pair_of_sum_sq {i j k l : ℕ} (hs : i + j = k + l)
    (hq : i ^ 2 + j ^ 2 = k ^ 2 + l ^ 2) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hs' : (i : ℤ) + j = k + l := by exact_mod_cast hs
  have hq' : (i : ℤ) ^ 2 + (j : ℤ) ^ 2 = (k : ℤ) ^ 2 + (l : ℤ) ^ 2 := by exact_mod_cast hq
  have hp : (i : ℤ) * j = (k : ℤ) * l := by nlinarith
  have hf : ((i : ℤ) - k) * ((i : ℤ) - l) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h | h
  · left
    have := sub_eq_zero.mp h
    constructor <;> omega
  · right
    have := sub_eq_zero.mp h
    constructor <;> omega

private def rulerValue (m i : ℕ) : ℕ := i + 2 * m * i ^ 2

private theorem rulerValue_pair {m i j k l : ℕ} (hm : 0 < m)
    (hi : i < m) (hj : j < m) (hk : k < m) (hl : l < m)
    (h : rulerValue m i + rulerValue m j = rulerValue m k + rulerValue m l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hmpos : 0 < 2 * m := Nat.mul_pos (by decide) hm
  have hform : i + j + 2 * m * (i ^ 2 + j ^ 2) = k + l + 2 * m * (k ^ 2 + l ^ 2) := by
    unfold rulerValue at h
    nlinarith
  have hs : i + j = k + l := by
    have he := congrArg (fun n => n % (2 * m)) hform
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i + j < 2 * m),
      Nat.mod_eq_of_lt (by omega : k + l < 2 * m)] using he
  have hq : i ^ 2 + j ^ 2 = k ^ 2 + l ^ 2 := by nlinarith
  exact natural_pair_of_sum_sq hs hq

private def alphabetDelta {m : ℕ} (w : Fin m → Fin 6) (i : Fin m) : ℕ :=
  2 * rulerIndex m i + (w i).val / 2

private def alphabetEpsilon {m : ℕ} (w : Fin m → Fin 6) (i : Fin m) : ℕ := (w i).val % 2

private def alphabetMax (m : ℕ) : ℕ := 24 * m ^ 3 + 2

private theorem alphabetDelta_le {m : ℕ} (hm : 1 ≤ m) (w : Fin m → Fin 6) (i : Fin m) :
    alphabetDelta w i ≤ alphabetMax m := by
  have hk := rulerIndex_le hm i
  have hw := (w i).isLt
  unfold alphabetDelta alphabetMax
  omega

private theorem alphabetEpsilon_le {m : ℕ} (w : Fin m → Fin 6) (i : Fin m) :
    alphabetEpsilon w i ≤ 1 := by unfold alphabetEpsilon; omega

private theorem alphabetDelta_pair {m : ℕ} (hm : 1 ≤ m) (w : Fin m → Fin 6)
    (i j k l : Fin m) (h : alphabetDelta w i + alphabetDelta w j =
      alphabetDelta w k + alphabetDelta w l) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hform : 8 * (rulerValue m i.val + rulerValue m j.val) + ((w i).val / 2 + (w j).val / 2) =
      8 * (rulerValue m k.val + rulerValue m l.val) + ((w k).val / 2 + (w l).val / 2) := by
    calc
      _ = alphabetDelta w i + alphabetDelta w j := by
        unfold alphabetDelta rulerIndex rulerValue
        ring
      _ = alphabetDelta w k + alphabetDelta w l := h
      _ = _ := by unfold alphabetDelta rulerIndex rulerValue; ring
  have hsmall₁ : (w i).val / 2 + (w j).val / 2 < 8 := by
    have := (w i).isLt
    have := (w j).isLt
    omega
  have hsmall₂ : (w k).val / 2 + (w l).val / 2 < 8 := by
    have := (w k).isLt
    have := (w l).isLt
    omega
  have he := congrArg (fun n => n % 8) hform
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hsmall₁,
    Nat.mod_eq_of_lt hsmall₂] at he
  have hbase : rulerValue m i.val + rulerValue m j.val = rulerValue m k.val + rulerValue m l.val := by
    omega
  rcases rulerValue_pair (by omega) i.isLt j.isLt k.isLt l.isLt hbase with h | h
  · exact Or.inl ⟨Fin.ext h.1, Fin.ext h.2⟩
  · exact Or.inr ⟨Fin.ext h.1, Fin.ext h.2⟩

private theorem alphabetDelta_isSidon {m : ℕ} (hm : 1 ≤ m) (w : Fin m → Fin 6) :
    IsSidon ((univ.image (alphabetDelta w) : Finset ℕ) : Set ℕ) := by
  classical
  intro a ha b hb c hc d hd heq
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  obtain ⟨k, _, rfl⟩ := mem_image.mp hc
  obtain ⟨l, _, rfl⟩ := mem_image.mp hd
  rcases alphabetDelta_pair hm w i k j l heq with h | h
  · exact Or.inl ⟨congrArg (alphabetDelta w) h.1, congrArg (alphabetDelta w) h.2⟩
  · exact Or.inr ⟨congrArg (alphabetDelta w) h.1, congrArg (alphabetDelta w) h.2⟩

private theorem exists_inverse_twice {p d : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hd0 : 0 < d) (hdp : d < p) : ∃ r : ZMod p, 2 * (d : ZMod p) * r = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro heq
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp heq
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact hp.ne_one h
    · exact hodd h
  have hd : (d : ZMod p) ≠ 0 := by
    intro heq
    have hm := (ZMod.natCast_eq_natCast_iff' d 0 p).mp (by simpa using heq)
    simp only [Nat.mod_eq_of_lt hdp, Nat.zero_mod] at hm
    omega
  exact ⟨(2 * (d : ZMod p))⁻¹, mul_inv_cancel₀ (mul_ne_zero htwo hd)⟩

private theorem phase_word_covers_decomposed {m p d Y : ℕ} (k : Fin m → ℕ) (w : Fin m → Fin 6)
    (hw : ∀ v : PhaseBox, ∀ τ : Fin 2, ∃ i, w i = phaseChoice (k i) τ v)
    (hp : p.Prime) (hodd : p ≠ 2) (hd0 : 0 < d) (hdp : d < p)
    (hY : Y < p) (hk : ∀ i, k i < Y) (τ : Fin 2) :
    ∃ i, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (d : ℤ) + p * τ.val + 2 * p * Y =
        a - b + (p : ℤ) * ((2 * k i + (w i).val / 2 : ℕ) : ℤ) +
          (((w i).val % 2 : ℕ) : ℤ) * (2 * (p : ℤ) ^ 2) := by
  obtain ⟨r, hr⟩ := exists_inverse_twice hp hodd hd0 hdp
  let u : ZMod p := r * ((Y : ZMod p) + (d : ZMod p) ^ 2)
  let v : PhaseBox := ⟨modularVector u r d Y, modularVector_inBox hp.pos u r hdp.le hY.le⟩
  obtain ⟨i, hi⟩ := hw v τ
  refine ⟨i, ?_⟩
  exact phaseChoice_covers hp.pos hdp hY (hk i) τ r hr (w i) hi

private theorem sparse_word_covers {m : ℕ} (hm : 1 ≤ m) (w : Fin m → Fin 6)
    (hw : ∀ v : PhaseBox, ∀ τ : Fin 2, ∃ i, w i = phaseChoice (rulerIndex m i) τ v)
    {p y : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hlower : 2 * p * (alphabetMax m + 2) ≤ y)
    (hupper : y < 2 * p * (p - 1)) (hdiv : ¬ p ∣ y) :
    ∃ i, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (y : ℤ) = a - b + (p : ℤ) * alphabetDelta w i + alphabetEpsilon w i * (2 * (p : ℤ) ^ 2) := by
  let d := y % p
  let q := y / p
  let Y := q / 2
  let τ : Fin 2 := ⟨q % 2, Nat.mod_lt _ (by decide)⟩
  have hpd : 0 < 2 * p := Nat.mul_pos (by decide) hp.pos
  have hYeq : Y = y / (2 * p) := by
    dsimp [Y, q]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm p 2]
  have hYlow : alphabetMax m + 2 ≤ Y := by
    rw [hYeq]
    apply (Nat.le_div_iff_mul_le hpd).mpr
    nlinarith [hlower]
  have hY : Y < p := by
    rw [hYeq]
    have h : y / (2 * p) < p - 1 := (Nat.div_lt_iff_lt_mul hpd).mpr (by nlinarith [hupper])
    omega
  have hdp : d < p := Nat.mod_lt _ hp.pos
  have hd0 : 0 < d := by
    have hdne : d ≠ 0 := by
      intro hd
      exact hdiv (Nat.dvd_of_mod_eq_zero hd)
    omega
  have hk : ∀ i : Fin m, rulerIndex m i < Y := by
    intro i
    have hi := rulerIndex_le hm i
    unfold alphabetMax at hYlow
    omega
  have hy : y = d + p * τ.val + 2 * p * Y := by
    have hq : q = q % 2 + 2 * (q / 2) := (Nat.mod_add_div q 2).symm
    calc
      y = d + p * q := (Nat.mod_add_div y p).symm
      _ = d + p * (q % 2 + 2 * (q / 2)) := congrArg (fun n => d + p * n) hq
      _ = _ := by dsimp [τ, Y]; ring
  obtain ⟨i, a, ha, b, hb, hab⟩ :=
    phase_word_covers_decomposed (rulerIndex m) w hw hp hodd hd0 hdp hY hk τ
  refine ⟨i, a, ha, b, hb, ?_⟩
  have hyz : (y : ℤ) = (d : ℤ) + (p : ℤ) * τ.val + 2 * p * Y := by exact_mod_cast hy
  simpa only [alphabetDelta, alphabetEpsilon] using hyz.trans hab

/-- A fixed finite Sidon alphabet covers every required interior nonmultiple of every odd prime. -/
private theorem exists_fixed_translate_alphabet :
    ∃ m ≥ 1, ∃ w : Fin m → Fin 6,
      IsSidon ((univ.image (alphabetDelta w) : Finset ℕ) : Set ℕ) ∧
      (∀ i, alphabetDelta w i ≤ alphabetMax m ∧ alphabetEpsilon w i ≤ 1) ∧
      ∀ (p y : ℕ), p.Prime → p ≠ 2 →
        2 * p * (alphabetMax m + 2) ≤ y → y < 2 * p * (p - 1) → ¬ p ∣ y →
        ∃ i, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
          (y : ℤ) = a - b + (p : ℤ) * alphabetDelta w i + alphabetEpsilon w i * (2 * (p : ℤ) ^ 2) := by
  obtain ⟨m, hm, w, hw⟩ := exists_sparse_phase_word
  refine ⟨m, hm, w, alphabetDelta_isSidon hm w,
    fun i => ⟨alphabetDelta_le hm w i, alphabetEpsilon_le w i⟩, ?_⟩
  intro p y hp hodd hlo hhi hdiv
  exact sparse_word_covers hm w hw hp hodd hlo hhi hdiv

private abbrev FloorVector := Fin 3 → ℝ
private abbrev FloorBox := {v : FloorVector //
  (0 ≤ v 0 ∧ v 0 ≤ 1) ∧ (0 ≤ v 1 ∧ v 1 ≤ 2) ∧ (0 ≤ v 2 ∧ v 2 ≤ 1)}

private def floorCap (R : ℕ) : ℕ := (R + 1) ^ 2

private noncomputable def rulerPhase (j : ℕ) : Module.Dual ℝ FloorVector :=
  LinearMap.proj 0 + (j : ℝ) • LinearMap.proj 1 + ((j : ℝ) ^ 2) • LinearMap.proj 2

private theorem rulerPhase_apply (j : ℕ) (v : FloorVector) :
    rulerPhase j v = v 0 + (j : ℝ) * v 1 + (j : ℝ) ^ 2 * v 2 := rfl

private theorem rulerPhase_bounds {R : ℕ} (v : FloorBox) (j : Fin R) :
    0 ≤ rulerPhase j.val v ∧ rulerPhase j.val v ≤ floorCap R := by
  have h0 := v.property.1
  have h1 := v.property.2.1
  have h2 := v.property.2.2
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hjR : (j.val : ℝ) ≤ R := by exact_mod_cast j.isLt.le
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hjsq : (j.val : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith
  have hx0 : 0 ≤ (j.val : ℝ) * v.val 1 := mul_nonneg hj0 h1.1
  have hx1 : (j.val : ℝ) * v.val 1 ≤ (j.val : ℝ) * 2 :=
    mul_le_mul_of_nonneg_left h1.2 hj0
  have hy0 : 0 ≤ (j.val : ℝ) ^ 2 * v.val 2 := mul_nonneg (sq_nonneg _) h2.1
  have hy1 : (j.val : ℝ) ^ 2 * v.val 2 ≤ (j.val : ℝ) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) h2.2
  simp only [rulerPhase_apply, floorCap, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  constructor <;> nlinarith

private noncomputable def floorLabel (R : ℕ) (v : FloorBox) (j : Fin R) : Fin (floorCap R + 1) :=
  ⟨⌊rulerPhase j.val v⌋₊,
    Nat.lt_succ_of_le (Nat.floor_le_of_le (rulerPhase_bounds v j).2)⟩

private noncomputable def floorFamily (R : ℕ) : Finset (Fin R → Fin (floorCap R + 1)) := by
  classical
  exact univ.filter fun E => ∃ v : FloorBox, floorLabel R v = E

/-- The integer carry vectors of a quadratic ruler have polynomially many possibilities. -/
private theorem floorFamily_card_le (R : ℕ) :
    (floorFamily R).card ≤ (5 * (R * (2 * floorCap R + 1) + 1) ^ 4) ^ 2 := by
  classical
  let J := Fin R × ↥(Icc (-(floorCap R : ℤ)) (floorCap R))
  let f : J → Module.Dual ℝ FloorVector := fun i => rulerPhase i.1.val
  let c : J → ℝ := fun i => -(i.2 : ℤ)
  have hdet : ∀ x y : FloorBox, (∀ i : J,
      (0 < c i + f i x ↔ 0 < c i + f i y) ∧
      (c i + f i x < 0 ↔ c i + f i y < 0)) → floorLabel R x = floorLabel R y := by
    intro x y hxy
    funext j
    apply Fin.ext
    have hx := rulerPhase_bounds x j
    have hy := rulerPhase_bounds y j
    have hfloor : ⌊rulerPhase j.val x⌋ = ⌊rulerPhase j.val y⌋ := by
      apply floor_eq_of_integer_cuts
        (show -(floorCap R : ℝ) ≤ rulerPhase j.val x ∧ rulerPhase j.val x ≤ floorCap R by
          constructor <;> nlinarith)
        (show -(floorCap R : ℝ) ≤ rulerPhase j.val y ∧ rulerPhase j.val y ≤ floorCap R by
          constructor <;> nlinarith)
      intro k hk
      have h := (hxy (j, ⟨k, hk⟩)).2
      simpa only [c, f, neg_add_eq_sub] using h
    change ⌊rulerPhase j.val x⌋₊ = ⌊rulerPhase j.val y⌋₊
    rw [← Int.floor_toNat, ← Int.floor_toNat, hfloor]
  have hc := affine_sign_determined_card_le f c Subtype.val (floorLabel R)
    (floorFamily R) (by intro E hE; exact (mem_filter.mp hE).2) hdet
  have hcuts : Fintype.card ↥(Icc (-(floorCap R : ℤ)) (floorCap R)) = 2 * floorCap R + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  simpa only [J, Fintype.card_prod, Fintype.card_fin, hcuts, Module.finrank_fin_fun,
    show 3 + 2 = 5 from rfl, show 3 + 1 = 4 from rfl] using hc

private theorem floorFamily_card_polynomial {R : ℕ} (hR : 1 ≤ R) :
    (floorFamily R).card ≤ (25 * 10 ^ 8) * R ^ 24 := by
  have hR2 : 1 ≤ R ^ 2 := by simpa using Nat.pow_le_pow_left hR 2
  have hR3 : 1 ≤ R ^ 3 := by simpa using Nat.pow_le_pow_left hR 3
  have hcap : floorCap R ≤ 4 * R ^ 2 := by unfold floorCap; nlinarith
  have htwice : 2 * floorCap R + 1 ≤ 9 * R ^ 2 := by omega
  have hbase : R * (2 * floorCap R + 1) + 1 ≤ 10 * R ^ 3 := by
    calc
      R * (2 * floorCap R + 1) + 1 ≤ R * (9 * R ^ 2) + R ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ htwice) hR3
      _ = _ := by ring
  have hid (x : ℕ) : (5 * x ^ 4) ^ 2 = 25 * x ^ 8 := by ring
  calc
    (floorFamily R).card ≤ 25 * (R * (2 * floorCap R + 1) + 1) ^ 8 := by
      simpa only [hid] using floorFamily_card_le R
    _ ≤ 25 * (10 * R ^ 3) ^ 8 := by gcongr
    _ = (25 * 10 ^ 8) * R ^ 24 := by rw [mul_pow, ← pow_mul]; ac_rfl

private abbrev Feature := Fin 5 → ℤ
private abbrev CoeffVector := (Fin 5 → ℝ) × ((Fin 5 × Fin 5 → ℝ) × ((Fin 5 → ℝ) × ℝ))
private abbrev CoeffBox := {v : CoeffVector //
  (∀ i, 0 ≤ v.1 i ∧ v.1 i ≤ 1) ∧ (∀ i, 0 ≤ v.2.1 i ∧ v.2.1 i ≤ 1)}

private noncomputable def linearPhase (F : Feature) : Module.Dual ℝ CoeffVector where
  toFun v := ∑ i, (F i : ℝ) * v.1 i
  map_add' v w := by simp [mul_add, sum_add_distrib]
  map_smul' r v := by simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

private noncomputable def squarePhase (F : Feature) : Module.Dual ℝ CoeffVector where
  toFun v := ∑ ij : Fin 5 × Fin 5, (F ij.1 : ℝ) * (F ij.2 : ℝ) * v.2.1 ij
  map_add' v w := by simp [mul_add, sum_add_distrib]
  map_smul' r v := by simp [smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

private noncomputable def heightPhase (F : Feature) : Module.Dual ℝ CoeffVector where
  toFun v := ∑ i, (F i : ℝ) * v.2.2.1 i
  map_add' v w := by simp [mul_add, sum_add_distrib]
  map_smul' r v := by simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

private def residueThreshold : Module.Dual ℝ CoeffVector where
  toFun v := v.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem linearPhase_apply (F : Feature) (v : CoeffVector) :
    linearPhase F v = ∑ i, (F i : ℝ) * v.1 i := rfl

private theorem squarePhase_apply (F : Feature) (v : CoeffVector) :
    squarePhase F v = ∑ ij : Fin 5 × Fin 5, (F ij.1 : ℝ) * (F ij.2 : ℝ) * v.2.1 ij := rfl

private theorem heightPhase_apply (F : Feature) (v : CoeffVector) :
    heightPhase F v = ∑ i, (F i : ℝ) * v.2.2.1 i := rfl

private theorem residueThreshold_apply (v : CoeffVector) : residueThreshold v = v.2.2.2 := rfl

private theorem sum_product_abs_bound {ι : Type*} [Fintype ι] (a x : ι → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (ha : ∀ i, |a i| ≤ L) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    |∑ i, a i * x i| ≤ Fintype.card ι * L := by
  classical
  calc
    |∑ i, a i * x i| ≤ ∑ i, |a i * x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, L := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hx i).1]
      calc
        |a i| * x i ≤ L * x i := mul_le_mul_of_nonneg_right (ha i) (hx i).1
        _ ≤ L * 1 := mul_le_mul_of_nonneg_left (hx i).2 hL
        _ = L := mul_one _
    _ = Fintype.card ι * L := by simp

private theorem linearPhase_abs_le (F : Feature) {L : ℕ} (hF : ∀ i, |F i| ≤ L) (v : CoeffBox) :
    |linearPhase F v| ≤ 5 * (L : ℝ) := by
  simpa only [linearPhase_apply, Fintype.card_fin, Nat.cast_ofNat] using
    sum_product_abs_bound (fun i => (F i : ℝ)) v.val.1 (Nat.cast_nonneg L)
      (fun i => by exact_mod_cast hF i) v.property.1

private theorem squarePhase_abs_le (F : Feature) {L : ℕ} (hF : ∀ i, |F i| ≤ L) (v : CoeffBox) :
    |squarePhase F v| ≤ 25 * (L : ℝ) ^ 2 := by
  have hprod : ∀ ij : Fin 5 × Fin 5, |(F ij.1 : ℝ) * (F ij.2 : ℝ)| ≤ (L : ℝ) ^ 2 := by
    intro ij
    rw [abs_mul, pow_two]
    apply mul_le_mul
    · exact_mod_cast hF ij.1
    · exact_mod_cast hF ij.2
    · exact abs_nonneg _
    · exact Nat.cast_nonneg _
  simpa only [squarePhase_apply, Fintype.card_prod, Fintype.card_fin,
    Nat.reduceMul, Nat.cast_ofNat] using
      sum_product_abs_bound (fun ij => (F ij.1 : ℝ) * (F ij.2 : ℝ)) v.val.2.1
        (sq_nonneg (L : ℝ)) hprod v.property.2

private noncomputable def windowMatrix {R b : ℕ} (features : Fin R → Fin b → Feature)
    (sigma : Fin R → Fin b → Bool) (epsilon : Fin b → Bool) (v : CoeffVector) :
    Fin R → Finset (Fin b) := by
  classical
  exact fun j => univ.filter fun l =>
    ((Int.fract (linearPhase (features j l) v) < residueThreshold v) ↔ sigma j l = true) ∧
    ((Int.fract (squarePhase (features j l) v) < heightPhase (features j l) v) ↔ epsilon l = true)

private noncomputable def windowFamily {R b : ℕ} (features : Fin R → Fin b → Feature)
    (sigma : Fin R → Fin b → Bool) (epsilon : Fin b → Bool) :
    Finset (Fin R → Finset (Fin b)) := by
  classical
  exact univ.filter fun G => ∃ v : CoeffBox, windowMatrix features sigma epsilon v = G

/-- Fixed-dimensional feature phases give a uniform bound for all good-label matrices. -/
private theorem windowFamily_card_le {R b L : ℕ} (features : Fin R → Fin b → Feature)
    (hfeatures : ∀ j l i, |features j l i| ≤ L)
    (sigma : Fin R → Fin b → Bool) (epsilon : Fin b → Bool) :
    (windowFamily features sigma epsilon).card ≤
      (38 * (2 * (R * b * 2) * (2 * (25 * L ^ 2 + 5 * L) + 1) + 1) ^ 37) ^ 2 := by
  classical
  let fs : ((Fin R × Fin b) × Bool) → Module.Dual ℝ CoeffVector := fun i =>
    if i.2 then squarePhase (features i.1.1 i.1.2) else linearPhase (features i.1.1 i.1.2)
  let gs : ((Fin R × Fin b) × Bool) → Module.Dual ℝ CoeffVector := fun i =>
    if i.2 then heightPhase (features i.1.1 i.1.2) else residueThreshold
  have hbound : ∀ v : CoeffBox, ∀ i : (Fin R × Fin b) × Bool,
      -((25 * L ^ 2 + 5 * L : ℕ) : ℝ) ≤ fs i v ∧ fs i v ≤ (25 * L ^ 2 + 5 * L : ℕ) := by
    intro v i
    obtain ⟨⟨j, l⟩, c⟩ := i
    cases c
    · have h := abs_le.mp (linearPhase_abs_le _ (hfeatures j l) v)
      change -((25 * L ^ 2 + 5 * L : ℕ) : ℝ) ≤ linearPhase (features j l) v ∧
        linearPhase (features j l) v ≤ ((25 * L ^ 2 + 5 * L : ℕ) : ℝ)
      push_cast
      constructor <;> nlinarith [sq_nonneg (L : ℝ)]
    · have h := abs_le.mp (squarePhase_abs_le _ (hfeatures j l) v)
      change -((25 * L ^ 2 + 5 * L : ℕ) : ℝ) ≤ squarePhase (features j l) v ∧
        squarePhase (features j l) v ≤ ((25 * L ^ 2 + 5 * L : ℕ) : ℝ)
      push_cast
      constructor <;> nlinarith
  have hdet : ∀ x y : CoeffBox,
      (∀ i : (Fin R × Fin b) × Bool, (Int.fract (fs i x) < gs i x ↔ Int.fract (fs i y) < gs i y)) →
      windowMatrix features sigma epsilon x = windowMatrix features sigma epsilon y := by
    intro x y hxy
    funext j
    ext l
    have hl := hxy ((j, l), false)
    have hs := hxy ((j, l), true)
    simp only [fs, gs, Bool.false_eq_true, ite_false, ite_true] at hl hs
    simp only [windowMatrix, mem_filter, mem_univ, true_and, hl, hs]
  have h := fractional_phase_card_le fs gs (fun _ => 0) (fun _ => 0)
    Subtype.val (fun v : CoeffBox => windowMatrix features sigma epsilon v)
    (windowFamily features sigma epsilon) (25 * L ^ 2 + 5 * L)
    (by simpa only [zero_add] using hbound)
    (by intro G hG; exact (mem_filter.mp hG).2) (by simpa only [zero_add] using hdet)
  have hrank : Module.finrank ℝ CoeffVector = 36 := by
    simp [CoeffVector, Module.finrank_prod]
  simpa only [hrank, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    show 36 + 2 = 38 from rfl, show 36 + 1 = 37 from rfl] using h

private abbrev Parities := Fin 2 × Fin 2 × Fin 2

private def parityFlag (n : ℤ) : Bool := decide (n % 2 = 1)

private def sigmaFlag {R b : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (E : Fin R → Fin (floorCap R + 1)) (bits : Parities) (j : Fin R) (l : Fin b) : Bool :=
  parityFlag ((bits.1.val : ℤ) - bits.2.1.val * (j.val : ℤ) - (K : ℤ) * (j.val : ℤ) ^ 2 +
    bits.2.2.val * ((E j).val : ℤ) - delta l)

private def windowFeature {R b : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (E : Fin R → Fin (floorCap R + 1)) (bits : Parities) (j : Fin R) (l : Fin b) : Feature :=
  ![1, (j.val : ℤ), (j.val : ℤ) ^ 2, ((E j).val : ℤ),
    (delta l : ℤ) - if sigmaFlag K delta E bits j l then 1 else 0]

private theorem windowFeature_bound {R b M : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (hd : ∀ l, delta l ≤ M) (E : Fin R → Fin (floorCap R + 1)) (bits : Parities)
    (j : Fin R) (l : Fin b) (i : Fin 5) :
    |windowFeature K delta E bits j l i| ≤ (floorCap R + M + 2 : ℕ) := by
  have hcap : R ^ 2 ≤ floorCap R := Nat.pow_le_pow_left (Nat.le_succ R) 2
  have hcap1 : 1 ≤ floorCap R := by
    simpa only [one_pow, floorCap] using Nat.pow_le_pow_left (show 1 ≤ R + 1 by omega) 2
  have hj : j.val ≤ R := j.isLt.le
  have hjsq : j.val ^ 2 ≤ floorCap R := (Nat.pow_le_pow_left hj 2).trans hcap
  have hjcap : j.val ≤ floorCap R := by
    have hR : R + 1 ≤ (R + 1) ^ 2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < R + 1 by omega) (show 1 ≤ 2 by decide)
    exact hj.trans ((Nat.le_succ R).trans hR)
  have hE : (E j).val ≤ floorCap R := Nat.le_of_lt_succ (E j).isLt
  have hdelta := hd l
  fin_cases i
  · change |(1 : ℤ)| ≤ (floorCap R + M + 2 : ℕ)
    norm_num
    omega
  · change |(j.val : ℤ)| ≤ (floorCap R + M + 2 : ℕ)
    simpa using (show (j.val : ℤ) ≤ (floorCap R + M + 2 : ℕ) by omega)
  · change |(j.val : ℤ) ^ 2| ≤ (floorCap R + M + 2 : ℕ)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact_mod_cast (show j.val ^ 2 ≤ floorCap R + M + 2 by omega)
  · change |((E j).val : ℤ)| ≤ (floorCap R + M + 2 : ℕ)
    simpa using (show ((E j).val : ℤ) ≤ (floorCap R + M + 2 : ℕ) by omega)
  · change |(delta l : ℤ) - if sigmaFlag K delta E bits j l then 1 else 0| ≤ (floorCap R + M + 2 : ℕ)
    split_ifs
    · apply abs_le.mpr
      constructor <;> omega
    · apply abs_le.mpr
      constructor <;> omega

private def windowCountBound (R b L : ℕ) : ℕ :=
  (38 * (2 * (R * b * 2) * (2 * (25 * L ^ 2 + 5 * L) + 1) + 1) ^ 37) ^ 2

private noncomputable def parityFamily {R b : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (epsilon : Fin b → Bool) (E : Fin R → Fin (floorCap R + 1)) :
    Finset (Fin R → Finset (Fin b)) := by
  classical
  exact univ.biUnion fun bits : Parities =>
    windowFamily (windowFeature K delta E bits) (sigmaFlag K delta E bits) epsilon

private theorem parityFamily_card_le {R b M : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (hd : ∀ l, delta l ≤ M) (epsilon : Fin b → Bool) (E : Fin R → Fin (floorCap R + 1)) :
    (parityFamily K delta epsilon E).card ≤ 8 * windowCountBound R b (floorCap R + M + 2) := by
  classical
  apply (card_biUnion_le_card_mul univ _ _ (fun bits _ =>
    windowFamily_card_le _ (windowFeature_bound K delta hd E bits) _ _)).trans_eq
  simp [Parities, windowCountBound]

private noncomputable def allWindowFamily {b : ℕ} (K : ℕ) (delta : Fin b → ℕ) (epsilon : Fin b → Bool)
    (R : ℕ) : Finset (Fin R → Finset (Fin b)) := by
  classical
  exact (floorFamily R).biUnion (parityFamily K delta epsilon)

private theorem allWindowFamily_card_le {R b M : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (hd : ∀ l, delta l ≤ M) (epsilon : Fin b → Bool) :
    (allWindowFamily K delta epsilon R).card ≤
      (floorFamily R).card * (8 * windowCountBound R b (floorCap R + M + 2)) := by
  classical
  exact card_biUnion_le_card_mul _ _ _ (fun E _ => parityFamily_card_le K delta hd epsilon E)

private def planeScale (b C : ℕ) : ℕ := 4 * b * (2 * (25 * C ^ 2 + 5 * C) + 1) + 1

private theorem windowCountBound_polynomial {R b L C : ℕ} (hR : 1 ≤ R) (hL : L ≤ C * R ^ 2) :
    windowCountBound R b L ≤ (1444 * planeScale b C ^ 74) * R ^ 370 := by
  have hR4 : 1 ≤ R ^ 4 := by simpa using Nat.pow_le_pow_left hR 4
  have hR5 : 1 ≤ R ^ 5 := by simpa using Nat.pow_le_pow_left hR 5
  have hR24 : R ^ 2 ≤ R ^ 4 := Nat.pow_le_pow_right hR (by decide)
  have hL4 : L ≤ C * R ^ 4 := hL.trans (Nat.mul_le_mul_left _ hR24)
  have hL2 : L ^ 2 ≤ C ^ 2 * R ^ 4 := by
    calc
      L ^ 2 ≤ (C * R ^ 2) ^ 2 := Nat.pow_le_pow_left hL 2
      _ = _ := by rw [mul_pow, ← pow_mul]
  let B := 25 * L ^ 2 + 5 * L
  let F := 25 * C ^ 2 + 5 * C
  have hB : B ≤ F * R ^ 4 := by
    calc
      B ≤ 25 * (C ^ 2 * R ^ 4) + 5 * (C * R ^ 4) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hL2) (Nat.mul_le_mul_left _ hL4)
      _ = _ := by dsimp [F]; ring
  have hB' : 2 * B + 1 ≤ (2 * F + 1) * R ^ 4 := by
    calc
      2 * B + 1 ≤ 2 * (F * R ^ 4) + R ^ 4 := Nat.add_le_add (Nat.mul_le_mul_left _ hB) hR4
      _ = _ := by ring
  let q := 2 * (R * b * 2) * (2 * B + 1) + 1
  have hq : q ≤ planeScale b C * R ^ 5 := by
    calc
      q = (4 * R * b) * (2 * B + 1) + 1 := by dsimp [q]; ring
      _ ≤ (4 * R * b) * ((2 * F + 1) * R ^ 4) + R ^ 5 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hB') hR5
      _ = _ := by dsimp [planeScale, F]; ring
  have hid (x : ℕ) : (38 * x ^ 37) ^ 2 = 1444 * x ^ 74 := by ring
  calc
    windowCountBound R b L = 1444 * q ^ 74 := hid q
    _ ≤ 1444 * (planeScale b C * R ^ 5) ^ 74 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 74)
    _ = (1444 * planeScale b C ^ 74) * R ^ 370 := by
      calc
        1444 * (planeScale b C * R ^ 5) ^ 74 =
            1444 * (planeScale b C ^ 74 * (R ^ 5) ^ 74) :=
          congrArg (fun n : ℕ => 1444 * n) (mul_pow _ _ _)
        _ = (1444 * planeScale b C ^ 74) * (R ^ 5) ^ 74 :=
          (mul_assoc _ _ _).symm
        _ = (1444 * planeScale b C ^ 74) * R ^ 370 :=
          congrArg (fun n : ℕ => (1444 * planeScale b C ^ 74) * n)
            (pow_mul R 5 74).symm

private def windowPolyConst (b M : ℕ) : ℕ := (25 * 10 ^ 8) * 8 * (1444 * planeScale b (M + 6) ^ 74)

private theorem allWindowFamily_card_polynomial {R b M : ℕ} (hR : 1 ≤ R) (K : ℕ)
    (delta : Fin b → ℕ) (hd : ∀ l, delta l ≤ M) (epsilon : Fin b → Bool) :
    (allWindowFamily K delta epsilon R).card ≤ windowPolyConst b M * R ^ 394 := by
  have hR2 : 1 ≤ R ^ 2 := by simpa using Nat.pow_le_pow_left hR 2
  have hcap : floorCap R ≤ 4 * R ^ 2 := by unfold floorCap; nlinarith
  have hsmall : M + 2 ≤ (M + 2) * R ^ 2 := by
    simpa only [mul_one] using Nat.mul_le_mul_left (M + 2) hR2
  have hL : floorCap R + M + 2 ≤ (M + 6) * R ^ 2 := by
    calc
      floorCap R + M + 2 = floorCap R + (M + 2) := by omega
      _ ≤ 4 * R ^ 2 + (M + 2) * R ^ 2 := Nat.add_le_add hcap hsmall
      _ = _ := by ring
  have hwindow := windowCountBound_polynomial (b := b) hR hL
  calc
    (allWindowFamily K delta epsilon R).card ≤
        (floorFamily R).card * (8 * windowCountBound R b (floorCap R + M + 2)) :=
      allWindowFamily_card_le K delta hd epsilon
    _ ≤ ((25 * 10 ^ 8) * R ^ 24) *
        (8 * ((1444 * planeScale b (M + 6) ^ 74) * R ^ 370)) :=
      Nat.mul_le_mul (floorFamily_card_polynomial hR) (Nat.mul_le_mul_left _ hwindow)
    _ = windowPolyConst b M * (R ^ 24 * R ^ 370) := by
      have hmul (a x y z : ℕ) : (a * x) * (8 * (y * z)) = (a * 8 * y) * (x * z) := by ring
      exact hmul (25 * 10 ^ 8) (R ^ 24) (1444 * planeScale b (M + 6) ^ 74) (R ^ 370)
    _ = windowPolyConst b M * R ^ 394 := by rw [← pow_add]

private noncomputable def nonemptyWindowFamily {b : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (epsilon : Fin b → Bool) (R : ℕ) : Finset (Fin R → Finset (Fin b)) := by
  classical
  exact (allWindowFamily K delta epsilon R).filter fun G => ∀ j, (G j).Nonempty

private def phaseRotation {R : ℕ} (s : Fin R) : Equiv.Perm (Fin R) :=
  letI := s.neZero
  Equiv.addLeft s

private theorem rotation_val {R : ℕ} (s j : Fin R) :
    (phaseRotation s j).val = (s.val + j.val) % R := rfl

private noncomputable def rotations (R : ℕ) : Finset (Equiv.Perm (Fin R)) := by
  classical
  exact univ.image phaseRotation

private theorem rotations_card_le (R : ℕ) : (rotations R).card ≤ R := by
  classical
  exact card_image_le.trans_eq (by simp)

/-- A single periodic word hits every nonempty window matrix in every cyclic position. -/
private theorem exists_periodic_word {b M : ℕ} (hb : 1 < b) (K : ℕ) (delta : Fin b → ℕ)
    (hd : ∀ l, delta l ≤ M) (epsilon : Fin b → Bool) :
    ∃ R ≥ 2, ∃ w : Fin R → Fin b, ∀ s : Fin R,
      ∀ G ∈ nonemptyWindowFamily K delta epsilon R, ∃ j, w (phaseRotation s j) ∈ G j := by
  classical
  obtain ⟨R, hbound, hR⟩ :=
    ((polynomial_geometric_eventually_lt (windowPolyConst b M) 395 b hb).and
      (eventually_ge_atTop 2)).exists
  have hcard : (nonemptyWindowFamily K delta epsilon R).card ≤ windowPolyConst b M * R ^ 394 :=
    (card_filter_le _ _).trans (allWindowFamily_card_polynomial (by omega) K delta hd epsilon)
  have hsize : (rotations R).card * (nonemptyWindowFamily K delta epsilon R).card * (b - 1) ^ R < b ^ R := by
    calc
      _ ≤ R * (windowPolyConst b M * R ^ 394) * (b - 1) ^ R := by
        gcongr
        · exact rotations_card_le R
      _ = windowPolyConst b M * R ^ 395 * (b - 1) ^ R := by ring
      _ < _ := hbound
  obtain ⟨w, hw⟩ := exists_hitting_word_permutations
    (nonemptyWindowFamily K delta epsilon R) (rotations R)
    (fun G hG => (mem_filter.mp hG).2) hsize
  refine ⟨R, hR, w, ?_⟩
  intro s G hG
  exact hw (phaseRotation s) (mem_image.mpr ⟨s, mem_univ _, rfl⟩) G hG

private def anchorRuler (r h : ℕ) : ℕ := 2 * r * h + h ^ 2 % r

private def rulerNumerator (r h j : ℕ) : ℕ := h ^ 2 % r + 2 * h * j + j ^ 2

private def rulerCarry (r h j : ℕ) : ℕ := rulerNumerator r h j / r

private noncomputable def rulerFloorVector (r h : ℕ) : FloorVector :=
  ![((h ^ 2 % r : ℕ) : ℝ) / r, 2 * (h : ℝ) / r, 1 / (r : ℝ)]

private theorem rulerFloorVector_inBox {r h : ℕ} (hr : 0 < r) (hh : h < r) :
    (0 ≤ rulerFloorVector r h 0 ∧ rulerFloorVector r h 0 ≤ 1) ∧
    (0 ≤ rulerFloorVector r h 1 ∧ rulerFloorVector r h 1 ≤ 2) ∧
    (0 ≤ rulerFloorVector r h 2 ∧ rulerFloorVector r h 2 ≤ 1) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hq : ((h ^ 2 % r : ℕ) : ℝ) ≤ r := by exact_mod_cast (Nat.mod_lt (h ^ 2) hr).le
  have hhR : (h : ℝ) ≤ r := by exact_mod_cast hh.le
  change (0 ≤ ((h ^ 2 % r : ℕ) : ℝ) / r ∧ ((h ^ 2 % r : ℕ) : ℝ) / r ≤ 1) ∧
    (0 ≤ 2 * (h : ℝ) / r ∧ 2 * (h : ℝ) / r ≤ 2) ∧ (0 ≤ 1 / (r : ℝ) ∧ 1 / (r : ℝ) ≤ 1)
  refine ⟨⟨by positivity, (div_le_one hrR).mpr hq⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · apply (div_le_iff₀ hrR).mpr
    linarith
  · apply (div_le_one hrR).mpr
    exact_mod_cast (show 1 ≤ r by omega)

private theorem rulerCarry_eq_floor (r h j : ℕ) :
    rulerCarry r h j = ⌊rulerPhase j (rulerFloorVector r h)⌋₊ := by
  have hphase : rulerPhase j (rulerFloorVector r h) = ((rulerNumerator r h j : ℕ) : ℝ) / r := by
    change ((h ^ 2 % r : ℕ) : ℝ) / r + (j : ℝ) * (2 * (h : ℝ) / r) +
      (j : ℝ) ^ 2 * (1 / (r : ℝ)) = ((rulerNumerator r h j : ℕ) : ℝ) / r
    unfold rulerNumerator
    push_cast
    ring
  rw [hphase, Nat.floor_div_eq_div]
  rfl

/-- Every actual quadratic-ruler carry vector occurs in the counted family. -/
private theorem rulerCarry_mem_floorFamily {r h : ℕ} (hr : 0 < r) (hh : h < r) (R : ℕ) :
    ∃ E ∈ floorFamily R, ∀ j : Fin R, (E j).val = rulerCarry r h j.val := by
  classical
  let v : FloorBox := ⟨rulerFloorVector r h, rulerFloorVector_inBox hr hh⟩
  refine ⟨floorLabel R v, mem_filter.mpr ⟨mem_univ _, v, rfl⟩, ?_⟩
  intro j
  exact (rulerCarry_eq_floor r h j.val).symm

private theorem anchorRuler_increment (r h j : ℕ) :
    (anchorRuler r (h + j) : ℤ) - anchorRuler r h =
      2 * (r + h : ℕ) * (j : ℤ) + (j : ℤ) ^ 2 - (r : ℤ) * rulerCarry r h j := by
  have hmod : (h + j) ^ 2 % r = rulerNumerator r h j % r := by
    unfold rulerNumerator
    rw [Nat.add_assoc, Nat.mod_add_mod]
    congr 1
    ring
  have hdiv := congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div (rulerNumerator r h j) r)
  unfold anchorRuler
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hmod]
  unfold rulerCarry rulerNumerator at *
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at *
  nlinarith

private def parityOf (n : ℤ) : Fin 2 := ⟨(n % 2).toNat, by omega⟩

private theorem parityOf_val (n : ℤ) : ((parityOf n).val : ℤ) = n % 2 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg n (by decide))

private theorem parityOf_modEq (n : ℤ) : Int.ModEq 2 ((parityOf n).val : ℤ) n := by
  change ((parityOf n).val : ℤ) % 2 = n % 2
  rw [parityOf_val, Int.emod_emod]

private theorem sigmaFlag_actual {R b : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (E : Fin R → Fin (floorCap R + 1)) (m A B : ℤ) (j : Fin R) (l : Fin b) :
    sigmaFlag K delta E (parityOf m, parityOf A, parityOf B) j l =
      parityFlag (m - A * j.val - (K : ℤ) * (j.val : ℤ) ^ 2 + B * (E j).val - delta l) := by
  have h := (((parityOf_modEq m).sub ((parityOf_modEq A).mul (Int.ModEq.refl (j.val : ℤ)))).sub
    (Int.ModEq.refl ((K : ℤ) * (j.val : ℤ) ^ 2))).add
      ((parityOf_modEq B).mul (Int.ModEq.refl ((E j).val : ℤ)))
  have h' := h.sub (Int.ModEq.refl (delta l : ℤ))
  exact congrArg (fun n : ℤ => decide (n = 1)) h'

private theorem parity_half_eq (n : ℤ) : 2 * ((n + n % 2) / 2) = n + n % 2 := by omega

private theorem parityFlag_value (n : ℤ) : (if parityFlag n then (1 : ℤ) else 0) = n % 2 := by
  by_cases h : n % 2 = 1
  · simp [parityFlag, h]
  · simp [parityFlag, h]
    omega

private noncomputable def fieldLinear {p : ℕ} (C : Fin 5 → ZMod p) (F : Feature) : ZMod p :=
  ∑ i, C i * (F i : ZMod p)

private theorem fract_sum_residue {ι : Type*} [Fintype ι] {p : ℕ} (hp : 0 < p)
    (C : ι → ZMod p) (F : ι → ℤ) :
    Int.fract (∑ i, (F i : ℝ) * residueReal (C i)) =
      residueReal (∑ i, C i * (F i : ZMod p)) := by
  classical
  let : NeZero p := ⟨by omega⟩
  let z : ℤ := ∑ i, ((C i).val : ℤ) * F i
  have hreal : (∑ i, (F i : ℝ) * residueReal (C i)) = (z : ℝ) / p := by
    dsimp [z]
    push_cast
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    unfold residueReal
    ring
  have hcast : (z : ZMod p) = ∑ i, C i * (F i : ZMod p) := by
    simp [z]
  rw [hreal, fract_int_div_eq_residueReal hp z, hcast]

private theorem fieldLinear_sq {p : ℕ} (C : Fin 5 → ZMod p) (F : Feature) :
    fieldLinear C F ^ 2 =
      ∑ ij : Fin 5 × Fin 5, (C ij.1 * C ij.2) * ((F ij.1 * F ij.2 : ℤ) : ZMod p) := by
  unfold fieldLinear
  rw [pow_two, sum_mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  push_cast
  ring

private noncomputable def normalizedCoeffs {p : ℕ} (C : Fin 5 → ZMod p) (H : Fin 5 → ℝ) (d : ℕ) : CoeffVector :=
  (fun i => residueReal (C i), (fun ij => residueReal (C ij.1 * C ij.2), (H, (d : ℝ) / p)))

private theorem normalizedCoeffs_inBox {p : ℕ} (hp : 0 < p) (C : Fin 5 → ZMod p) (H : Fin 5 → ℝ) (d : ℕ) :
    (∀ i, 0 ≤ (normalizedCoeffs C H d).1 i ∧ (normalizedCoeffs C H d).1 i ≤ 1) ∧
    (∀ i, 0 ≤ (normalizedCoeffs C H d).2.1 i ∧ (normalizedCoeffs C H d).2.1 i ≤ 1) := by
  constructor <;> intro i <;> exact ⟨residueReal_nonneg _, (residueReal_lt_one hp _).le⟩

private theorem normalized_linearPhase {p : ℕ} (hp : 0 < p) (C : Fin 5 → ZMod p)
    (H : Fin 5 → ℝ) (d : ℕ) (F : Feature) :
    Int.fract (linearPhase F (normalizedCoeffs C H d)) = residueReal (fieldLinear C F) :=
  fract_sum_residue hp C F

private theorem normalized_squarePhase {p : ℕ} (hp : 0 < p) (C : Fin 5 → ZMod p)
    (H : Fin 5 → ℝ) (d : ℕ) (F : Feature) :
    Int.fract (squarePhase F (normalizedCoeffs C H d)) = residueReal (fieldLinear C F ^ 2) := by
  have h := fract_sum_residue hp (fun ij : Fin 5 × Fin 5 => C ij.1 * C ij.2)
    (fun ij => F ij.1 * F ij.2)
  rw [fieldLinear_sq]
  convert h using 1
  congr 1
  change (∑ ij : Fin 5 × Fin 5, (F ij.1 : ℝ) * (F ij.2 : ℝ) * residueReal (C ij.1 * C ij.2)) = _
  apply sum_congr rfl
  intro ij _
  push_cast
  rfl

private theorem field_square_val {p : ℕ} (hp : 0 < p) (t : ZMod p) : (t ^ 2).val = t.val ^ 2 % p := by
  let : NeZero p := ⟨by omega⟩
  calc
    (t ^ 2).val = (((t.val ^ 2 : ℕ) : ZMod p)).val := by congr 1; simp
    _ = _ := ZMod.val_natCast _ _

private noncomputable def arithmeticMatrix {R b p : ℕ} (features : Fin R → Fin b → Feature)
    (sigma : Fin R → Fin b → Bool) (epsilon : Fin b → Bool) (C : Fin 5 → ZMod p)
    (d : ℕ) (H : Fin R → Fin b → ℕ) : Fin R → Finset (Fin b) := by
  classical
  exact fun j => univ.filter fun l =>
    (((fieldLinear C (features j l)).val < d) ↔ sigma j l = true) ∧
    (((fieldLinear C (features j l)).val ^ 2 % p < H j l) ↔ epsilon l = true)

/-- The phase model agrees with the exact modular good-label predicates. -/
private theorem arithmeticMatrix_eq_windowMatrix {R b p : ℕ} (hp : 0 < p)
    (features : Fin R → Fin b → Feature) (sigma : Fin R → Fin b → Bool)
    (epsilon : Fin b → Bool) (C : Fin 5 → ZMod p) (d : ℕ)
    (H : Fin R → Fin b → ℕ) (hc : Fin 5 → ℝ)
    (hH : ∀ j l, ∑ i, (features j l i : ℝ) * hc i = (H j l : ℝ) / p) :
    arithmeticMatrix features sigma epsilon C d H =
      windowMatrix features sigma epsilon (normalizedCoeffs C hc d) := by
  classical
  funext j
  ext l
  have ht := normalized_linearPhase hp C hc d (features j l)
  have hq := normalized_squarePhase hp C hc d (features j l)
  have hheight : heightPhase (features j l) (normalizedCoeffs C hc d) = (H j l : ℝ) / p := hH j l
  simp only [arithmeticMatrix, windowMatrix, mem_filter, mem_univ, true_and,
    ht, hq, hheight]
  change ((_ < d ↔ _) ∧ (_ < H j l ↔ _)) ↔
    ((residueReal (fieldLinear C (features j l)) < (d : ℝ) / p ↔ _) ∧
      (residueReal (fieldLinear C (features j l) ^ 2) < (H j l : ℝ) / p ↔ _))
  rw [residueReal_lt_div hp, residueReal_lt_div hp, field_square_val hp]

private theorem arithmeticMatrix_mem_allWindowFamily {R b p : ℕ} (hp : 0 < p)
    (K : ℕ) (delta : Fin b → ℕ) (epsilon : Fin b → Bool)
    (E : Fin R → Fin (floorCap R + 1)) (hE : E ∈ floorFamily R) (bits : Parities)
    (C : Fin 5 → ZMod p) (d : ℕ) (H : Fin R → Fin b → ℕ) (hc : Fin 5 → ℝ)
    (hH : ∀ j l, ∑ i, (windowFeature K delta E bits j l i : ℝ) * hc i = (H j l : ℝ) / p) :
    arithmeticMatrix (windowFeature K delta E bits) (sigmaFlag K delta E bits) epsilon C d H ∈
      allWindowFamily K delta epsilon R := by
  classical
  apply mem_biUnion.mpr
  refine ⟨E, hE, mem_biUnion.mpr ⟨bits, mem_univ _, ?_⟩⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _, ⟨normalizedCoeffs C hc d, normalizedCoeffs_inBox hp C hc d⟩, ?_⟩
  exact (arithmeticMatrix_eq_windowMatrix hp _ _ _ C d H hc hH).symm

private def sigmaValue (s : Bool) : ℤ := if s then 1 else 0

private def dataNumerator {R b : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (E : Fin R → Fin (floorCap R + 1)) (m A B : ℤ) (j : Fin R) (l : Fin b) : ℤ :=
  m - A * j.val - (K : ℤ) * (j.val : ℤ) ^ 2 + B * (E j).val - delta l

private noncomputable def dataCoeffs {p : ℕ} (rho : ZMod p) (d K : ℕ) (m A B : ℤ) : Fin 5 → ZMod p :=
  ![rho * ((m : ZMod p) + 2 * (d : ZMod p) ^ 2), -rho * (A : ZMod p),
    -rho * (K : ZMod p), rho * (B : ZMod p), -rho]

private noncomputable def dataHeightCoeffs (p K : ℕ) (m A B : ℤ) : Fin 5 → ℝ :=
  ![(m : ℝ) / (2 * p), -(A : ℝ) / (2 * p), -(K : ℝ) / (2 * p),
    (B : ℝ) / (2 * p), -1 / (2 * p)]

private theorem sigmaValue_actual {R b : ℕ} (K : ℕ) (delta : Fin b → ℕ)
    (E : Fin R → Fin (floorCap R + 1)) (m A B : ℤ) (j : Fin R) (l : Fin b) :
    sigmaValue (sigmaFlag K delta E (parityOf m, parityOf A, parityOf B) j l) =
      dataNumerator K delta E m A B j l % 2 := by
  rw [sigmaFlag_actual]
  exact parityFlag_value _

private theorem fieldLinear_data {R b p : ℕ} (rho : ZMod p) (d K : ℕ) (delta : Fin b → ℕ)
    (E : Fin R → Fin (floorCap R + 1)) (bits : Parities) (m A B : ℤ) (j : Fin R) (l : Fin b) :
    fieldLinear (dataCoeffs rho d K m A B) (windowFeature K delta E bits j l) =
      rho * ((dataNumerator K delta E m A B j l : ZMod p) +
        (sigmaValue (sigmaFlag K delta E bits j l) : ZMod p) + 2 * (d : ZMod p) ^ 2) := by
  by_cases hs : sigmaFlag K delta E bits j l = true
  · simp [fieldLinear, dataCoeffs, windowFeature, dataNumerator, sigmaValue, hs, Fin.sum_univ_succ]
    ring
  · simp [fieldLinear, dataCoeffs, windowFeature, dataNumerator, sigmaValue, hs, Fin.sum_univ_succ]
    ring

private theorem heightPhase_data {R b : ℕ} (p K : ℕ) (delta : Fin b → ℕ)
    (E : Fin R → Fin (floorCap R + 1)) (bits : Parities) (m A B : ℤ) (j : Fin R) (l : Fin b) :
    heightPhase (windowFeature K delta E bits j l) (normalizedCoeffs (p := p) (fun _ => 0)
      (dataHeightCoeffs p K m A B) 0) =
      ((dataNumerator K delta E m A B j l + sigmaValue (sigmaFlag K delta E bits j l) : ℤ) : ℝ) /
        (2 * p) := by
  by_cases hs : sigmaFlag K delta E bits j l = true
  · simp [heightPhase_apply, normalizedCoeffs, dataHeightCoeffs, windowFeature,
      dataNumerator, sigmaValue, hs, Fin.sum_univ_succ]
    ring
  · simp [heightPhase_apply, normalizedCoeffs, dataHeightCoeffs, windowFeature,
      dataNumerator, sigmaValue, hs, Fin.sum_univ_succ]
    ring

/-- Every arithmetic window, with its three parity bits, lies in the finite counted family. -/
private theorem dataMatrix_mem_allWindowFamily {R b p : ℕ} (hp : 0 < p)
    (rho : ZMod p) (d K : ℕ) (delta : Fin b → ℕ) (epsilon : Fin b → Bool)
    (E : Fin R → Fin (floorCap R + 1)) (hE : E ∈ floorFamily R) (m A B : ℤ)
    (H : Fin R → Fin b → ℕ)
    (hH : ∀ j l, 2 * (H j l : ℤ) = dataNumerator K delta E m A B j l +
      dataNumerator K delta E m A B j l % 2) :
    arithmeticMatrix (windowFeature K delta E (parityOf m, parityOf A, parityOf B))
      (sigmaFlag K delta E (parityOf m, parityOf A, parityOf B)) epsilon
      (dataCoeffs rho d K m A B) d H ∈ allWindowFamily K delta epsilon R := by
  apply arithmeticMatrix_mem_allWindowFamily hp K delta epsilon E hE _ _ d H (dataHeightCoeffs p K m A B)
  intro j l
  have hheight := heightPhase_data p K delta E (parityOf m, parityOf A, parityOf B) m A B j l
  rw [sigmaValue_actual, ← hH j l] at hheight
  change (∑ i, (windowFeature K delta E (parityOf m, parityOf A, parityOf B) j l i : ℝ) *
      dataHeightCoeffs p K m A B i) = _ at hheight
  rw [hheight]
  push_cast
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

private theorem data_parameter_equation {R b p : ℕ} (hp : p.Prime) (rho : ZMod p) (d K : ℕ)
    (h2 : (2 : ZMod p) ≠ 0) (hrho : 4 * (d : ZMod p) * rho = 1)
    (delta : Fin b → ℕ) (E : Fin R → Fin (floorCap R + 1)) (m A B : ℤ)
    (H : Fin R → Fin b → ℕ)
    (hH : ∀ j l, 2 * (H j l : ℤ) = dataNumerator K delta E m A B j l +
      dataNumerator K delta E m A B j l % 2) (j : Fin R) (l : Fin b) :
    2 * (d : ZMod p) * fieldLinear (dataCoeffs rho d K m A B)
      (windowFeature K delta E (parityOf m, parityOf A, parityOf B) j l) =
        (H j l : ZMod p) + (d : ZMod p) ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hheight := hH j l
  rw [← sigmaValue_actual] at hheight
  have hc := congrArg (fun z : ℤ => (z : ZMod p)) hheight
  push_cast at hc
  apply mul_left_cancel₀ h2
  calc
    _ = (4 * (d : ZMod p) * rho) *
        ((dataNumerator K delta E m A B j l : ZMod p) +
          (sigmaValue (sigmaFlag K delta E (parityOf m, parityOf A, parityOf B) j l) : ZMod p) +
          2 * (d : ZMod p) ^ 2) := by rw [fieldLinear_data]; ring
    _ = _ := by rw [hrho, one_mul, ← hc]; ring

private theorem two_ne_zero_odd_prime {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
  · exact hp.ne_one h
  · exact hodd h

private theorem twice_mul_ne_zero {p d : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hd0 : 0 < d) (hdp : d < p) : 2 * (d : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  apply mul_ne_zero (two_ne_zero_odd_prime hp hodd)
  intro h
  have hm := (ZMod.natCast_eq_natCast_iff' d 0 p).mp (by simpa using h)
  simp only [Nat.mod_eq_of_lt hdp, Nat.zero_mod] at hm
  omega

private theorem small_multiple_zero {P x y z : ℤ} (hP : 0 < P)
    (hx : -P < x ∧ x < P) (hy : -P < y ∧ y < P) (h : x - y = 2 * P * z) : z = 0 := by
  have hzhi : z < 1 := by
    by_contra! hz
    have hm := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 2 * P)
    nlinarith
  have hzlo : -1 < z := by
    by_contra! hz
    have hm := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 2 * P)
    nlinarith
  omega

/-- Exact integer difference coverage is equivalent to the two modular comparison tests. -/
private theorem quadratic_difference_iff {p d H sigma epsilon : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hd0 : 0 < d) (hdp : d < p) (hH0 : 0 < H) (hHp : H < p)
    (hsigma : sigma ≤ 1) (hepsilon : epsilon ≤ 1) (t : ZMod p)
    (ht : 2 * (d : ZMod p) * t = H + (d : ZMod p) ^ 2) :
    (∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (a : ℤ) - b = (d : ℤ) - (p : ℤ) * sigma + 2 * p * H - 2 * (p : ℤ) ^ 2 * epsilon) ↔
      ((t.val < d ↔ sigma = 1) ∧ (t.val ^ 2 % p < H ↔ epsilon = 1)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    have hu' : u < p := mem_range.mp hu
    have hv' : v < p := mem_range.mp hv
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have huZ : (0 : ℤ) ≤ u := Nat.cast_nonneg _
    have hvZ : (0 : ℤ) ≤ v := Nat.cast_nonneg _
    have huP : (u : ℤ) < p := by exact_mod_cast hu'
    have hvP : (v : ℤ) < p := by exact_mod_cast hv'
    have hdZ : (0 : ℤ) < d := by exact_mod_cast hd0
    have hdP : (d : ℤ) < p := by exact_mod_cast hdp
    have htarget : -(p : ℤ) < (d : ℤ) - (p : ℤ) * sigma ∧
        (d : ℤ) - (p : ℤ) * sigma < p := by
      interval_cases sigma <;> norm_num <;> omega
    let z : ℤ := (H : ℤ) - p * epsilon - (u ^ 2 % p : ℕ) + (v ^ 2 % p : ℕ)
    have hz : (u : ℤ) - v - ((d : ℤ) - (p : ℤ) * sigma) = 2 * p * z := by
      simp only [quadraticMark, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hab
      dsimp [z]
      push_cast at hab ⊢
      nlinarith
    have hz0 : z = 0 := small_multiple_zero hpZ (by constructor <;> omega) htarget hz
    have hdiff : (u : ℤ) - v = (d : ℤ) - (p : ℤ) * sigma := by rw [hz0] at hz; nlinarith
    have hsq : ((u ^ 2 % p : ℕ) : ℤ) - (v ^ 2 % p : ℕ) = (H : ℤ) - p * epsilon := by
      dsimp [z] at hz0
      push_cast at hz0 ⊢
      linarith
    have hdiffF : (u : ZMod p) - (v : ZMod p) = d := by
      have h := congrArg (fun n : ℤ => (n : ZMod p)) hdiff
      simpa using h
    have hsqF : (u : ZMod p) ^ 2 - (v : ZMod p) ^ 2 = H := by
      have h := congrArg (fun n : ℤ => (n : ZMod p)) hsq
      simpa using h
    have hvF : (v : ZMod p) = (u : ZMod p) - d := by linear_combination -hdiffF
    have huEq : 2 * (d : ZMod p) * u = H + (d : ZMod p) ^ 2 := by
      rw [hvF] at hsqF
      linear_combination hsqF
    have htu : t = (u : ZMod p) :=
      mul_left_cancel₀ (twice_mul_ne_zero hp hodd hd0 hdp) (ht.trans huEq.symm)
    have hval : t.val = u := by rw [htu, ZMod.val_natCast_of_lt hu']
    rw [hval]
    constructor
    · interval_cases sigma
      · norm_num only [Nat.cast_zero, mul_zero, sub_zero] at hdiff
        have huD : d ≤ u := by omega
        simp [not_lt.mpr huD]
      · norm_num only [Nat.cast_one, mul_one] at hdiff
        have huD : u < d := by omega
        simp [huD]
    · have hqu0 : (0 : ℤ) ≤ (u ^ 2 % p : ℕ) := Nat.cast_nonneg _
      have hqv0 : (0 : ℤ) ≤ (v ^ 2 % p : ℕ) := Nat.cast_nonneg _
      have hqvP : ((v ^ 2 % p : ℕ) : ℤ) < p := by exact_mod_cast Nat.mod_lt (v ^ 2) hp.pos
      interval_cases epsilon
      · norm_num only [Nat.cast_zero, mul_zero, sub_zero] at hsq
        have huH : H ≤ u ^ 2 % p := by omega
        simp [not_lt.mpr huH]
      · norm_num only [Nat.cast_one, mul_one] at hsq
        have huH : u ^ 2 % p < H := by omega
        simp [huH]
  · intro hgood
    have hsig : parameterSigma d t.val = sigma := by
      by_cases hlt : t.val < d
      · have hs := hgood.1.mp hlt
        simp [parameterSigma, hlt, hs]
      · have hs : sigma = 0 := by
          have hne : sigma ≠ 1 := fun h => hlt (hgood.1.mpr h)
          omega
        simp [parameterSigma, hlt, hs]
    have heps : parameterEpsilon p H t.val = epsilon := by
      by_cases hlt : t.val ^ 2 % p < H
      · have he := hgood.2.mp hlt
        simp [parameterEpsilon, hlt, he]
      · have he : epsilon = 0 := by
          have hne : epsilon ≠ 1 := fun h => hlt (hgood.2.mpr h)
          omega
        simp [parameterEpsilon, hlt, he]
    have ht' : 2 * (d : ZMod p) * t.val = H + (d : ZMod p) ^ 2 := by
      simpa only [ZMod.natCast_zmod_val] using ht
    have hc := quadratic_difference_canonical hp.pos hdp hH0 hHp (ZMod.val_lt t) ht'
    refine ⟨quadraticMark p t.val, mem_image.mpr ⟨t.val, mem_range.mpr (ZMod.val_lt t), rfl⟩,
      quadraticMark p (parameterPartner p d t.val),
      mem_image.mpr ⟨_, mem_range.mpr hc.1, rfl⟩, ?_⟩
    simpa only [hsig, heps] using hc.2

private theorem parityOf_one_iff (n : ℤ) : (parityOf n).val = 1 ↔ parityFlag n = true := by
  change (n % 2).toNat = 1 ↔ decide (n % 2 = 1) = true
  simp only [decide_eq_true_eq]
  omega

/-- Membership in an arithmetic window matrix is exactly an integer blocking identity. -/
private theorem data_entry_iff {R b p d : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hd0 : 0 < d) (hdp : d < p) (rho : ZMod p) (hrho : 4 * (d : ZMod p) * rho = 1)
    (K : ℕ) (delta epsilon : Fin b → ℕ) (heps : ∀ l, epsilon l ≤ 1)
    (E : Fin R → Fin (floorCap R + 1)) (m A B : ℤ) (H : Fin R → Fin b → ℕ)
    (hH : ∀ j l, 2 * (H j l : ℤ) = dataNumerator K delta E m A B j l +
      dataNumerator K delta E m A B j l % 2)
    (hH0 : ∀ j l, 0 < H j l) (hHp : ∀ j l, H j l < p) (j : Fin R) (l : Fin b) :
    l ∈ arithmeticMatrix (windowFeature K delta E (parityOf m, parityOf A, parityOf B))
      (sigmaFlag K delta E (parityOf m, parityOf A, parityOf B)) (fun l => decide (epsilon l = 1))
      (dataCoeffs rho d K m A B) d H j ↔
      ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
        (d : ℤ) + (p : ℤ) * (m - A * j.val - (K : ℤ) * (j.val : ℤ) ^ 2 + B * (E j).val) =
          a - b + (p : ℤ) * delta l + epsilon l * (2 * (p : ℤ) ^ 2) := by
  let t := fieldLinear (dataCoeffs rho d K m A B)
    (windowFeature K delta E (parityOf m, parityOf A, parityOf B) j l)
  let n := dataNumerator K delta E m A B j l
  let s := (parityOf n).val
  have hs : s ≤ 1 := Nat.le_of_lt_succ (parityOf n).isLt
  have hsflag : s = 1 ↔ sigmaFlag K delta E (parityOf m, parityOf A, parityOf B) j l = true := by
    rw [sigmaFlag_actual]
    exact parityOf_one_iff n
  have hpred : (l ∈ arithmeticMatrix (windowFeature K delta E (parityOf m, parityOf A, parityOf B))
      (sigmaFlag K delta E (parityOf m, parityOf A, parityOf B)) (fun l => decide (epsilon l = 1))
      (dataCoeffs rho d K m A B) d H j) ↔
      ((t.val < d ↔ s = 1) ∧ (t.val ^ 2 % p < H j l ↔ epsilon l = 1)) := by
    simp only [arithmeticMatrix, mem_filter, mem_univ, true_and, decide_eq_true_eq, hsflag]
    rfl
  have ht := data_parameter_equation hp rho d K (two_ne_zero_odd_prime hp hodd) hrho delta E m A B H hH j l
  have hdiff := quadratic_difference_iff hp hodd hd0 hdp (hH0 j l) (hHp j l) hs (heps l) t ht
  have hequiv (a b : ℕ) :
      ((d : ℤ) + (p : ℤ) * (m - A * j.val - (K : ℤ) * (j.val : ℤ) ^ 2 + B * (E j).val) =
        a - b + (p : ℤ) * delta l + epsilon l * (2 * (p : ℤ) ^ 2)) ↔
      ((a : ℤ) - b = (d : ℤ) - (p : ℤ) * s + 2 * p * H j l - 2 * (p : ℤ) ^ 2 * epsilon l) := by
    have hh := hH j l
    rw [← parityOf_val n] at hh
    have hh' := congrArg (fun z : ℤ => (p : ℤ) * z) hh
    change (p : ℤ) * (2 * (H j l : ℤ)) = (p : ℤ) * (dataNumerator K delta E m A B j l + (s : ℤ)) at hh'
    unfold dataNumerator at hh'
    constructor <;> intro h <;> nlinarith [hh']
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := hdiff.mpr (hpred.mp h)
    exact ⟨a, ha, b, hb, (hequiv a b).mpr hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact hpred.mpr (hdiff.mp ⟨a, ha, b, hb, (hequiv a b).mp hab⟩)

/-- A selected periodic word covers every admissible arithmetic window. -/
private theorem periodic_word_data_cover {R b p d : ℕ} (w : Fin R → Fin b)
    (K : ℕ) (delta epsilon : Fin b → ℕ) (heps : ∀ l, epsilon l ≤ 1)
    (hw : ∀ s : Fin R, ∀ G ∈ nonemptyWindowFamily K delta (fun l => decide (epsilon l = 1)) R,
      ∃ j, w (phaseRotation s j) ∈ G j)
    (hp : p.Prime) (hodd : p ≠ 2) (hd0 : 0 < d) (hdp : d < p)
    (rho : ZMod p) (hrho : 4 * (d : ZMod p) * rho = 1)
    (E : Fin R → Fin (floorCap R + 1)) (hE : E ∈ floorFamily R) (m A B : ℤ)
    (H : Fin R → Fin b → ℕ)
    (hH : ∀ j l, 2 * (H j l : ℤ) = dataNumerator K delta E m A B j l +
      dataNumerator K delta E m A B j l % 2)
    (hH0 : ∀ j l, 0 < H j l) (hHp : ∀ j l, H j l < p)
    (hcover : ∀ j : Fin R, ∃ l, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (d : ℤ) + (p : ℤ) * (m - A * j.val - (K : ℤ) * (j.val : ℤ) ^ 2 + B * (E j).val) =
        a - b + (p : ℤ) * delta l + epsilon l * (2 * (p : ℤ) ^ 2))
    (s : Fin R) :
    ∃ j, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (d : ℤ) + (p : ℤ) * (m - A * j.val - (K : ℤ) * (j.val : ℤ) ^ 2 + B * (E j).val) =
        a - b + (p : ℤ) * delta (w (phaseRotation s j)) + epsilon (w (phaseRotation s j)) * (2 * (p : ℤ) ^ 2) := by
  classical
  let G := arithmeticMatrix (windowFeature K delta E (parityOf m, parityOf A, parityOf B))
    (sigmaFlag K delta E (parityOf m, parityOf A, parityOf B)) (fun l => decide (epsilon l = 1))
    (dataCoeffs rho d K m A B) d H
  have hGall : G ∈ allWindowFamily K delta (fun l => decide (epsilon l = 1)) R :=
    dataMatrix_mem_allWindowFamily hp.pos rho d K delta _ E hE m A B H hH
  have hG : G ∈ nonemptyWindowFamily K delta (fun l => decide (epsilon l = 1)) R := by
    apply mem_filter.mpr
    refine ⟨hGall, ?_⟩
    intro j
    obtain ⟨l, hl⟩ := hcover j
    exact ⟨l, (data_entry_iff hp hodd hd0 hdp rho hrho K delta epsilon heps E m A B H hH hH0 hHp j l).mpr hl⟩
  obtain ⟨j, hj⟩ := hw s G hG
  exact ⟨j, (data_entry_iff hp hodd hd0 hdp rho hrho K delta epsilon heps E m A B H hH hH0 hHp
    j (w (phaseRotation s j))).mp hj⟩

private def baseQuotient (p K T r h : ℕ) : ℕ := K * anchorRuler r h + 4 * p + T

private def baseline (p K T r h : ℕ) : ℕ := p * baseQuotient p K T r h

private theorem baseQuotient_increment (p K T r h j : ℕ) :
    (baseQuotient p K T r (h + j) : ℤ) = baseQuotient p K T r h +
      ((2 * K * (r + h) : ℕ) : ℤ) * j + (K : ℤ) * (j : ℤ) ^ 2 -
        ((K * r : ℕ) : ℤ) * rulerCarry r h j := by
  have hi := anchorRuler_increment r h j
  unfold baseQuotient
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  linear_combination (K : ℤ) * hi

private theorem window_value_identity (p K T r h x j : ℕ) :
    (x : ℤ) - baseline p K T r (h + j) =
      (x % p : ℕ) + (p : ℤ) * (((x / p : ℕ) : ℤ) - baseQuotient p K T r h -
        ((2 * K * (r + h) : ℕ) : ℤ) * j - (K : ℤ) * (j : ℤ) ^ 2 +
          ((K * r : ℕ) : ℤ) * rulerCarry r h j) := by
  have hi := baseQuotient_increment p K T r h j
  have hx := congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div x p)
  unfold baseline
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hi hx ⊢
  linear_combination -hx - (p : ℤ) * hi

private def halfHeight (n : ℤ) : ℕ := ((n + n % 2) / 2).toNat

private theorem height_from_interval {p d M y delta : ℕ} {m : ℤ} (hp : 0 < p) (hd : d < p)
    (hdelta : delta ≤ M) (hy : (y : ℤ) = d + (p : ℤ) * m)
    (hlo : 2 * p * (M + 2) ≤ y) (hhi : y < 2 * p * (p - 1)) :
    2 * (halfHeight (m - delta) : ℤ) = (m - delta) + (m - delta) % 2 ∧
      0 < halfHeight (m - delta) ∧ halfHeight (m - delta) < p := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hdZ : (d : ℤ) < p := by exact_mod_cast hd
  have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg _
  have hdeltaZ : (delta : ℤ) ≤ M := by exact_mod_cast hdelta
  have hloZ : 2 * (p : ℤ) * ((M : ℤ) + 2) ≤ y := by exact_mod_cast hlo
  have hhiZ : (y : ℤ) < 2 * (p : ℤ) * ((p : ℤ) - 1) := by
    have h : (y : ℤ) < 2 * (p : ℤ) * ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hhi
    simpa only [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] using h
  have hmlo : 2 * ((M : ℤ) + 2) ≤ m := by
    by_contra! h
    have h' : m ≤ 2 * ((M : ℤ) + 2) - 1 := by omega
    have hx := mul_le_mul_of_nonneg_left h' hpZ.le
    nlinarith
  have hmhi : m < 2 * ((p : ℤ) - 1) := by
    by_contra! h
    have hx := mul_le_mul_of_nonneg_left h hpZ.le
    nlinarith
  have hnlo : 0 < m - delta := by omega
  have hnhi : m - delta < 2 * ((p : ℤ) - 1) := by omega
  have heq := parity_half_eq (m - delta)
  have hqpos : 0 < ((m - delta) + (m - delta) % 2) / 2 := by omega
  have hqhi : ((m - delta) + (m - delta) % 2) / 2 < p := by omega
  have hcast : (halfHeight (m - delta) : ℤ) = ((m - delta) + (m - delta) % 2) / 2 :=
    Int.toNat_of_nonneg hqpos.le
  refine ⟨by rw [hcast]; exact heq, ?_, ?_⟩
  · omega
  · omega

private theorem exists_inverse_four {p d : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hd0 : 0 < d) (hdp : d < p) : ∃ rho : ZMod p, 4 * (d : ZMod p) * rho = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero_odd_prime hp hodd
  have h2d := twice_mul_ne_zero hp hodd hd0 hdp
  have h4d : 4 * (d : ZMod p) ≠ 0 := by
    convert mul_ne_zero h2 h2d using 1
    ring
  exact ⟨(4 * (d : ZMod p))⁻¹, mul_inv_cancel₀ h4d⟩

private theorem rotation_mod_value {R : ℕ} (hR : 0 < R) (h : ℕ) (j : Fin R) :
    (phaseRotation ⟨h % R, Nat.mod_lt h hR⟩ j).val = (h + j.val) % R := by
  rw [rotation_val, Nat.mod_add_mod]

/-- The periodic word covers every actual ruler window whose relative targets lie in the interior. -/
private theorem ruler_window_cover {R b M : ℕ} (w : Fin R → Fin b)
    (K : ℕ) (delta epsilon : Fin b → ℕ) (hdelta : ∀ l, delta l ≤ M) (hepsilon : ∀ l, epsilon l ≤ 1)
    (hw : ∀ s : Fin R, ∀ G ∈ nonemptyWindowFamily K delta (fun l => decide (epsilon l = 1)) R,
      ∃ j, w (phaseRotation s j) ∈ G j)
    (halphabet : ∀ (p y : ℕ), p.Prime → p ≠ 2 → 2 * p * (M + 2) ≤ y →
      y < 2 * p * (p - 1) → ¬ p ∣ y →
      ∃ l, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
        (y : ℤ) = a - b + (p : ℤ) * delta l + epsilon l * (2 * (p : ℤ) ^ 2))
    {p r h T x : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hr : 0 < r) (hh : h < r)
    (hbase : ∀ j : Fin R, baseline p K T r (h + j.val) ≤ x)
    (hlower : ∀ j : Fin R, 2 * p * (M + 2) ≤ x - baseline p K T r (h + j.val))
    (hupper : ∀ j : Fin R, x - baseline p K T r (h + j.val) < 2 * p * (p - 1))
    (hdiv : ¬ p ∣ x) (s : Fin R) :
    ∃ j, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (x : ℤ) = a - b + baseline p K T r (h + j.val) +
        (p : ℤ) * delta (w (phaseRotation s j)) + epsilon (w (phaseRotation s j)) * (2 * (p : ℤ) ^ 2) := by
  classical
  obtain ⟨E, hE, hEval⟩ := rulerCarry_mem_floorFamily hr hh R
  let d := x % p
  let m : ℤ := ((x / p : ℕ) : ℤ) - baseQuotient p K T r h
  let A : ℤ := (2 * K * (r + h) : ℕ)
  let B : ℤ := (K * r : ℕ)
  let raw (j : Fin R) : ℤ := m - A * j.val - (K : ℤ) * (j.val : ℤ) ^ 2 + B * (E j).val
  let H (j : Fin R) (l : Fin b) := halfHeight (dataNumerator K delta E m A B j l)
  have hdp : d < p := Nat.mod_lt _ hp.pos
  have hd0 : 0 < d := by
    have hdn : d ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
    omega
  have hy (j : Fin R) : ((x - baseline p K T r (h + j.val) : ℕ) : ℤ) = d + (p : ℤ) * raw j := by
    rw [Nat.cast_sub (hbase j)]
    have hi := window_value_identity p K T r h x j.val
    rw [← hEval j] at hi
    exact hi
  have hprops (j : Fin R) (l : Fin b) :
      2 * (H j l : ℤ) = dataNumerator K delta E m A B j l + dataNumerator K delta E m A B j l % 2 ∧
        0 < H j l ∧ H j l < p := by
    exact height_from_interval hp.pos hdp (hdelta l) (hy j) (hlower j) (hupper j)
  have hH : ∀ j l, 2 * (H j l : ℤ) = dataNumerator K delta E m A B j l +
      dataNumerator K delta E m A B j l % 2 := fun j l => (hprops j l).1
  have hH0 : ∀ j l, 0 < H j l := fun j l => (hprops j l).2.1
  have hHp : ∀ j l, H j l < p := fun j l => (hprops j l).2.2
  have hcover (j : Fin R) : ∃ l, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (d : ℤ) + (p : ℤ) * (m - A * j.val - (K : ℤ) * (j.val : ℤ) ^ 2 + B * (E j).val) =
        a - b + (p : ℤ) * delta l + epsilon l * (2 * (p : ℤ) ^ 2) := by
    have hn : ¬ p ∣ x - baseline p K T r (h + j.val) := by
      intro hn
      apply hdiv
      have hb : p ∣ baseline p K T r (h + j.val) := dvd_mul_right _ _
      have hx := dvd_add hb hn
      simpa only [Nat.add_sub_of_le (hbase j)] using hx
    obtain ⟨l, a, ha, b, hb, he⟩ := halphabet p _ hp hodd (hlower j) (hupper j) hn
    exact ⟨l, a, ha, b, hb, (hy j).symm.trans he⟩
  obtain ⟨rho, hrho⟩ := exists_inverse_four hp hodd hd0 hdp
  obtain ⟨j, a, ha, b, hb, he⟩ := periodic_word_data_cover w K delta epsilon hepsilon hw hp hodd
    hd0 hdp rho hrho E hE m A B H hH hH0 hHp hcover s
  refine ⟨j, a, ha, b, hb, ?_⟩
  have hj := hy j
  rw [Nat.cast_sub (hbase j)] at hj
  change (x : ℤ) - baseline p K T r (h + j.val) =
    (d : ℤ) + (p : ℤ) * (m - A * j.val - (K : ℤ) * (j.val : ℤ) ^ 2 + B * (E j).val) at hj
  linarith

private theorem exists_sparse_phase_word_ge_two :
    ∃ m ≥ 2, ∃ w : Fin m → Fin 6, ∀ v : PhaseBox, ∀ t : Fin 2,
      ∃ i, w i = phaseChoice (rulerIndex m i) t v := by
  classical
  have hne : ∀ m, ∀ G ∈ rulerFamily m, ∀ i, (G i).Nonempty := by
    intro m G hG i
    by_cases hm : m = 0
    · simp [rulerFamily, hm] at hG
    · simp only [rulerFamily, hm, ite_false, phaseFamilyAll, mem_biUnion, mem_univ,
        true_and] at hG
      obtain ⟨t, ht⟩ := hG
      exact phaseFamily_rows_nonempty _ t ht i
  have hc : ∀ m, (rulerFamily m).card ≤ (200 * 2048 ^ 18) * m ^ 126 := by
    intro m
    by_cases hm : m = 0
    · simp [rulerFamily, hm]
    · simpa only [rulerFamily, hm, ite_false] using phaseFamilyAll_card_polynomial (by omega : 1 ≤ m)
  obtain ⟨m, hm, w, hw⟩ := exists_hitting_word_of_polynomial_bound (by decide : 1 < 6)
    rulerFamily hne hc 2
  refine ⟨m, hm, w, ?_⟩
  intro v t
  have hmem : phaseMatrix (rulerIndex m) t v ∈ rulerFamily m := by
    simp only [rulerFamily, show m ≠ 0 by omega, ite_false, phaseFamilyAll, mem_biUnion,
      mem_univ, true_and]
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, v, rfl⟩⟩
  obtain ⟨i, hi⟩ := hw _ hmem
  exact ⟨i, mem_singleton.mp hi⟩

/-- A finite alphabet with label uniqueness and uniform integer difference coverage. -/
private def CoverAlphabet  : Type :=
  PSigma (fun (size : ℕ) => 
  PSigma (fun (size_two : 2 ≤ size) => 
  PSigma (fun (delta : Fin size → ℕ) => 
  PSigma (fun (epsilon : Fin size → ℕ) => 
  PSigma (fun (maxDelta : ℕ) => 
  PSigma (fun (delta_le : ∀ i, delta i ≤ maxDelta) => 
  PSigma (fun (epsilon_le : ∀ i, epsilon i ≤ 1) => 
  PSigma (fun (pair_unique : ∀ i j k l, delta i + delta j = delta k + delta l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)) => ∀ (p y : ℕ), p.Prime → p ≠ 2 → 2 * p * (maxDelta + 2) ≤ y →
    y < 2 * p * (p - 1) → ¬ p ∣ y →
    ∃ i, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (y : ℤ) = a - b + (p : ℤ) * delta i + epsilon i * (2 * (p : ℤ) ^ 2)))))))))
private def CoverAlphabet.size  (self : CoverAlphabet ) :
    ℕ := self.1
private theorem CoverAlphabet.size_two  (self : CoverAlphabet ) :
    2 ≤ (self.size) := self.2.1
private def CoverAlphabet.delta  (self : CoverAlphabet ) :
    Fin (self.size) → ℕ := self.2.2.1
private def CoverAlphabet.epsilon  (self : CoverAlphabet ) :
    Fin (self.size) → ℕ := self.2.2.2.1
private def CoverAlphabet.maxDelta  (self : CoverAlphabet ) :
    ℕ := self.2.2.2.2.1
private theorem CoverAlphabet.delta_le  (self : CoverAlphabet ) :
    ∀ i, (self.delta) i ≤ (self.maxDelta) := self.2.2.2.2.2.1
private theorem CoverAlphabet.epsilon_le  (self : CoverAlphabet ) :
    ∀ i, (self.epsilon) i ≤ 1 := self.2.2.2.2.2.2.1
private theorem CoverAlphabet.pair_unique  (self : CoverAlphabet ) :
    ∀ i j k l, (self.delta) i + (self.delta) j = (self.delta) k + (self.delta) l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := self.2.2.2.2.2.2.2.1
private theorem CoverAlphabet.covers  (self : CoverAlphabet ) :
    ∀ (p y : ℕ), p.Prime → p ≠ 2 → 2 * p * ((self.maxDelta) + 2) ≤ y →
    y < 2 * p * (p - 1) → ¬ p ∣ y →
    ∃ i, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (y : ℤ) = a - b + (p : ℤ) * (self.delta) i + (self.epsilon) i * (2 * (p : ℤ) ^ 2) := self.2.2.2.2.2.2.2.2


private theorem exists_coverAlphabet : Nonempty CoverAlphabet := by
  obtain ⟨m, hm, w, hw⟩ := exists_sparse_phase_word_ge_two
  exact ⟨⟨m,
    hm,
    alphabetDelta w,
    alphabetEpsilon w,
    alphabetMax m,
    alphabetDelta_le (by omega) w,
    alphabetEpsilon_le w,
    alphabetDelta_pair (by omega) w,
    fun p y hp hodd hlo hhi hdiv => sparse_word_covers (by omega) w hw hp hodd hlo hhi hdiv⟩⟩

private theorem CoverAlphabet.exists_ruler_word (a : CoverAlphabet) (K : ℕ) :
    ∃ R ≥ 2, ∃ w : Fin R → Fin a.size, ∀ (p r h T x : ℕ),
      p.Prime → p ≠ 2 → 0 < r → h < r →
      (∀ j : Fin R, baseline p K T r (h + j.val) ≤ x) →
      (∀ j : Fin R, 2 * p * (a.maxDelta + 2) ≤ x - baseline p K T r (h + j.val)) →
      (∀ j : Fin R, x - baseline p K T r (h + j.val) < 2 * p * (p - 1)) →
      ¬ p ∣ x → ∀ s : Fin R,
      ∃ j, ∃ c ∈ quadraticSeed p, ∃ d ∈ quadraticSeed p,
        (x : ℤ) = c - d + baseline p K T r (h + j.val) +
          (p : ℤ) * a.delta (w (phaseRotation s j)) + a.epsilon (w (phaseRotation s j)) * (2 * (p : ℤ) ^ 2) := by
  obtain ⟨R, hR, w, hw⟩ := exists_periodic_word (by have := a.size_two; omega)
    K a.delta a.delta_le (fun i => decide (a.epsilon i = 1))
  refine ⟨R, hR, w, ?_⟩
  intro p r h T x hp hodd hr hh hbase hlo hhi hdiv s
  exact ruler_window_cover w K a.delta a.epsilon a.delta_le a.epsilon_le hw a.covers
    hp hodd hr hh hbase hlo hhi hdiv s

/- Separated covering alphabets and tags for the anchor construction. -/

private def phasePolyConstant (C : ℕ) : ℕ := 200 * (16 * (C + 1) ^ 2) ^ 18

private theorem phaseFamilyAll_card_scaled {m C : ℕ} (hm : 1 ≤ m)
    (k : Fin m → ℕ) (hk : ∀ i, k i ≤ C * m ^ 3) :
    (phaseFamilyAll k).card ≤ phasePolyConstant C * m ^ 126 := by
  let D := (C + 1) ^ 2
  let B := 1 + C * m ^ 3 + (C * m ^ 3) ^ 2
  let q := 2 * (m * 2) * (2 * B + 1) + 1
  have hm6 : 1 ≤ m ^ 6 := by simpa using Nat.pow_le_pow_left hm 6
  have hm7 : 1 ≤ m ^ 7 := by simpa using Nat.pow_le_pow_left hm 7
  have hm36 : m ^ 3 ≤ m ^ 6 := Nat.pow_le_pow_right hm (by decide)
  have hD : 1 ≤ D := by
    simpa only [D, one_pow] using Nat.pow_le_pow_left (show 1 ≤ C + 1 by omega) 2
  have hB : B ≤ D * m ^ 6 := by
    calc
      B = 1 + C * m ^ 3 + C ^ 2 * m ^ 6 := by dsimp [B]; rw [mul_pow, ← pow_mul]
      _ ≤ m ^ 6 + C * m ^ 6 + C ^ 2 * m ^ 6 :=
        Nat.add_le_add_right (Nat.add_le_add hm6 (Nat.mul_le_mul_left C hm36)) _
      _ = (1 + C + C ^ 2) * m ^ 6 := by ring
      _ ≤ D * m ^ 6 := Nat.mul_le_mul_right _ (by dsimp [D]; nlinarith)
  have hDm : 1 ≤ D * m ^ 6 := by simpa using Nat.mul_le_mul hD hm6
  have hB' : 2 * B + 1 ≤ 3 * D * m ^ 6 := by
    calc
      2 * B + 1 ≤ 2 * (D * m ^ 6) + D * m ^ 6 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hB) hDm
      _ = _ := by ring
  have hq : q ≤ (16 * D) * m ^ 7 := by
    calc
      q = 4 * m * (2 * B + 1) + 1 := by dsimp [q]; ring
      _ ≤ 4 * m * (3 * D * m ^ 6) + m ^ 7 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hB') hm7
      _ = 12 * D * m ^ 7 + m ^ 7 := by ring
      _ ≤ 12 * D * m ^ 7 + D * m ^ 7 :=
        Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (m ^ 7) hD) _
      _ ≤ (16 * D) * m ^ 7 := by nlinarith
  have hc : (phaseFamilyAll k).card ≤ 2 * (10 * q ^ 9) ^ 2 := phaseFamilyAll_card_le k hk
  have hid (n : ℕ) : 2 * (10 * n ^ 9) ^ 2 = 200 * n ^ 18 := by ring
  calc
    (phaseFamilyAll k).card ≤ 200 * q ^ 18 := by simpa only [hid] using hc
    _ ≤ 200 * ((16 * D) * m ^ 7) ^ 18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 18)
    _ = phasePolyConstant C * m ^ 126 := by
      rw [mul_pow, ← pow_mul]
      exact (mul_assoc 200 ((16 * D) ^ 18) (m ^ 126)).symm

private def scaledIndex (s m : ℕ) (i : Fin m) : ℕ := s * rulerValue m i.val

private theorem scaledIndex_le {s m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    scaledIndex s m i ≤ (3 * s) * m ^ 3 := by
  have hi : i.val ≤ m := i.isLt.le
  have hm3 : m ≤ m ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hm (show 1 ≤ 3 by decide)
  calc
    scaledIndex s m i ≤ s * (m ^ 3 + 2 * m * m ^ 2) := by
      unfold scaledIndex rulerValue
      gcongr
      exact hi.trans hm3
    _ = (3 * s) * m ^ 3 := by ring

private noncomputable def scaledFamily (s m : ℕ) : Finset (Fin m → Finset (Fin 6)) :=
  if m = 0 then ∅ else phaseFamilyAll (scaledIndex s m)

private theorem exists_scaled_phase_word (s : ℕ) :
    ∃ m ≥ 2, ∃ w : Fin m → Fin 6, ∀ v : PhaseBox, ∀ t : Fin 2,
      ∃ i, w i = phaseChoice (scaledIndex s m i) t v := by
  classical
  have hne : ∀ m, ∀ G ∈ scaledFamily s m, ∀ i, (G i).Nonempty := by
    intro m G hG i
    by_cases hm : m = 0
    · simp [scaledFamily, hm] at hG
    · simp only [scaledFamily, hm, ite_false, phaseFamilyAll, mem_biUnion, mem_univ, true_and] at hG
      obtain ⟨t, ht⟩ := hG
      exact phaseFamily_rows_nonempty _ t ht i
  have hc : ∀ m, (scaledFamily s m).card ≤ phasePolyConstant (3 * s) * m ^ 126 := by
    intro m
    by_cases hm : m = 0
    · simp [scaledFamily, hm]
    · simpa only [scaledFamily, hm, ite_false] using
        phaseFamilyAll_card_scaled (by omega : 1 ≤ m) (scaledIndex s m) (scaledIndex_le (by omega))
  obtain ⟨m, hm, w, hw⟩ := exists_hitting_word_of_polynomial_bound (by decide : 1 < 6)
    (scaledFamily s) hne hc 2
  refine ⟨m, hm, w, ?_⟩
  intro v t
  have hmem : phaseMatrix (scaledIndex s m) t v ∈ scaledFamily s m := by
    simp only [scaledFamily, show m ≠ 0 by omega, ite_false, phaseFamilyAll, mem_biUnion,
      mem_univ, true_and]
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, v, rfl⟩⟩
  obtain ⟨i, hi⟩ := hw _ hmem
  exact ⟨i, mem_singleton.mp hi⟩

private def scaledDelta {m : ℕ} (s : ℕ) (w : Fin m → Fin 6) (i : Fin m) : ℕ :=
  2 * scaledIndex s m i + (w i).val / 2

private def scaledMax (s m : ℕ) : ℕ := 6 * s * m ^ 3 + 2

private theorem scaledDelta_le {s m : ℕ} (hm : 1 ≤ m) (w : Fin m → Fin 6) (i : Fin m) :
    scaledDelta s w i ≤ scaledMax s m := by
  have hi := scaledIndex_le (s := s) hm i
  have hw := (w i).isLt
  unfold scaledDelta scaledMax
  nlinarith [show (w i).val / 2 ≤ 2 by omega]

private theorem word_cover_from_index_bound {m M : ℕ} (k : Fin m → ℕ) (w : Fin m → Fin 6)
    (hw : ∀ v : PhaseBox, ∀ t : Fin 2, ∃ i, w i = phaseChoice (k i) t v)
    (hk : ∀ i, k i ≤ M) {p y : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hlower : 2 * p * (M + 2) ≤ y) (hupper : y < 2 * p * (p - 1)) (hdiv : ¬ p ∣ y) :
    ∃ i, ∃ a ∈ quadraticSeed p, ∃ b ∈ quadraticSeed p,
      (y : ℤ) = a - b + (p : ℤ) * ((2 * k i + (w i).val / 2 : ℕ) : ℤ) +
        (alphabetEpsilon w i : ℤ) * (2 * (p : ℤ) ^ 2) := by
  let d := y % p
  let q := y / p
  let Y := q / 2
  let t : Fin 2 := ⟨q % 2, Nat.mod_lt _ (by decide)⟩
  have hp2 : 0 < 2 * p := Nat.mul_pos (by decide) hp.pos
  have hYeq : Y = y / (2 * p) := by
    dsimp [Y, q]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm p 2]
  have hYlo : M + 2 ≤ Y := by
    rw [hYeq]
    apply (Nat.le_div_iff_mul_le hp2).mpr
    nlinarith
  have hY : Y < p := by
    rw [hYeq]
    have h : y / (2 * p) < p - 1 := (Nat.div_lt_iff_lt_mul hp2).mpr (by nlinarith)
    omega
  have hdp : d < p := Nat.mod_lt _ hp.pos
  have hd0 : 0 < d := by
    have hdne : d ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
    omega
  have hkY : ∀ i, k i < Y := fun i => by have := hk i; omega
  have hy : y = d + p * t.val + 2 * p * Y := by
    have hq : q = q % 2 + 2 * (q / 2) := (Nat.mod_add_div q 2).symm
    calc
      y = d + p * q := (Nat.mod_add_div y p).symm
      _ = d + p * (q % 2 + 2 * (q / 2)) := congrArg (fun n => d + p * n) hq
      _ = _ := by dsimp [t, Y]; ring
  obtain ⟨i, a, ha, b, hb, he⟩ := phase_word_covers_decomposed k w hw hp hodd hd0 hdp hY hkY t
  refine ⟨i, a, ha, b, hb, ?_⟩
  have hyZ : (y : ℤ) = (d : ℤ) + (p : ℤ) * t.val + 2 * p * Y := by exact_mod_cast hy
  exact hyZ.trans he

private theorem scaledDelta_gap {G s m : ℕ} (hm : 1 ≤ m) (hs : G + 4 < 2 * s)
    (w : Fin m → Fin 6) (i j k l : Fin m)
    (hne : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    (G : ℤ) < |((scaledDelta s w i : ℤ) + scaledDelta s w j) -
      ((scaledDelta s w k : ℤ) + scaledDelta s w l)| := by
  let q : ℤ := (rulerValue m i.val : ℤ) + rulerValue m j.val -
    ((rulerValue m k.val : ℤ) + rulerValue m l.val)
  let e : ℤ := (((w i).val / 2 : ℕ) : ℤ) + ((w j).val / 2 : ℕ) -
    ((((w k).val / 2 : ℕ) : ℤ) + ((w l).val / 2 : ℕ))
  have hq : q ≠ 0 := by
    intro hq0
    have hbase : rulerValue m i.val + rulerValue m j.val = rulerValue m k.val + rulerValue m l.val := by
      dsimp [q] at hq0
      omega
    rcases rulerValue_pair (by omega) i.isLt j.isLt k.isLt l.isLt hbase with h | h
    · exact hne (Or.inl ⟨Fin.ext h.1, Fin.ext h.2⟩)
    · exact hne (Or.inr ⟨Fin.ext h.1, Fin.ext h.2⟩)
  have he : -4 ≤ e ∧ e ≤ 4 := by
    have hi := (w i).isLt
    have hj := (w j).isLt
    have hk := (w k).isLt
    have hl := (w l).isLt
    dsimp [e]
    omega
  have hdiff : ((scaledDelta s w i : ℤ) + scaledDelta s w j) -
      ((scaledDelta s w k : ℤ) + scaledDelta s w l) = 2 * (s : ℤ) * q + e := by
    dsimp [scaledDelta, scaledIndex, q, e]
    ring
  rw [hdiff]
  by_contra! h
  have hb := abs_le.mp h
  have hsZ : (G : ℤ) + 4 < 2 * (s : ℤ) := by exact_mod_cast hs
  rcases (show q ≤ -1 ∨ 1 ≤ q by omega) with hneg | hpos
  · have hp := mul_le_mul_of_nonneg_left hneg (show 0 ≤ 2 * (s : ℤ) by positivity)
    nlinarith
  · have hp := mul_le_mul_of_nonneg_left hpos (show 0 ≤ 2 * (s : ℤ) by positivity)
    nlinarith

private def SeparatedAlphabet (G : ℕ) : Type :=
  PSigma (fun (toCoverAlphabet : CoverAlphabet) => ∀ i j k l, ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
    (G : ℤ) < |((toCoverAlphabet.delta i : ℤ) + toCoverAlphabet.delta j) - ((toCoverAlphabet.delta k : ℤ) + toCoverAlphabet.delta l)|)
private def SeparatedAlphabet.toCoverAlphabet {G : ℕ} (self : SeparatedAlphabet G) :
    CoverAlphabet := self.1
private theorem SeparatedAlphabet.gap_lt {G : ℕ} (self : SeparatedAlphabet G) :
    ∀ i j k l, ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
    (G : ℤ) < |(((self.toCoverAlphabet).delta i : ℤ) + (self.toCoverAlphabet).delta j) - (((self.toCoverAlphabet).delta k : ℤ) + (self.toCoverAlphabet).delta l)| := self.2


/-- The covering alphabet can have arbitrarily separated nontrivial pair sums. -/
private theorem exists_separatedAlphabet (G : ℕ) : Nonempty (SeparatedAlphabet G) := by
  let s := G + 4
  obtain ⟨m, hm, w, hw⟩ := exists_scaled_phase_word s
  have hs : G + 4 < 2 * s := by dsimp [s]; omega
  have hgap := scaledDelta_gap (by omega : 1 ≤ m) hs w
  have hpairs : ∀ i j k l, scaledDelta s w i + scaledDelta s w j = scaledDelta s w k + scaledDelta s w l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    intro i j k l heq
    by_contra hne
    have hg := hgap i j k l hne
    have hz : ((scaledDelta s w i : ℤ) + scaledDelta s w j) -
        ((scaledDelta s w k : ℤ) + scaledDelta s w l) = 0 := by
      have hc := congrArg (fun n : ℕ => (n : ℤ)) heq
      push_cast at hc
      linarith
    rw [hz, abs_zero] at hg
    exact (not_lt_of_ge (Int.natCast_nonneg G)) hg
  have hindex : ∀ i, scaledIndex s m i ≤ scaledMax s m := by
    intro i
    have hi := scaledIndex_le (s := s) (by omega : 1 ≤ m) i
    unfold scaledMax
    nlinarith
  exact ⟨⟨⟨m,
    hm,
    scaledDelta s w,
    alphabetEpsilon w,
    scaledMax s m,
    scaledDelta_le (by omega) w,
    alphabetEpsilon_le w,
    hpairs,
    fun p y hp hodd hlo hhi hdiv => by
      simpa only [scaledDelta] using word_cover_from_index_bound (scaledIndex s m) w hw hindex hp hodd hlo hhi hdiv⟩, hgap⟩⟩


private def deltaDiff (a : CoverAlphabet) (i j k l : Fin a.size) : ℤ :=
  (a.delta i : ℤ) + a.delta j - ((a.delta k : ℤ) + a.delta l)

private def epsilonDiff (a : CoverAlphabet) (i j k l : Fin a.size) : ℤ :=
  (a.epsilon i : ℤ) + a.epsilon j - ((a.epsilon k : ℤ) + a.epsilon l)

private def tag {K : ℕ} (a : CoverAlphabet) (p : ℕ) (i : Fin a.size) : ZMod K :=
  (a.delta i : ZMod K) + 2 * (p : ZMod K) * (a.epsilon i : ZMod K)

private def TagPairUnique (K p : ℕ) (a : CoverAlphabet) : Prop :=
  ∀ i j k l, tag (K := K) a p i + tag a p j = tag a p k + tag a p l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

private theorem deltaDiff_abs_le (a : CoverAlphabet) (i j k l : Fin a.size) :
    |deltaDiff a i j k l| ≤ 2 * (a.maxDelta : ℤ) := by
  have hi := a.delta_le i
  have hj := a.delta_le j
  have hk := a.delta_le k
  have hl := a.delta_le l
  apply abs_le.mpr
  unfold deltaDiff
  constructor <;> omega

private theorem epsilonDiff_abs_le (a : CoverAlphabet) (i j k l : Fin a.size) :
    |epsilonDiff a i j k l| ≤ 2 := by
  have hi := a.epsilon_le i
  have hj := a.epsilon_le j
  have hk := a.epsilon_le k
  have hl := a.epsilon_le l
  apply abs_le.mpr
  unfold epsilonDiff
  constructor <;> omega

private theorem deltaDiff_ne_zero (a : CoverAlphabet) (i j k l : Fin a.size)
    (hne : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) : deltaDiff a i j k l ≠ 0 := by
  intro h
  have heq : a.delta i + a.delta j = a.delta k + a.delta l := by
    unfold deltaDiff at h
    omega
  exact hne (a.pair_unique i j k l heq)

private theorem tag_collision_divides {K p : ℕ} (a : CoverAlphabet) (i j k l : Fin a.size)
    (h : tag (K := K) a p i + tag a p j = tag a p k + tag a p l) :
    (K : ℤ) ∣ deltaDiff a i j k l + 2 * (p : ℤ) * epsilonDiff a i j k l := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mp
  unfold tag at h
  unfold deltaDiff epsilonDiff
  push_cast
  linear_combination h

private theorem int_eq_zero_of_dvd_abs_lt {K : ℕ} {z : ℤ} (hdvd : (K : ℤ) ∣ z)
    (habs : |z| < (K : ℤ)) : z = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  have hz : (z.natAbs : ℤ) < K := by simpa only [Int.natCast_natAbs] using habs
  have h : z.natAbs < K := by exact_mod_cast hz
  simpa using h

/-- Two separated alphabets cannot both have a tag collision at the same residue. -/
private theorem one_of_two_tag_unique (a : CoverAlphabet) (b : SeparatedAlphabet (4 * a.maxDelta))
    {K : ℕ} (hK : 4 * (a.maxDelta + b.toCoverAlphabet.maxDelta) < K) (p : ℕ) :
    TagPairUnique K p a ∨ TagPairUnique K p b.toCoverAlphabet := by
  classical
  by_contra hboth
  obtain ⟨ha, hb⟩ := not_or.mp hboth
  simp only [TagPairUnique, not_forall] at ha hb
  obtain ⟨i₁, j₁, k₁, l₁, h₁, hn₁⟩ := ha
  obtain ⟨i₂, j₂, k₂, l₂, h₂, hn₂⟩ := hb
  let d₁ := deltaDiff a i₁ j₁ k₁ l₁
  let d₂ := deltaDiff b.toCoverAlphabet i₂ j₂ k₂ l₂
  let e₁ := epsilonDiff a i₁ j₁ k₁ l₁
  let e₂ := epsilonDiff b.toCoverAlphabet i₂ j₂ k₂ l₂
  have hd₁ : |d₁| ≤ 2 * (a.maxDelta : ℤ) := deltaDiff_abs_le _ _ _ _ _
  have hd₂ : |d₂| ≤ 2 * (b.toCoverAlphabet.maxDelta : ℤ) := deltaDiff_abs_le _ _ _ _ _
  have he₁ : |e₁| ≤ 2 := epsilonDiff_abs_le _ _ _ _ _
  have he₂ : |e₂| ≤ 2 := epsilonDiff_abs_le _ _ _ _ _
  have hz₁ : (K : ℤ) ∣ d₁ + 2 * (p : ℤ) * e₁ := tag_collision_divides _ _ _ _ _ h₁
  have hz₂ : (K : ℤ) ∣ d₂ + 2 * (p : ℤ) * e₂ := tag_collision_divides _ _ _ _ _ h₂
  have hKZ : 4 * ((a.maxDelta : ℤ) + b.toCoverAlphabet.maxDelta) < K := by exact_mod_cast hK
  have he₁ne : e₁ ≠ 0 := by
    intro he
    rw [he, mul_zero, add_zero] at hz₁
    have hzero := int_eq_zero_of_dvd_abs_lt hz₁ (lt_of_le_of_lt hd₁ (by omega))
    exact deltaDiff_ne_zero a i₁ j₁ k₁ l₁ hn₁ hzero
  have hcrossdvd : (K : ℤ) ∣ e₂ * d₁ - e₁ * d₂ := by
    have h := dvd_sub (Dvd.dvd.mul_left hz₁ e₂) (Dvd.dvd.mul_left hz₂ e₁)
    have e : e₂ * d₁ - e₁ * d₂ = e₂ * (d₁ + 2 * (p : ℤ) * e₁) - e₁ * (d₂ + 2 * (p : ℤ) * e₂) := by
      ring
    rw [e]
    exact h
  have hcrossbound : |e₂ * d₁ - e₁ * d₂| ≤ 4 * ((a.maxDelta : ℤ) + b.toCoverAlphabet.maxDelta) := by
    calc
      |e₂ * d₁ - e₁ * d₂| ≤ |e₂ * d₁| + |e₁ * d₂| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (e₂ * d₁) (-(e₁ * d₂))
      _ = |e₂| * |d₁| + |e₁| * |d₂| := by rw [abs_mul, abs_mul]
      _ ≤ 2 * (2 * (a.maxDelta : ℤ)) + 2 * (2 * (b.toCoverAlphabet.maxDelta : ℤ)) := by
        exact add_le_add (mul_le_mul he₂ hd₁ (abs_nonneg _) (by positivity))
          (mul_le_mul he₁ hd₂ (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hcross := int_eq_zero_of_dvd_abs_lt hcrossdvd (lt_of_le_of_lt hcrossbound hKZ)
  have hprod : |e₁| * |d₂| = |e₂| * |d₁| := by
    have h : e₁ * d₂ = e₂ * d₁ := by omega
    simpa only [abs_mul] using congrArg abs h
  have he₁pos : 1 ≤ |e₁| := by have := abs_pos.mpr he₁ne; omega
  have hlo : |d₂| ≤ |e₁| * |d₂| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he₁pos (abs_nonneg d₂)
  have hhi : |e₂| * |d₁| ≤ 4 * (a.maxDelta : ℤ) := by
    have h := mul_le_mul he₂ hd₁ (abs_nonneg _) (by positivity : (0 : ℤ) ≤ 2)
    nlinarith
  have hgap0 : ((4 * a.maxDelta : ℕ) : ℤ) < |d₂| := b.gap_lt i₂ j₂ k₂ l₂ hn₂
  have hgap : 4 * (a.maxDelta : ℤ) < |d₂| := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hgap0
  linarith


private theorem exists_sumfree_translate {K b : ℕ} (hK : b ^ 3 < K) (v : Fin b → ZMod K) :
    ∃ T : ZMod K, ∀ i j k, (T + v i) + (T + v j) ≠ T + v k := by
  classical
  let : NeZero K := ⟨by omega⟩
  let bad : Finset (ZMod K) := (univ : Finset ((Fin b × Fin b) × Fin b)).image
    (fun q => v q.2 - v q.1.1 - v q.1.2)
  have hbad : bad.card ≤ b ^ 3 := by
    have h := card_image_le (s := (univ : Finset ((Fin b × Fin b) × Fin b)))
      (f := fun q => v q.2 - v q.1.1 - v q.1.2)
    simpa only [card_univ, Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero, mul_one, one_mul] using h
  have hout : ∃ T : ZMod K, T ∉ bad := by
    by_contra! h
    have hs : (univ : Finset (ZMod K)) ⊆ bad := fun T _ => h T
    have hc := card_le_card hs
    have hcard : (univ : Finset (ZMod K)).card = K := by simp
    rw [hcard] at hc
    omega
  obtain ⟨T, hT⟩ := hout
  refine ⟨T, ?_⟩
  intro i j k h
  apply hT
  apply mem_image.mpr
  refine ⟨((i, j), k), mem_univ _, ?_⟩
  linear_combination -h

private def anchorOffset (a : CoverAlphabet) (p T : ℕ) (i : Fin a.size) : ℕ :=
  4 * p + T + a.delta i + 2 * p * a.epsilon i

private def TagWitness (a : CoverAlphabet) (K p : ℕ) : Type :=
  PSigma (fun (shift : ℕ) => 
  PSigma (fun (shift_lt : shift < K) => 
  PSigma (fun (pairs : ∀ i j k l,
    (anchorOffset a p shift i : ZMod K) + anchorOffset a p shift j =
      (anchorOffset a p shift k : ZMod K) + anchorOffset a p shift l →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k)) => ∀ i j k, (anchorOffset a p shift i : ZMod K) + anchorOffset a p shift j ≠
    (anchorOffset a p shift k : ZMod K))))
private def TagWitness.shift {a : CoverAlphabet} {K p : ℕ} (self : TagWitness a K p) :
    ℕ := self.1
private theorem TagWitness.shift_lt {a : CoverAlphabet} {K p : ℕ} (self : TagWitness a K p) :
    (self.shift) < K := self.2.1
private theorem TagWitness.pairs {a : CoverAlphabet} {K p : ℕ} (self : TagWitness a K p) :
    ∀ i j k l,
    (anchorOffset a p (self.shift) i : ZMod K) + anchorOffset a p (self.shift) j =
      (anchorOffset a p (self.shift) k : ZMod K) + anchorOffset a p (self.shift) l →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k) := self.2.2.1
private theorem TagWitness.sum_free {a : CoverAlphabet} {K p : ℕ} (self : TagWitness a K p) :
    ∀ i j k, (anchorOffset a p (self.shift) i : ZMod K) + anchorOffset a p (self.shift) j ≠
    (anchorOffset a p (self.shift) k : ZMod K) := self.2.2.2


private theorem exists_tagWitness {K p : ℕ} (a : CoverAlphabet) (hK : a.size ^ 3 < K)
    (hpairs : TagPairUnique K p a) : Nonempty (TagWitness a K p) := by
  let : NeZero K := ⟨by have := a.size_two; omega⟩
  obtain ⟨T, hT⟩ := exists_sumfree_translate hK (tag (K := K) a p)
  let shift := (T - 4 * (p : ZMod K)).val
  have hshift : (shift : ZMod K) = T - 4 * (p : ZMod K) := ZMod.natCast_zmod_val _
  have hoff (i : Fin a.size) : (anchorOffset a p shift i : ZMod K) = T + tag a p i := by
    unfold anchorOffset tag
    push_cast
    rw [hshift]
    ring
  refine ⟨⟨shift, ZMod.val_lt _, ?_, ?_⟩⟩
  · intro i j k l h
    apply hpairs i j k l
    simp only [hoff] at h
    linear_combination h
  · intro i j k
    simpa only [hoff] using hT i j k

private theorem exists_two_tagged_alphabets :
    ∃ a b : CoverAlphabet, ∃ K : ℕ, 0 < K ∧
      ∀ p : ℕ, Nonempty (TagWitness a K p) ∨ Nonempty (TagWitness b K p) := by
  obtain ⟨a⟩ := exists_coverAlphabet
  obtain ⟨b⟩ := exists_separatedAlphabet (4 * a.maxDelta)
  let K := 4 * (a.maxDelta + b.toCoverAlphabet.maxDelta) + a.size ^ 3 + b.toCoverAlphabet.size ^ 3 + 1
  have hK : 4 * (a.maxDelta + b.toCoverAlphabet.maxDelta) < K := by dsimp [K]; omega
  have hKa : a.size ^ 3 < K := by dsimp [K]; omega
  have hKb : b.toCoverAlphabet.size ^ 3 < K := by dsimp [K]; omega
  refine ⟨a, b.toCoverAlphabet, K, by dsimp [K]; omega, ?_⟩
  intro p
  rcases one_of_two_tag_unique a b hK p with ha | hb
  · exact Or.inl (exists_tagWitness a hKa ha)
  · exact Or.inr (exists_tagWitness b.toCoverAlphabet hKb hb)

private theorem anchorRuler_pair {r i j k l : ℕ} (hr : r.Prime) (hodd : r ≠ 2)
    (hi : i < r) (hj : j < r) (hk : k < r) (hl : l < r)
    (h : anchorRuler r i + anchorRuler r j = anchorRuler r k + anchorRuler r l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hqi := Nat.mod_lt (i ^ 2) hr.pos
  have hqj := Nat.mod_lt (j ^ 2) hr.pos
  have hqk := Nat.mod_lt (k ^ 2) hr.pos
  have hql := Nat.mod_lt (l ^ 2) hr.pos
  have hf : 2 * r * (i + j) + (i ^ 2 % r + j ^ 2 % r) =
      2 * r * (k + l) + (k ^ 2 % r + l ^ 2 % r) := by
    unfold anchorRuler at h
    nlinarith
  have hq : i ^ 2 % r + j ^ 2 % r = k ^ 2 % r + l ^ 2 % r := by
    have he := congrArg (fun n => n % (2 * r)) hf
    simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : i ^ 2 % r + j ^ 2 % r < 2 * r),
      Nat.mod_eq_of_lt (by omega : k ^ 2 % r + l ^ 2 % r < 2 * r)] using he
  have hs : i + j = k + l := by nlinarith [hr.pos]
  apply quadraticMark_pair hr hodd hi hj hk hl
  unfold quadraticMark
  nlinarith

private theorem anchorRuler_step {r h : ℕ} (hr : 0 < r) :
    r < anchorRuler r (h + 1) - anchorRuler r h ∧
      anchorRuler r (h + 1) - anchorRuler r h < 3 * r := by
  have hq := Nat.mod_lt (h ^ 2) hr
  have hq' := Nat.mod_lt ((h + 1) ^ 2) hr
  unfold anchorRuler
  simp only [Nat.mul_add, mul_one]
  constructor <;> omega

private theorem anchorRuler_strictMono {r : ℕ} (hr : 0 < r) : StrictMono (anchorRuler r) := by
  apply strictMono_nat_of_lt_succ
  intro h
  have := (anchorRuler_step (h := h) hr).1
  omega

private def anchorFactor (a : CoverAlphabet) (p K T r : ℕ) (labels : ℕ → Fin a.size) (h : ℕ) : ℕ :=
  K * anchorRuler r h + anchorOffset a p T (labels h)

private def anchor (a : CoverAlphabet) (p K T r : ℕ) (labels : ℕ → Fin a.size) (h : ℕ) : ℕ :=
  p * anchorFactor a p K T r labels h

private theorem anchor_eq_baseline (a : CoverAlphabet) (p K T r : ℕ)
    (labels : ℕ → Fin a.size) (h : ℕ) :
    anchor a p K T r labels h = baseline p K T r h +
      p * a.delta (labels h) + a.epsilon (labels h) * (2 * p ^ 2) := by
  unfold anchor anchorFactor anchorOffset baseline baseQuotient
  ring

private theorem anchorFactor_pair {a : CoverAlphabet} {K p r : ℕ} (ht : TagWitness a K p)
    (hK : 0 < K) (hr : r.Prime) (hodd : r ≠ 2) (labels : ℕ → Fin a.size)
    {i j k l : ℕ} (hi : i < r) (hj : j < r) (hk : k < r) (hl : l < r)
    (h : anchorFactor a p K ht.shift r labels i + anchorFactor a p K ht.shift r labels j =
      anchorFactor a p K ht.shift r labels k + anchorFactor a p K ht.shift r labels l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hm := congrArg (fun n : ℕ => (n : ZMod K)) h
  simp only [anchorFactor, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    zero_add] at hm
  have ho : anchorOffset a p ht.shift (labels i) + anchorOffset a p ht.shift (labels j) =
      anchorOffset a p ht.shift (labels k) + anchorOffset a p ht.shift (labels l) := by
    rcases ht.pairs _ _ _ _ hm with he | he
    · simp only [he.1, he.2]
    · simp only [he.1, he.2, add_comm]
  have hrul : anchorRuler r i + anchorRuler r j = anchorRuler r k + anchorRuler r l := by
    unfold anchorFactor at h
    nlinarith
  exact anchorRuler_pair hr hodd hi hj hk hl hrul

private theorem anchorFactor_sum_ne {a : CoverAlphabet} {K p r : ℕ} (ht : TagWitness a K p)
    (labels : ℕ → Fin a.size) (i j k : ℕ) :
    anchorFactor a p K ht.shift r labels i + anchorFactor a p K ht.shift r labels j ≠
      anchorFactor a p K ht.shift r labels k := by
  intro h
  have hm := congrArg (fun n : ℕ => (n : ZMod K)) h
  simp only [anchorFactor, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    zero_add] at hm
  exact ht.sum_free _ _ _ hm

private def anchorSet (a : CoverAlphabet) (p K T r H : ℕ) (labels : ℕ → Fin a.size) : Finset ℕ :=
  (range (H + 1)).image (anchor a p K T r labels)

private theorem anchorSet_isSidon {a : CoverAlphabet} {K p r H : ℕ} (ht : TagWitness a K p)
    (hK : 0 < K) (hp : 0 < p) (hr : r.Prime) (hodd : r ≠ 2) (hH : H < r)
    (labels : ℕ → Fin a.size) :
    IsSidon (anchorSet a p K ht.shift r H labels : Set ℕ) := by
  intro x hx y hy z hz w hw h
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hw
  have hf : anchorFactor a p K ht.shift r labels i + anchorFactor a p K ht.shift r labels k =
      anchorFactor a p K ht.shift r labels j + anchorFactor a p K ht.shift r labels l := by
    unfold anchor at h
    nlinarith
  rcases anchorFactor_pair ht hK hr hodd labels (by have := mem_range.mp hi; omega)
    (by have := mem_range.mp hk; omega) (by have := mem_range.mp hj; omega)
    (by have := mem_range.mp hl; omega) hf with he | he
  · exact Or.inl ⟨congrArg _ he.1, congrArg _ he.2⟩
  · exact Or.inr ⟨congrArg _ he.1, congrArg _ he.2⟩

private theorem sidon_union_of_sum_separation {C A : Set ℕ}
    (hC : IsSidon C) (hA : IsSidon A)
    (hCCCA : ∀ c ∈ C, ∀ d ∈ C, ∀ e ∈ C, ∀ a ∈ A, c + d ≠ e + a)
    (hCCAA : ∀ c ∈ C, ∀ d ∈ C, ∀ a ∈ A, ∀ b ∈ A, c + d ≠ a + b)
    (hCA : ∀ c ∈ C, ∀ a ∈ A, ∀ d ∈ C, ∀ b ∈ A,
      c + a = d + b → c = d ∧ a = b)
    (hAACA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ C, ∀ d ∈ A, a + b ≠ c + d) :
    IsSidon (C ∪ A) := by
  intro x hx y hy z hz w hw h
  rcases hx with hx | hx <;> rcases hz with hz | hz <;>
    rcases hy with hy | hy <;> rcases hw with hw | hw
  · exact hC x hx y hy z hz w hw h
  · exact (hCCCA x hx z hz y hy w hw h).elim
  · exact (hCCCA x hx z hz w hw y hy (by simpa [add_comm] using h)).elim
  · exact (hCCAA x hx z hz y hy w hw h).elim
  · exact (hCCCA y hy w hw x hx z hz h.symm).elim
  · exact Or.inl (hCA x hx z hz y hy w hw h)
  · exact Or.inr (hCA x hx z hz w hw y hy (by simpa [add_comm] using h))
  · exact (hAACA y hy w hw x hx z hz h.symm).elim
  · exact (hCCCA y hy w hw z hz x hx (by simpa [add_comm] using h.symm)).elim
  · have he := hCA z hz x hx y hy w hw (by simpa [add_comm] using h)
    exact Or.inr ⟨he.2, he.1⟩
  · have he := hCA z hz x hx w hw y hy (by simpa [add_comm] using h)
    exact Or.inl ⟨he.2, he.1⟩
  · exact (hAACA y hy w hw z hz x hx (by simpa [add_comm] using h.symm)).elim
  · exact (hCCAA y hy w hw x hx z hz h.symm).elim
  · exact (hAACA x hx z hz y hy w hw h).elim
  · exact (hAACA x hx z hz w hw y hy (by simpa [add_comm] using h)).elim
  · exact hA x hx y hy z hz w hw h

private theorem quadraticSeed_lt {p c : ℕ} (hc : c ∈ quadraticSeed p) : c < 2 * p ^ 2 := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
  exact quadraticMark_lt (mem_range.mp ht)

private theorem quadraticSeed_mod_inj {p c d : ℕ} (hc : c ∈ quadraticSeed p)
    (hd : d ∈ quadraticSeed p) (he : c % p = d % p) : c = d := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
  have ht' := mem_range.mp ht
  have hu' := mem_range.mp hu
  have het : t = u := by
    simpa [quadraticMark, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt ht',
      Nat.mod_eq_of_lt hu'] using he
  rw [het]

private theorem quadraticSeed_divisible_zero {p c : ℕ} (hc : c ∈ quadraticSeed p)
    (hd : p ∣ c) : c = 0 := by
  have hp : 0 < p := by
    obtain ⟨t, ht, _⟩ := mem_image.mp hc
    have := mem_range.mp ht
    omega
  apply quadraticSeed_mod_inj hc (show 0 ∈ quadraticSeed p by
    exact mem_image.mpr ⟨0, mem_range.mpr hp, by simp [quadraticMark]⟩)
  simp [Nat.mod_eq_zero_of_dvd hd]

private theorem anchor_dvd (a : CoverAlphabet) (p K T r : ℕ)
    (labels : ℕ → Fin a.size) (h : ℕ) : p ∣ anchor a p K T r labels h := by
  exact dvd_mul_right _ _

private theorem anchor_lower (a : CoverAlphabet) (p K T r : ℕ)
    (labels : ℕ → Fin a.size) (h : ℕ) : 4 * p ^ 2 ≤ anchor a p K T r labels h := by
  unfold anchor anchorFactor anchorOffset
  calc
    4 * p ^ 2 = p * (4 * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left p (by omega)

private theorem anchorSet_dvd {a : CoverAlphabet} {p K T r H c : ℕ}
    {labels : ℕ → Fin a.size} (hc : c ∈ anchorSet a p K T r H labels) : p ∣ c := by
  obtain ⟨h, _, rfl⟩ := mem_image.mp hc
  exact anchor_dvd _ _ _ _ _ _ _

private theorem anchorSet_lower {a : CoverAlphabet} {p K T r H c : ℕ}
    {labels : ℕ → Fin a.size} (hc : c ∈ anchorSet a p K T r H labels) :
    4 * p ^ 2 ≤ c := by
  obtain ⟨h, _, rfl⟩ := mem_image.mp hc
  exact anchor_lower _ _ _ _ _ _ _

private theorem seed_anchor_union_isSidon {a : CoverAlphabet} {K p r H : ℕ} (ht : TagWitness a K p)
    (hK : 0 < K) (hp : p.Prime) (hpodd : p ≠ 2) (hr : r.Prime) (hrodd : r ≠ 2)
    (hH : H < r) (labels : ℕ → Fin a.size) :
    IsSidon ((quadraticSeed p ∪ anchorSet a p K ht.shift r H labels : Finset ℕ) : Set ℕ) := by
  rw [coe_union]
  apply sidon_union_of_sum_separation (quadraticSeed_isSidon hp hpodd)
    (anchorSet_isSidon ht hK hp.pos hr hrodd hH labels)
  · intro c hc d hd e _ b hb h
    have := quadraticSeed_lt hc
    have := quadraticSeed_lt hd
    have := anchorSet_lower hb
    omega
  · intro c hc d hd b hb e he h
    have := quadraticSeed_lt hc
    have := quadraticSeed_lt hd
    have := anchorSet_lower hb
    omega
  · intro c hc b hb d hd e he h
    have hm := congrArg (fun n => n % p) h
    have hmod : c % p = d % p := by
      simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd (anchorSet_dvd hb),
        Nat.mod_eq_zero_of_dvd (anchorSet_dvd he)] using hm
    have hcd := quadraticSeed_mod_inj hc hd hmod
    exact ⟨hcd, by omega⟩
  · intro b hb e he c hc d hd h
    have hdiv : p ∣ c := by
      have hs := dvd_add (anchorSet_dvd hb) (anchorSet_dvd he)
      rw [h] at hs
      exact (Nat.dvd_add_iff_left (anchorSet_dvd hd)).mpr hs
    have hzero := quadraticSeed_divisible_zero hc hdiv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp he
    obtain ⟨k, _, rfl⟩ := mem_image.mp hd
    apply anchorFactor_sum_ne ht labels i j k
    unfold anchor at h
    rw [hzero, zero_add] at h
    nlinarith [hp.pos]

/- Placing a periodic family of tagged anchors in a finite interval. -/

private theorem bounded_steps {B : ℕ → ℕ} {D : ℕ}
    (hs : ∀ h, B (h + 1) ≤ B h + D) (h j : ℕ) :
    B (h + j) ≤ B h + j * D := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hi := hs (h + j)
    simp only [← Nat.add_assoc, Nat.add_mul, one_mul]
    omega

private theorem exists_recent_window {B : ℕ → ℕ} {D R H J x : ℕ}
    (hB : Monotone B) (hstep : ∀ h, B (h + 1) ≤ B h + D)
    (hR : 1 ≤ R) (hRH : R - 1 ≤ H)
    (hlo : B (R - 1) + J ≤ x) (hhi : x < B H + J) :
    ∃ h, h + R ≤ H + 1 ∧ ∀ j : Fin R,
      B (h + j.val) ≤ x ∧ J ≤ x - B (h + j.val) ∧
      x - B (h + j.val) < J + R * D := by
  let P := fun h => B h + J ≤ x
  let t := Nat.findGreatest P H
  have htH : t ≤ H := Nat.findGreatest_le H
  have hRP : P (R - 1) := hlo
  have htR : R - 1 ≤ t := Nat.le_findGreatest hRH hRP
  have htP : P t := Nat.findGreatest_spec hRH hRP
  have htlt : t < H := by
    by_contra! hh
    have he : t = H := by omega
    rw [he] at htP
    exact (not_le_of_gt hhi) htP
  have hnext : x < B (t + 1) + J := by
    have hn := Nat.findGreatest_is_greatest (P := P) (n := H) (k := t + 1)
      (by omega) (by omega)
    dsimp [P] at hn
    omega
  refine ⟨t + 1 - R, by omega, ?_⟩
  intro j
  have hjt : t + 1 - R + j.val ≤ t := by have := j.isLt; omega
  have hjB := hB hjt
  have hgap := bounded_steps hstep (t + 1 - R + j.val) (R - j.val)
  have hsum : t + 1 - R + j.val + (R - j.val) = t + 1 := by
    have := j.isLt
    omega
  rw [hsum] at hgap
  have hmul : (R - j.val) * D ≤ R * D := Nat.mul_le_mul_right D (Nat.sub_le _ _)
  dsimp [P] at htP
  omega

private theorem baseline_strictMono {p K r T : ℕ} (hp : 0 < p) (hK : 0 < K) (hr : 0 < r) :
    StrictMono (baseline p K T r) := by
  intro i j hij
  have ha := anchorRuler_strictMono hr hij
  unfold baseline baseQuotient
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ha hK) _) _) hp

private theorem baseline_step {p K r T : ℕ} (hr : 0 < r) (h : ℕ) :
    baseline p K T r (h + 1) ≤ baseline p K T r h + 3 * K * p * r := by
  have hs := anchorRuler_step (h := h) hr
  have hlo : anchorRuler r h ≤ anchorRuler r (h + 1) :=
    (anchorRuler_strictMono hr).monotone (Nat.le_succ h)
  have hi : anchorRuler r (h + 1) ≤ anchorRuler r h + 3 * r := by omega
  have hm := Nat.mul_le_mul_left (p * K) hi
  unfold baseline baseQuotient
  nlinarith

private def periodicLabels {a : CoverAlphabet} {R : ℕ} (hR : 0 < R)
    (w : Fin R → Fin a.size) (h : ℕ) : Fin a.size := w ⟨h % R, Nat.mod_lt h hR⟩

private theorem periodicLabels_rotation {a : CoverAlphabet} {R : ℕ} (hR : 0 < R)
    (w : Fin R → Fin a.size) (h : ℕ) (j : Fin R) :
    periodicLabels hR w (h + j.val) = w (phaseRotation ⟨h % R, Nat.mod_lt h hR⟩ j) := by
  change w ⟨(h + j.val) % R, _⟩ = w (phaseRotation ⟨h % R, _⟩ j)
  apply congrArg w
  apply Fin.ext
  exact (rotation_mod_value hR h j).symm

private theorem difference_blocks_insertion {S : Finset ℕ} {x a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hx : x ∉ S)
    (h : (x : ℤ) = a - b + c) : ¬ IsSidon ((S : Set ℕ) ∪ {x}) := by
  intro hs
  have hid : x + b = a + c := by omega
  rcases hs x (Or.inr (Set.mem_singleton _)) a (Or.inl ha)
    b (Or.inl hb) c (Or.inl hc) hid with he | he
  · exact hx (he.1 ▸ ha)
  · exact hx (he.1 ▸ hc)

private def CoverScheme (a : CoverAlphabet) (K : ℕ) : Type :=
  PSigma (fun (period : ℕ) => 
  PSigma (fun (period_two : 2 ≤ period) => 
  PSigma (fun (word : Fin period → Fin a.size) => ∀ (p r h T x : ℕ), p.Prime → p ≠ 2 → 0 < r → h < r →
    (∀ j : Fin period, baseline p K T r (h + j.val) ≤ x) →
    (∀ j : Fin period, 2 * p * (a.maxDelta + 2) ≤ x - baseline p K T r (h + j.val)) →
    (∀ j : Fin period, x - baseline p K T r (h + j.val) < 2 * p * (p - 1)) →
    ¬ p ∣ x → ∀ s : Fin period,
    ∃ j, ∃ c ∈ quadraticSeed p, ∃ d ∈ quadraticSeed p,
      (x : ℤ) = c - d + baseline p K T r (h + j.val) +
        (p : ℤ) * a.delta (word (phaseRotation s j)) +
        a.epsilon (word (phaseRotation s j)) * (2 * (p : ℤ) ^ 2))))
private def CoverScheme.period {a : CoverAlphabet} {K : ℕ} (self : CoverScheme a K) :
    ℕ := self.1
private theorem CoverScheme.period_two {a : CoverAlphabet} {K : ℕ} (self : CoverScheme a K) :
    2 ≤ (self.period) := self.2.1
private def CoverScheme.word {a : CoverAlphabet} {K : ℕ} (self : CoverScheme a K) :
    Fin (self.period) → Fin a.size := self.2.2.1
private theorem CoverScheme.cover {a : CoverAlphabet} {K : ℕ} (self : CoverScheme a K) :
    ∀ (p r h T x : ℕ), p.Prime → p ≠ 2 → 0 < r → h < r →
    (∀ j : Fin (self.period), baseline p K T r (h + j.val) ≤ x) →
    (∀ j : Fin (self.period), 2 * p * (a.maxDelta + 2) ≤ x - baseline p K T r (h + j.val)) →
    (∀ j : Fin (self.period), x - baseline p K T r (h + j.val) < 2 * p * (p - 1)) →
    ¬ p ∣ x → ∀ s : Fin (self.period),
    ∃ j, ∃ c ∈ quadraticSeed p, ∃ d ∈ quadraticSeed p,
      (x : ℤ) = c - d + baseline p K T r (h + j.val) +
        (p : ℤ) * a.delta ((self.word) (phaseRotation s j)) +
        a.epsilon ((self.word) (phaseRotation s j)) * (2 * (p : ℤ) ^ 2) := self.2.2.2


private theorem exists_coverScheme (a : CoverAlphabet) (K : ℕ) : Nonempty (CoverScheme a K) := by
  obtain ⟨R, hR, w, hw⟩ := a.exists_ruler_word K
  exact ⟨⟨R, hR, w, hw⟩⟩

private def CoverScheme.labels {a : CoverAlphabet} {K : ℕ} (s : CoverScheme a K) : ℕ → Fin a.size :=
  periodicLabels (by have := s.period_two; omega) s.word

private def CoverScheme.seed {a : CoverAlphabet} {K : ℕ} (s : CoverScheme a K) (p T r H : ℕ) : Finset ℕ :=
  quadraticSeed p ∪ anchorSet a p K T r H s.labels

private theorem CoverScheme.seed_card {a : CoverAlphabet} {K p T r H : ℕ}
    (s : CoverScheme a K) (hH : H < r) (hrp : r ≤ p) : (s.seed p T r H).card ≤ 2 * p := by
  have hc := card_union_le (quadraticSeed p) (anchorSet a p K T r H s.labels)
  have ha : (anchorSet a p K T r H s.labels).card ≤ H + 1 := by
    exact (card_image_le).trans_eq (card_range _)
  rw [quadraticSeed_card] at hc
  change (quadraticSeed p ∪ anchorSet a p K T r H s.labels).card ≤ 2 * p
  omega

private theorem CoverScheme.blocks_interior {a : CoverAlphabet} {K p r H T x : ℕ}
    (s : CoverScheme a K) (hp : p.Prime) (hodd : p ≠ 2) (hK : 0 < K) (hr : 0 < r)
    (hH : H < r) (hRH : s.period - 1 ≤ H)
    (hwidth : 2 * p * (a.maxDelta + 2) + s.period * (3 * K * p * r) ≤ 2 * p * (p - 1))
    (hlo : baseline p K T r (s.period - 1) + 2 * p * (a.maxDelta + 2) ≤ x)
    (hhi : x < baseline p K T r H + 2 * p * (a.maxDelta + 2))
    (hdiv : ¬ p ∣ x) (hx : x ∉ s.seed p T r H) :
    ¬ IsSidon ((s.seed p T r H : Set ℕ) ∪ {x}) := by
  obtain ⟨h, hh, hwindow⟩ := exists_recent_window
    (baseline_strictMono hp.pos hK hr).monotone (baseline_step hr)
    (by have := s.period_two; omega) hRH hlo hhi
  have hhr : h < r := by have := s.period_two; omega
  obtain ⟨j, c, hc, d, hd, hid⟩ := s.cover p r h T x hp hodd hr hhr
    (fun j => (hwindow j).1) (fun j => (hwindow j).2.1)
    (fun j => lt_of_lt_of_le (hwindow j).2.2 hwidth) hdiv
    ⟨h % s.period, Nat.mod_lt _ (by have := s.period_two; omega)⟩
  have hidx : h + j.val < H + 1 := by have := j.isLt; omega
  have ha : anchor a p K T r s.labels (h + j.val) ∈ s.seed p T r H := by
    exact mem_union_right _ (mem_image.mpr ⟨h + j.val, mem_range.mpr hidx, rfl⟩)
  apply difference_blocks_insertion (mem_union_left _ hc) (mem_union_left _ hd) ha hx
  rw [anchor_eq_baseline]
  have hl : s.labels (h + j.val) = s.word (phaseRotation
      ⟨h % s.period, Nat.mod_lt _ (by have := s.period_two; omega)⟩ j) :=
    periodicLabels_rotation _ _ _ _
  rw [hl]
  push_cast
  linear_combination hid

private theorem sidon_image_succ {S : Finset ℕ} (hs : IsSidon (S : Set ℕ)) :
    IsSidon (S.image Nat.succ : Set ℕ) := by
  intro x hx y hy z hz w hw he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hw
  rcases hs i hi j hj k hk l hl (by omega) with h | h
  · exact Or.inl ⟨congrArg Nat.succ h.1, congrArg Nat.succ h.2⟩
  · exact Or.inr ⟨congrArg Nat.succ h.1, congrArg Nat.succ h.2⟩

private theorem sidon_image_pred {S : Finset ℕ} (hs : IsSidon (S : Set ℕ))
    (hpos : ∀ x ∈ S, 1 ≤ x) : IsSidon (S.image Nat.pred : Set ℕ) := by
  intro x hx y hy z hz w hw he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hw
  have hi' := hpos i hi
  have hj' := hpos j hj
  have hk' := hpos k hk
  have hl' := hpos l hl
  simp only [Nat.pred_eq_sub_one] at he
  rcases hs i hi j hj k hk l hl (by omega) with h | h
  · exact Or.inl ⟨congrArg Nat.pred h.1, congrArg Nat.pred h.2⟩
  · exact Or.inr ⟨congrArg Nat.pred h.1, congrArg Nat.pred h.2⟩

private theorem sidon_shifted_multiples_count {A : Finset ℕ} {N p : ℕ}
    (hp : 1 ≤ p) (hN : N / p ≤ p ^ 2) (hA : IsSidon (A : Set ℕ))
    (hdiv : ∀ x ∈ A, p ∣ x - 1) (hbound : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) : A.card ≤ 2 * p := by
  let U := A.image Nat.pred
  have hcard : U.card = A.card := by
    apply card_image_iff.mpr
    intro x hx y hy h
    have := (hbound x hx).1
    have := (hbound y hy).1
    simp only [Nat.pred_eq_sub_one] at h
    omega
  rw [← hcard]
  apply sidon_multiples_count hp hN (sidon_image_pred hA (fun x hx => (hbound x hx).1))
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hdiv y hy
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have := (hbound y hy).2
    simp only [Nat.pred_eq_sub_one]
    omega

private theorem CoverScheme.exists_truncation {a : CoverAlphabet} {K p T r N : ℕ}
    (s : CoverScheme a K) (hp : 2 ≤ p) (hK : 0 < K) (hr : 0 < r)
    (hT : T < K) (hlarge : 4 * (a.maxDelta + K + 4) ≤ p)
    (hsmall : 6 * K * s.period * r ≤ p) (hRr : s.period ≤ r)
    (hNlo : 10 * p ^ 2 ≤ N) (hNhi : N < baseline p K T r (r - 1)) :
    ∃ H, H < r ∧ s.period - 1 ≤ H ∧
      (∀ z ∈ s.seed p T r H, z < N) ∧
      baseline p K T r (s.period - 1) + 2 * p * (a.maxDelta + 2) ≤ 10 * p ^ 2 ∧
      N - (baseline p K T r H + 2 * p * (a.maxDelta + 2)) ≤ 10 * p ^ 2 ∧
      2 * p * (a.maxDelta + 2) + s.period * (3 * K * p * r) ≤ 2 * p * (p - 1) := by
  let D := 3 * K * p * r
  let J := 2 * p * (a.maxDelta + 2)
  have hR := s.period_two
  have hM : a.maxDelta ≤ p := by omega
  have hKp : K ≤ p := by omega
  have hTbound : p * T ≤ p ^ 2 := by nlinarith
  have hMbound : p * a.maxDelta ≤ p ^ 2 := by nlinarith
  have hunit : 1 ≤ p ^ 2 := by nlinarith
  have hfour : 4 * p ≤ p ^ 2 := by
    have : 4 ≤ p := by omega
    nlinarith
  have hRD2 : 2 * (s.period * D) ≤ p ^ 2 := by
    have hm := Nat.mul_le_mul_left p hsmall
    dsimp [D]
    nlinarith
  have hRD : s.period * D ≤ p ^ 2 := by omega
  have hD : D ≤ p ^ 2 := by
    have hh : D ≤ s.period * D := by nlinarith
    omega
  have hJ2 : 2 * J ≤ p ^ 2 := by dsimp [J]; nlinarith
  have hJ : J ≤ 3 * p ^ 2 := by omega
  have hwidth : J + s.period * D ≤ 2 * p * (p - 1) := by
    have hmid : J + s.period * D ≤ p ^ 2 := by omega
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
    nlinarith
  have hB0 : baseline p K T r 0 = 4 * p ^ 2 + p * T := by
    simp only [baseline, baseQuotient, anchorRuler, pow_two, mul_zero, zero_add,
      Nat.zero_mod]
    ring
  have hBR := bounded_steps (baseline_step (p := p) (K := K) (T := T) hr) 0 (s.period - 1)
  simp only [zero_add] at hBR
  rw [hB0] at hBR
  have hRDsub : (s.period - 1) * D ≤ s.period * D :=
    Nat.mul_le_mul_right D (Nat.sub_le _ _)
  have hfirst : baseline p K T r (s.period - 1) + 2 * p ^ 2 + p * a.maxDelta + 1 ≤ N := by
    dsimp [D] at hRDsub hRD
    nlinarith
  have hfirstWidth : baseline p K T r (s.period - 1) + J ≤ 10 * p ^ 2 := by
    dsimp [D] at hRDsub hRD
    nlinarith
  let P := fun h => baseline p K T r h + 2 * p ^ 2 + p * a.maxDelta + 1 ≤ N
  let H := Nat.findGreatest P (r - 1)
  have hHle : H ≤ r - 1 := Nat.findGreatest_le _
  have hHP : P H := Nat.findGreatest_spec (by omega : s.period - 1 ≤ r - 1) hfirst
  have hHR : s.period - 1 ≤ H := Nat.le_findGreatest (by omega : s.period - 1 ≤ r - 1) hfirst
  have hHlt : H < r - 1 := by
    by_contra! hh
    have he : H = r - 1 := by omega
    rw [he] at hHP
    dsimp [P] at hHP
    omega
  have hnext : N < baseline p K T r (H + 1) + 2 * p ^ 2 + p * a.maxDelta + 1 := by
    have hh := Nat.findGreatest_is_greatest (P := P) (n := r - 1) (k := H + 1)
      (by omega) (by omega)
    dsimp [P] at hh
    omega
  have hstep := baseline_step (p := p) (K := K) (T := T) hr H
  have htail : N - (baseline p K T r H + J) ≤ 10 * p ^ 2 := by
    dsimp [D] at hD
    omega
  refine ⟨H, by omega, hHR, ?_, hfirstWidth, htail, hwidth⟩
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · have hzlt := quadraticSeed_lt hz
    omega
  · obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
    have hhH : h ≤ H := by have := mem_range.mp hh; omega
    have hb := (baseline_strictMono (T := T) (by omega : 0 < p) hK hr).monotone hhH
    rw [anchor_eq_baseline]
    have hδ := a.delta_le (s.labels h)
    have hε := a.epsilon_le (s.labels h)
    have hd := Nat.mul_le_mul_left p hδ
    have he := Nat.mul_le_mul_right (2 * p ^ 2) hε
    simp only [one_mul] at he
    dsimp [P] at hHP
    omega

private theorem blocked_succ {S : Finset ℕ} {x : ℕ}
    (hblock : ¬ IsSidon ((S : Set ℕ) ∪ {x})) :
    ¬ IsSidon ((S.image Nat.succ : Set ℕ) ∪ {x + 1}) := by
  intro hs
  apply hblock
  have hmem (z : ℕ) (hz : z ∈ (S : Set ℕ) ∪ {x}) :
      z.succ ∈ (S.image Nat.succ : Set ℕ) ∪ {x + 1} := by
    rcases hz with hz | hz
    · exact Or.inl (mem_image.mpr ⟨z, hz, rfl⟩)
    · have he := Set.mem_singleton_iff.mp hz
      exact Or.inr (by simpa only [he] using Set.mem_singleton (x + 1))
  intro a ha b hb c hc d hd h
  rcases hs a.succ (hmem a ha) b.succ (hmem b hb) c.succ (hmem c hc) d.succ (hmem d hd)
    (by omega) with he | he
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem maximal_completion_shifted {N p low high : ℕ} {S : Finset ℕ}
    (hp : 1 ≤ p) (hN : N / p ≤ p ^ 2)
    (hlow : low ≤ 10 * p ^ 2) (hhigh : N - high ≤ 10 * p ^ 2)
    (hS : ∀ x ∈ S, x < N) (hs : IsSidon (S : Set ℕ)) (hcard : S.card ≤ 2 * p)
    (hblocked : ∀ x < N, x ∉ S → low ≤ x → x < high → ¬ p ∣ x →
      ¬ IsSidon ((S : Set ℕ) ∪ {x})) :
    ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧ A.card ≤ 14 * p := by
  classical
  let S' := S.image Nat.succ
  let E₁ := Icc 1 (1 + low)
  let E₂ := Icc (high + 1) (high + 1 + (N - high))
  let E₃ := (Icc 1 N).filter fun x => p ∣ x - 1
  have hS' : S' ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have := hS y hy
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hb : ∀ x ∈ Icc 1 N, x ∉ S' → x ∉ E₁ → x ∉ E₂ → x ∉ E₃ →
      ¬ IsSidon ((S' : Set ℕ) ∪ {x}) := by
    intro x hx hxS hx₁ hx₂ hx₃
    have hxlo := (mem_Icc.mp hx).1
    have hxhi := (mem_Icc.mp hx).2
    have hsx : x - 1 ∉ S := by
      intro hh
      apply hxS
      exact mem_image.mpr ⟨x - 1, hh, by omega⟩
    have hlo : low ≤ x - 1 := by
      have hh : ¬ (1 ≤ x ∧ x ≤ 1 + low) := by simpa only [E₁, mem_Icc] using hx₁
      omega
    have hhi : x - 1 < high := by
      have hh : ¬ (high + 1 ≤ x ∧ x ≤ high + 1 + (N - high)) := by
        simpa only [E₂, mem_Icc] using hx₂
      omega
    have hdiv : ¬ p ∣ x - 1 := by
      intro hh
      exact hx₃ (mem_filter.mpr ⟨hx, hh⟩)
    have hh := blocked_succ (hblocked (x - 1) (by omega) hsx hlo hhi hdiv)
    simpa only [Nat.sub_add_cancel hxlo] using hh
  have h₁ : ∀ T : Finset ℕ, T ⊆ E₁ → IsSidon (T : Set ℕ) → T.card ≤ 5 * p := by
    intro T hT ht
    exact sidon_interval_count_five_mul hp hlow ht (fun x hx => mem_Icc.mp (hT hx))
  have h₂ : ∀ T : Finset ℕ, T ⊆ E₂ → IsSidon (T : Set ℕ) → T.card ≤ 5 * p := by
    intro T hT ht
    exact sidon_interval_count_five_mul hp hhigh ht (fun x hx => mem_Icc.mp (hT hx))
  have h₃ : ∀ T : Finset ℕ, T ⊆ E₃ → IsSidon (T : Set ℕ) → T.card ≤ 2 * p := by
    intro T hT ht
    apply sidon_shifted_multiples_count hp hN ht
    · intro x hx
      exact (mem_filter.mp (hT hx)).2
    · intro x hx
      exact mem_Icc.mp (mem_filter.mp (hT hx)).1
  obtain ⟨A, _, hA, hbound⟩ := exists_maximal_completion_with_exception_bounds hS'
    (sidon_image_succ hs) hb h₁ h₂ h₃
  have hc : S'.card ≤ S.card := card_image_le
  exact ⟨A, hA, by omega⟩

private theorem CoverScheme.small_maximal_of_primes {a : CoverAlphabet} {K p r N : ℕ}
    (s : CoverScheme a K) (ht : TagWitness a K p) (hK : 0 < K)
    (hp : p.Prime) (hpodd : p ≠ 2) (hr : r.Prime) (hrodd : r ≠ 2)
    (hlarge : 4 * (a.maxDelta + K + 4) ≤ p) (hsmall : 6 * K * s.period * r ≤ p)
    (hRr : s.period ≤ r) (hrp : r ≤ p) (hNlo : 10 * p ^ 2 ≤ N)
    (hNhi : N < baseline p K ht.shift r (r - 1)) (hN : N / p ≤ p ^ 2) :
    ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧ A.card ≤ 14 * p := by
  obtain ⟨H, hHr, hHR, hhost, hlo, hhi, hwidth⟩ := s.exists_truncation hp.two_le hK hr.pos
    ht.shift_lt hlarge hsmall hRr hNlo hNhi
  apply maximal_completion_shifted (by have := hp.two_le; omega) hN hlo hhi hhost
    (seed_anchor_union_isSidon ht hK hp hpodd hr hrodd hHr s.labels)
    (s.seed_card hHr hrp)
  intro x _ hx hxl hxh hxdiv
  exact s.blocks_interior hp hpodd hK hr.pos hHr hHR hwidth hxl hxh hxdiv hx

/- Prime selection and the final asymptotic bound. -/

private theorem exists_cube_scale {N n₀ : ℕ} (hN : n₀ ^ 3 ≤ N) :
    ∃ n, n₀ ≤ n ∧ n ^ 3 ≤ N ∧ N < (n + 1) ^ 3 := by
  let P := fun n : ℕ => n ^ 3 ≤ N
  have hbase : n₀ ≤ N + 1 := by
    have hh : n₀ ≤ n₀ ^ 3 := Nat.le_self_pow (by decide) n₀
    omega
  let n := Nat.findGreatest P (N + 1)
  have hspec : P n := Nat.findGreatest_spec hbase hN
  have hlo : n₀ ≤ n := Nat.le_findGreatest hbase hN
  have hle : n ≤ N + 1 := Nat.findGreatest_le _
  have hlt : n < N + 1 := by
    by_contra! h
    have he : n = N + 1 := by omega
    rw [he] at hspec
    dsimp [P] at hspec
    have hh : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by decide) (N + 1)
    omega
  refine ⟨n, hlo, hspec, ?_⟩
  have hn := Nat.findGreatest_is_greatest (P := P) (n := N + 1) (k := n + 1)
    (by omega) (by omega)
  dsimp [P] at hn
  omega

private theorem cube_scale_real_bound {N n : ℕ} (hn : n ^ 3 ≤ N) :
    (n : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
  have hc : (n : ℝ) ^ (3 : ℕ) ≤ N := by exact_mod_cast hn
  have hh := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ)) hc
    (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)
  have hroot : ((n : ℝ) ^ (3 : ℕ)) ^ ((3 : ℝ)⁻¹) = n := by
    simpa only [Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) (by decide : (3 : ℕ) ≠ 0)
  rw [hroot] at hh
  simpa only [one_div] using hh

private theorem anchorRuler_last_lower {r : ℕ} (hr : 2 ≤ r) : r ^ 2 ≤ anchorRuler r (r - 1) := by
  have hprod : r * r ≤ 2 * r * (r - 1) := by
    calc
      r * r ≤ r * (2 * (r - 1)) := Nat.mul_le_mul_left r (by omega)
      _ = 2 * r * (r - 1) := by ring
  unfold anchorRuler
  simpa only [pow_two] using hprod.trans (Nat.le_add_right _ _)

private theorem baseline_last_large {p r K T n N : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hK : 1 ≤ K) (hp : 8 * n ≤ p) (hnr : n ≤ r) (hN : N < (n + 1) ^ 3) :
    N < baseline p K T r (r - 1) := by
  have hn1 : n + 1 ≤ 2 * n := by omega
  have h8 : (n + 1) ^ 3 ≤ 8 * n ^ 3 := by
    have hh := Nat.pow_le_pow_left hn1 3
    nlinarith
  have hr2 : n ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hnr 2
  have hp1 : 8 * n ^ 3 ≤ p * r ^ 2 := by
    have hh := Nat.mul_le_mul hp hr2
    nlinarith
  have ha := anchorRuler_last_lower hr
  have hka : r ^ 2 ≤ K * anchorRuler r (r - 1) := by
    have hh : anchorRuler r (r - 1) ≤ K * anchorRuler r (r - 1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (anchorRuler r (r - 1)) hK
    omega
  have hh := Nat.mul_le_mul_left p hka
  unfold baseline baseQuotient
  nlinarith

private theorem choose_primes_at_scale {D n N : ℕ} (hD : 16 ≤ D) (hn : 2 ≤ n)
    (hbig : 40 * D ^ 2 ≤ n) (hNlo : n ^ 3 ≤ N) (hNhi : N < (n + 1) ^ 3) :
    ∃ p r, p.Prime ∧ r.Prime ∧ p ≠ 2 ∧ r ≠ 2 ∧
      D * n < p ∧ p ≤ 2 * D * n ∧ n < r ∧ r ≤ 2 * n ∧
      r ≤ p ∧ 10 * p ^ 2 ≤ N ∧ N / p ≤ p ^ 2 := by
  obtain ⟨p, hp, hpl, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (D * n) (by positivity)
  obtain ⟨r, hr, hrl, hru⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hpu' : p ≤ 2 * D * n := by nlinarith
  have hp2 : p ^ 2 ≤ 4 * D ^ 2 * n ^ 2 := by
    have hh := Nat.pow_le_pow_left hpu' 2
    nlinarith
  have hbig' : 40 * D ^ 2 * n ^ 2 ≤ n ^ 3 := by
    have hh := Nat.mul_le_mul_right (n ^ 2) hbig
    nlinarith
  have hten : 10 * p ^ 2 ≤ N := by nlinarith
  have hnr : r ≤ p := by nlinarith
  have hpodd : p ≠ 2 := by nlinarith
  have hrodd : r ≠ 2 := by omega
  have hNcube : N ≤ p ^ 3 := by
    have hsmall : n + 1 ≤ p := by nlinarith
    have hh := Nat.pow_le_pow_left hsmall 3
    omega
  have hdiv : N / p ≤ p ^ 2 := by
    have hh := Nat.div_mul_le_self N p
    nlinarith [hp.pos]
  exact ⟨p, r, hp, hr, hpodd, hrodd, hpl, hpu', hrl, hru, hnr, hten, hdiv⟩

private theorem CoverScheme.small_maximal_at_scale {a : CoverAlphabet} {K D n p r N : ℕ}
    (s : CoverScheme a K) (ht : TagWitness a K p) (hK : 0 < K)
    (hp : p.Prime) (hpodd : p ≠ 2) (hr : r.Prime) (hrodd : r ≠ 2)
    (hD : 16 ≤ D) (hDn : 12 * K * s.period ≤ D)
    (hn : 2 ≤ n) (hnM : 4 * (a.maxDelta + K + 4) ≤ n) (hnR : s.period ≤ n)
    (hpl : D * n < p) (hrl : n < r) (hru : r ≤ 2 * n) (hrp : r ≤ p)
    (hNlo : 10 * p ^ 2 ≤ N) (hNhi : N < (n + 1) ^ 3) (hNdiv : N / p ≤ p ^ 2) :
    ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧ A.card ≤ 14 * p := by
  have hnp : n ≤ p := by nlinarith
  have hsmall : 6 * K * s.period * r ≤ p := by
    calc
      6 * K * s.period * r ≤ 6 * K * s.period * (2 * n) :=
        Nat.mul_le_mul_left _ hru
      _ = (12 * K * s.period) * n := by ring
      _ ≤ D * n := Nat.mul_le_mul_right n hDn
      _ ≤ p := Nat.le_of_lt hpl
  have hlast : N < baseline p K ht.shift r (r - 1) :=
    baseline_last_large (by omega) (by omega) (by omega) (by nlinarith) (by omega) hNhi
  exact s.small_maximal_of_primes ht hK hp hpodd hr hrodd (by omega) hsmall
    (by omega) hrp hNlo hlast hNdiv

private theorem eventual_small_maximal_sets :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ,
      Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧
      (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨a, b, K, hK, htags⟩ := exists_two_tagged_alphabets
  obtain ⟨sa⟩ := exists_coverScheme a K
  obtain ⟨sb⟩ := exists_coverScheme b K
  let R := sa.period + sb.period
  let M := a.maxDelta + b.maxDelta
  let D := 12 * K * R + 16
  let n₀ := 40 * D ^ 2 + 4 * (M + K + 4) + R + 2
  have hD : 16 ≤ D := by dsimp [D]; omega
  refine ⟨(28 : ℝ) * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (n₀ ^ 3)] with N hN
  obtain ⟨n, hn₀, hnlo, hnhi⟩ := exists_cube_scale hN
  have hn : 2 ≤ n := by dsimp [n₀] at hn₀; omega
  have hbig : 40 * D ^ 2 ≤ n := by dsimp [n₀] at hn₀; omega
  obtain ⟨p, r, hp, hr, hpodd, hrodd, hpl, hpu, hrl, hru, hrp, hNlo, hNdiv⟩ :=
    choose_primes_at_scale hD hn hbig hnlo hnhi
  have hdone (c : CoverAlphabet) (s : CoverScheme c K) (ht : TagWitness c K p)
      (hcM : c.maxDelta ≤ M) (hcR : s.period ≤ R) :
      ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧ A.card ≤ 14 * p := by
    have hDn : 12 * K * s.period ≤ D := by
      have hh := Nat.mul_le_mul_left (12 * K) hcR
      dsimp [D]
      omega
    have hnM : 4 * (c.maxDelta + K + 4) ≤ n := by dsimp [n₀] at hn₀; omega
    have hnR : s.period ≤ n := by dsimp [n₀] at hn₀; omega
    exact s.small_maximal_at_scale ht hK hp hpodd hr hrodd hD hDn hn hnM hnR
      hpl hrl hru hrp hNlo hnhi hNdiv
  have hA : ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧ A.card ≤ 14 * p := by
    rcases htags p with ha | hb
    · obtain ⟨ht⟩ := ha
      exact hdone a sa ht (by dsimp [M]; omega) (by dsimp [R]; omega)
    · obtain ⟨ht⟩ := hb
      exact hdone b sb ht (by dsimp [M]; omega) (by dsimp [R]; omega)
  obtain ⟨A, hA, hcard⟩ := hA
  refine ⟨A, hA, ?_⟩
  have hnat : A.card ≤ 28 * D * n := by nlinarith
  have hreal : (A.card : ℝ) ≤ (28 : ℝ) * D * n := by exact_mod_cast hnat
  have hroot := cube_scale_real_bound hnlo
  exact hreal.trans (mul_le_mul_of_nonneg_left hroot (by positivity))

private theorem target : ((fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[Filter.atTop] (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ))) :=
  target_iff_small_maximal_sets.mpr eventual_small_maximal_sets

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864,
with OpenAI Codex. Finite lower bound with the mixed-parity midpoint loss. -/
private def orderedMarks (A : Finset ℕ) := (A ×ˢ A).filter (fun p => p.1<p.2)
private def triplesAt (A : Finset ℕ) (p : ℕ × ℕ) :=
  ((A.erase p.1).erase p.2).image (fun c => p.1+p.2-c)
private def halfMarks (A : Finset ℕ) :=
  (orderedMarks A).filter (fun p => p.1%2=p.2%2)
private def mixedMarks (A : Finset ℕ) :=
  (orderedMarks A).filter (fun p => p.1%2≠p.2%2)

private theorem sidon_cover_count {A : Finset ℕ} {N : ℕ}
    (hA : Set.IsMaximalSidonSetIn (A : Set ℕ) N) :
    2*N + 2*(mixedMarks A).card ≤ A.card^3 + A.card := by
  classical
  let S:=orderedMarks A
  let U:=S.biUnion (triplesAt A)
  let V:=A.offDiag.image (fun p => 2*p.1-p.2)
  let W:=(halfMarks A).image (fun p => (p.1+p.2)/2)
  have memS {a b : ℕ} (ha : a∈A) (hb : b∈A) (hab : a<b) :
      (a,b)∈S := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩
  have half {a b x : ℕ} (ha : a∈A) (hb : b∈A) (hx : x∉A)
      (he : x+x=a+b) : x∈W := by
    wlog hab : a≤b generalizing a b
    · exact this hb ha (by omega) (by omega)
    have hne : a≠b := by rintro rfl; exact hx ((show x=a by omega) ▸ ha)
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨memS ha hb (lt_of_le_of_ne hab hne),
      (by change a%2=b%2; omega)⟩,by change (a+b)/2=x; omega⟩
  have triple {a b c x : ℕ} (ha : a∈A) (hb : b∈A) (hc : c∈A)
      (hx : x∉A) (he : x+c=a+b) : x∈U ∨ x∈V := by
    by_cases hab : a=b
    · subst b
      have hac : a≠c := by rintro rfl; exact hx ((show x=a by omega) ▸ ha)
      exact Or.inr (mem_image.mpr ⟨(a,c),mem_offDiag.mpr ⟨ha,hc,hac⟩,by change 2*a-c=x; omega⟩)
    · have ac : c≠a := by rintro rfl; exact hx ((show x=b by omega) ▸ hb)
      have bc : c≠b := by rintro rfl; exact hx ((show x=a by omega) ▸ ha)
      have make (a b : ℕ) (ha : a∈A) (hb : b∈A) (hab : a<b) (ca : c≠a)
          (cb : c≠b) (eq : x+c=a+b) : x∈U :=
        mem_biUnion.mpr ⟨(a,b),memS ha hb hab,mem_image.mpr ⟨c,
          mem_erase.mpr ⟨cb,mem_erase.mpr ⟨ca,hc⟩⟩,by change a+b-c=x; omega⟩⟩
      exact Or.inl ((lt_or_gt_of_ne hab).elim
        (fun hh => make a b ha hb hh ac bc he) (fun hh => make b a hb ha hh bc ac (by omega)))
  have cover : Icc 1 N ⊆ ((A ∪ U) ∪ V) ∪ W := by
    intro x hx
    by_cases ha : x∈A
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ ha))
    · have bad:=hA.2.2 (mem_Icc.mp hx) ha
      have cond:=mt (Set.IsSidon.insert hA.2.1).mpr bad
      push_neg at cond
      obtain ⟨_,a,ha',b,hb,hh⟩:=cond
      by_cases he : x+x=a+b
      · exact mem_union_right _ (half ha' hb ha he)
      · obtain ⟨c,hc,eq⟩:=hh he
        rcases triple hb hc ha' ha eq with hu|hv
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hu))
        · exact mem_union_left _ (mem_union_right _ hv)
  have cu : U.card ≤ S.card*(A.card-2) := by
    apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _p ∈ S, (A.card-2) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hab,hlt⟩:=mem_filter.mp hp
        obtain ⟨ha,hb⟩:=mem_product.mp hab
        have hne : p.2≠p.1 := Ne.symm (ne_of_lt hlt)
        change (((A.erase p.1).erase p.2).image _).card ≤ _
        apply le_trans card_image_le
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hb⟩),card_erase_of_mem ha]
        omega
      _ = _ := by simp
  have cv : V.card≤A.card*A.card-A.card :=
    card_image_le.trans (le_of_eq (offDiag_card _))
  have cw : W.card≤(halfMarks A).card := card_image_le
  have halfsplit : (halfMarks A).card+(mixedMarks A).card=S.card :=
    S.card_filter_add_card_filter_not _
  have paircount : 2*S.card=A.card*(A.card-1) := by
    rw [show S.card=A.card.choose 2 from card_product_filter_lt (s:=A)]
    rw [Nat.choose_two_right]
    have he : Even (A.card*(A.card-1)) := by
      rcases Nat.even_or_odd A.card with ⟨z,hz⟩|⟨z,hz⟩
      · exact ⟨z*(A.card-1),by rw [hz]; ring⟩
      · exact ⟨A.card*z,by rw [hz]; simp; ring⟩
    obtain ⟨u,hu⟩:=he
    omega
  have bound := card_le_card cover
  have c1:=card_union_le A U
  have c2:=card_union_le (A ∪ U) V
  have c3:=card_union_le ((A ∪ U) ∪ V) W
  rw [Nat.card_Icc] at bound
  set t:=A.card
  calc
    2*N+2*(mixedMarks A).card ≤ 2*(t+S.card*(t-2)+(t*t-t)+S.card) := by omega
    _ = t^3+t := by
      rw [←Nat.mul_sub_one]
      rcases t with _|t
      · simp_all
      rcases t with _|t
      · simp_all
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero] at paircount ⊢
      nlinarith [congrArg (fun u : ℕ => t*u) paircount]

private theorem minimum_lower_count (N : ℕ) :
    2*N ≤ (Erdos156.minMaximalSidonSet N)^3 + Erdos156.minMaximalSidonSet N := by
  obtain ⟨A,hA,eq⟩:=minMaximalSidonSet_attained N
  have hh:=sidon_cover_count hA
  rw [←eq]
  omega


/- Haowei Li · https://orcid.org/0000-0002-1268-6586 · math-volunteer-bc355864, with Codex.
A parity-class obstruction independent of the upper-bound construction. -/


private def cls (A : Finset ℕ) (v : ℕ) := A.filter (fun x => x%2=v)
private theorem parity_capacity {A : Finset ℕ} {N v : ℕ} (hv : v<2)
    (maximal : Set.IsMaximalSidonSetIn (A:Set ℕ) N) :
    N/2 ≤ (cls A v).card + 2*(cls A v).card*A.card^2 + A.card^2 := by
  classical
  let D:=cls A v
  let P:=A ×ˢ A
  let M:=P.image (fun p => (p.1+p.2)/2)
  let U:=(D ×ˢ P).image (fun p => p.1+p.2.1-p.2.2)
  let V:=(D ×ˢ P).image (fun p => p.2.1+p.2.2-p.1)
  let x (i : ℕ) := 2*i+2-v
  have inj : Function.Injective x := by intro i j eq; dsimp [x] at eq; omega
  have covered : (range (N/2)).image x ⊆ (D∪M)∪(U∪V) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    have hle:=mem_range.mp hi
    have hz : x i % 2=v := by dsimp [x]; omega
    have hin : 1≤x i ∧ x i≤N := by dsimp [x]; omega
    by_cases ha : x i∈A
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,hz⟩))
    have bad:=maximal.2.2 hin ha
    have cond:=mt (Set.IsSidon.insert maximal.2.1).mpr bad
    push_neg at cond
    obtain ⟨_,a,ha',b,hb,hh⟩:=cond
    by_cases he : x i+x i=a+b
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha',hb⟩,by change (a+b)/2=x i; omega⟩))
    obtain ⟨c,hc,eq⟩:=hh he
    -- The obstruction has the form x+a=b+c.
    apply mem_union_right
    by_cases hbp : b%2=v
    · exact mem_union_left _ (mem_image.mpr ⟨(b,c,a),mem_product.mpr ⟨mem_filter.mpr ⟨hb,hbp⟩,mem_product.mpr ⟨hc,ha'⟩⟩,by change b+c-a=x i; omega⟩)
    by_cases hcp : c%2=v
    · exact mem_union_left _ (mem_image.mpr ⟨(c,b,a),mem_product.mpr ⟨mem_filter.mpr ⟨hc,hcp⟩,mem_product.mpr ⟨hb,ha'⟩⟩,by change c+b-a=x i; omega⟩)
    have hpa : a%2=v := by omega
    exact mem_union_right _ (mem_image.mpr ⟨(a,b,c),mem_product.mpr ⟨mem_filter.mpr ⟨ha',hpa⟩,mem_product.mpr ⟨hb,hc⟩⟩,by change b+c-a=x i; omega⟩)
  have hcap:=card_le_card covered
  rw [card_image_of_injective _ inj,card_range] at hcap
  have hm : M.card ≤ A.card^2 := by apply card_image_le.trans; simp [P,pow_two]
  have hu : U.card ≤ D.card*A.card^2 := by apply card_image_le.trans; simp [P,pow_two]
  have hw : V.card ≤ D.card*A.card^2 := by apply card_image_le.trans; simp [P,pow_two]
  have h1:=card_union_le D M
  have h2:=card_union_le U V
  have h3:=card_union_le (D∪M) (U∪V)
  change _ ≤ D.card+2*D.card*A.card^2 + A.card^2
  nlinarith

private theorem mixed_count (A : Finset ℕ) : (cls A 0).card*(cls A 1).card ≤ (mixedMarks A).card := by
  classical
  let s (p : ℕ × ℕ) := if p.1<p.2 then p else p.swap
  have hmap : Set.MapsTo s ((cls A 0 ×ˢ cls A 1 : Finset _) : Set _) (mixedMarks A : Set _) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩:=mem_product.mp hp
    obtain ⟨ha,ha'⟩:=mem_filter.mp ha
    obtain ⟨hb,hb'⟩:=mem_filter.mp hb
    dsimp only [s]
    change a%2=0 at ha'; change b%2=1 at hb'
    split_ifs with h
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h⟩,by change a%2≠b%2; omega⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,by change b<a; omega⟩,by change b%2≠a%2;omega⟩
  have hinj : Set.InjOn s ((cls A 0 ×ˢ cls A 1 : Finset _) : Set _) := by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq eq
    obtain ⟨ha,hb⟩:=mem_product.mp hp; obtain ⟨hc,hd⟩:=mem_product.mp hq
    have ha':a%2=0 := (mem_filter.mp ha).2; have hb':b%2=1 := (mem_filter.mp hb).2
    have hc':c%2=0 := (mem_filter.mp hc).2; have hd':d%2=1 := (mem_filter.mp hd).2
    dsimp [s] at eq
    split_ifs at eq <;> simp_all
  simpa only [card_product] using card_le_card_of_injOn s hmap hinj

private theorem universal_second_order {A : Finset ℕ} {N : ℕ} (hA : Set.IsMaximalSidonSetIn (A : Set ℕ) N)
    (hl : 256≤A.card) : 32*N + A.card^2 ≤ 16*A.card^3 := by
  classical
  let t:=A.card
  let e:=(cls A 0).card
  let o:=(cls A 1).card
  let M:=(mixedMarks A).card
  have ht : 256≤t := hl
  have t2 : 256*t ≤ t^2 := by nlinarith [Nat.mul_le_mul_right t ht]
  have t3 : 256*t^2 ≤ t^3 := by nlinarith [Nat.mul_le_mul_right (t^2) ht]
  change 32*N+t^2 ≤16*t^3
  by_cases big : 3*N ≤ t^3
  · nlinarith
  have lower (v : ℕ) (hv : v<2) : t ≤ 14*(cls A v).card := by
    have hc:=parity_capacity hv hA
    change N/2 ≤ (cls A v).card+2*(cls A v).card*t^2+t^2 at hc
    have hn : N ≤ 2*(N/2)+1 := by omega
    by_contra! small
    have hb:=(Nat.mul_le_mul_right (t^2) small.le)
    nlinarith
  have he : t≤14*e := lower 0 (by decide)
  have ho : t≤14*o := lower 1 (by decide)
  have split : e+o=t := by
    have h:=A.card_filter_add_card_filter_not (fun x => x%2=0)
    have eq : (A.filter (fun x => ¬x%2=0))=cls A 1 := by ext x; simp [cls] <;> omega
    rwa [eq] at h
  have cross : e*o≤M:=mixed_count A
  have prod : t^2 ≤ 28*(e*o) := by
    rcases le_total e o with h|h
    · nlinarith [Nat.mul_le_mul he (show t≤2*o by omega)]
    · nlinarith [Nat.mul_le_mul ho (show t≤2*e by omega)]
  have root :=sidon_cover_count hA
  change 2*N+2*M ≤ t^3+t at root
  nlinarith






private theorem parity_ordered {A : Finset ℕ} {N v : ℕ} (hv : v<2)
    (maximal : Set.IsMaximalSidonSetIn (A:Set ℕ) N) :
    let d:=(cls A v).card; let e:=(cls A (1-v)).card; let t:=A.card
    2*(N/2) ≤ d^3+3*d*e^2+4*t^2+2*t := by
  classical
  let D:=cls A v; let E:=cls A (1-v)
  let P:=A ×ˢ A
  let W:=P.image (fun z => (z.1+z.2)/2)
  let V:=P.image (fun z => 2*z.1-z.2)
  let gen (pairs : Finset (ℕ×ℕ)) (other : Finset ℕ) := (pairs ×ˢ other).image (fun z => z.1.1+z.1.2-z.2)
  let X:=gen (orderedMarks D) D; let Y:=gen (orderedMarks E) D; let Z:=gen (D×ˢE) E
  have ordered {L : Finset ℕ} {a b c x : ℕ} (ha : a∈L) (hb : b∈L) (hc : c∈D)
      (ne : a≠b) (eq : a+b=x+c) : x∈gen (orderedMarks L) D := by
    wlog lt : a<b generalizing a b
    · exact this hb ha ne.symm (by omega) (by omega)
    exact mem_image.mpr ⟨((a,b),c),mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,lt⟩,hc⟩,by change a+b-c=x; omega⟩
  have cross {a b c x : ℕ} (ha : a∈D) (hb : b∈E) (hc : c∈E) (eq : a+b=x+c) : x∈Z :=
    mem_image.mpr ⟨((a,b),c),mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hc⟩,by change a+b-c=x;omega⟩
  let f (i : ℕ) := 2*i+2-v
  have inj : Function.Injective f := by intro a b eq; dsimp [f] at eq; omega
  have cover : (range (N/2)).image f ⊆ (((D∪W)∪V)∪X)∪(Y∪Z) := by
    intro x hx; obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have hle:=mem_range.mp hi
    have hpar : f i%2=v := by dsimp [f]; omega
    have hin : 1≤f i ∧ f i≤N := by dsimp [f]; omega
    simp only [mem_union]
    by_cases hA : f i∈A
    · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hA,hpar⟩))))
    have cond:=mt (Set.IsSidon.insert maximal.2.1).mpr (maximal.2.2 hin hA)
    push_neg at cond
    obtain ⟨_,c,hc,a,ha,hh⟩:=cond
    by_cases half : f i+f i=c+a
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨(c,a),mem_product.mpr ⟨hc,ha⟩,by change (c+a)/2=f i;omega⟩))))
    obtain ⟨b,hb,eq⟩:=hh half
    by_cases same : a=b
    · subst b; exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,by change 2*a-c=f i;omega⟩)))
    by_cases ap : a%2=v <;> by_cases bp : b%2=v
    · exact Or.inl (Or.inr (ordered (mem_filter.mpr ⟨ha,ap⟩) (mem_filter.mpr ⟨hb,bp⟩) (mem_filter.mpr ⟨hc,by change c%2=v;omega⟩) same (by omega)))
    · exact Or.inr (Or.inr (cross (mem_filter.mpr ⟨ha,ap⟩) (mem_filter.mpr ⟨hb,by change b%2=1-v;omega⟩) (mem_filter.mpr ⟨hc,by change c%2=1-v;omega⟩) (by omega)))
    · exact Or.inr (Or.inr (cross (mem_filter.mpr ⟨hb,bp⟩) (mem_filter.mpr ⟨ha,by change a%2=1-v;omega⟩) (mem_filter.mpr ⟨hc,by change c%2=1-v;omega⟩) (by omega)))
    · exact Or.inr (Or.inl (ordered (mem_filter.mpr ⟨ha,by change a%2=1-v;omega⟩) (mem_filter.mpr ⟨hb,by change b%2=1-v;omega⟩) (mem_filter.mpr ⟨hc,by change c%2=v;omega⟩) same (by omega)))
  have pairs (L : Finset ℕ) : 2*(orderedMarks L).card ≤ L.card^2 := by
    change 2*((L×ˢL).filter (fun z => z.1<z.2)).card ≤ _
    rw [card_product_filter_lt,Nat.choose_two_right]
    have h:=Nat.mul_le_mul_left L.card (Nat.sub_le L.card 1)
    rw [pow_two]; omega
  have prod (U : Finset (ℕ×ℕ)) (B : Finset ℕ) : (gen U B).card ≤ U.card*B.card :=
    card_image_le.trans (le_of_eq (card_product ..))
  have x:=prod (orderedMarks D) D; have y:=prod (orderedMarks E) D; have z:=prod (D×ˢE) E
  change X.card≤_ at x; change Y.card≤_ at y; change Z.card≤_ at z
  rw [card_product] at z
  have hx:=Nat.mul_le_mul_right D.card (pairs D); have hy:=Nat.mul_le_mul_right D.card (pairs E)
  have v' : V.card≤A.card^2 := by apply card_image_le.trans; simp [P,pow_two]
  have w : W.card≤A.card^2 := by apply card_image_le.trans; simp [P,pow_two]
  have du : D.card≤A.card := card_filter_le ..
  have h:=card_le_card cover; rw [card_image_of_injective _ inj,card_range] at h
  have h1:=card_union_le D W; have h2:=card_union_le (D∪W) V
  have h3:=card_union_le ((D∪W)∪V) X; have h4:=card_union_le Y Z; have h5:=card_union_le (((D∪W)∪V)∪X) (Y∪Z)
  change _ ≤ D.card^3+3*D.card*E.card^2+4*A.card^2+2*A.card
  nlinarith

private theorem two_inequalities {A : Finset ℕ} {N : ℕ} (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) N) :
    ∃ d : ℕ, 2*N+d^3 ≤ A.card^3+8*A.card^2+4*A.card+2 ∧
      4*N+A.card^2 ≤ 2*A.card^3+d^2+2*A.card := by
  let e:=(cls A 0).card; let o:=(cls A 1).card; let t:=A.card
  have split : e+o=t := by
    have h:=A.card_filter_add_card_filter_not (fun x=>x%2=0)
    have eq : (A.filter (fun x=>¬x%2=0))=cls A 1 := by ext x; simp [cls] <;> omega
    rwa [eq] at h
  have h0:=parity_ordered (v:=0) (by decide) hA
  have h1:=parity_ordered (v:=1) (by decide) hA
  change 2*(N/2)≤e^3+3*e*o^2+4*t^2+2*t at h0
  change 2*(N/2)≤o^3+3*o*e^2+4*t^2+2*t at h1
  have hc:=sidon_cover_count hA
  have hh:=mixed_count A
  change e*o≤_ at hh
  change 2*N+_ ≤ t^3+t at hc
  have hN : N≤2*(N/2)+1 := by omega
  change ∃ d, 2*N+d^3 ≤ t^3+8*t^2+4*t+2 ∧ 4*N+t^2 ≤ 2*t^3+d^2+2*t
  rw [←split] at hc h0 h1 ⊢
  rcases le_total e o with h|h
  · obtain ⟨z,ez⟩:=Nat.exists_eq_add_of_le h
    refine ⟨z,?_⟩; rw [ez] at hc h0 hh ⊢; constructor <;> nlinarith
  · obtain ⟨z,ez⟩:=Nat.exists_eq_add_of_le h
    refine ⟨z,?_⟩; rw [ez] at hc h1 hh ⊢; constructor <;> nlinarith

/-- For every fixed positive L the quadratic correction has coefficient (L-1)/(2L)
in the upper bound on 2N. Thus its limiting coefficient is at least one half. -/
private theorem asymptotic_quadratic_loss {A : Finset ℕ} {N : ℕ} (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) N)
    (L : ℕ) (hpos : 0<L) (ht : 100*L^2 ≤ A.card) :
    4*L*N + (L-1)*A.card^2 ≤ 2*L*A.card^3 := by
  obtain ⟨d,h₁,h₂⟩:=two_inequalities hA
  set t:=A.card
  have hL : L-1+1=L := by omega
  have hL' := congrArg (fun a : ℕ => a*t^2) hL
  try dsimp only at hL'
  have hsq : L≤L^2 := by nlinarith [Nat.mul_le_mul_right L hpos]
  have hb : 4*L*t≤t^2 := by nlinarith [Nat.mul_le_mul_right t (show 4*L≤t by omega)]
  by_cases low : 2*N+t^2 ≤ t^3
  · nlinarith [Nat.mul_le_mul_left L low]
  have ht2 : t≤t^2 := by nlinarith [Nat.mul_le_mul_right t (show 1≤t by omega)]
  have td : d^3≤16*t^2 := by omega
  have small : 2*L*d^2 ≤ t^2 := by
    by_cases hd : 32*L≤d
    · nlinarith [Nat.mul_le_mul_right (d^2) hd]
    · have h1 : d≤32*L := by omega
      have h2:=Nat.mul_le_mul h1 h1
      have h3:=Nat.mul_le_mul_left (2*L) h2
      have h4:=Nat.mul_le_mul ht ht
      have h5 : L^3≤L^4 := by nlinarith [Nat.mul_le_mul_right (L^3) hpos]
      nlinarith
  nlinarith [Nat.mul_le_mul_left L h₂]






private theorem additive_correction {A : Finset ℕ} {N : ℕ} (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) N)
    (L : ℕ) (hL : 0<L) (ht : 100*L^2 ≤ A.card) :
    (2*(N:ℝ))^(1/3:ℝ) + ((L:ℝ)-1)/(6*L) ≤ (A.card:ℝ) := by
  let b : ℝ := ((L:ℝ)-1)/(6*L)
  have hLr : (0:ℝ)<L := by exact_mod_cast hL
  have hL1 : (1:ℝ)≤L := by exact_mod_cast hL
  have hcard : 1≤A.card := by nlinarith [Nat.mul_le_mul hL hL]
  have ht1 : (1:ℝ) ≤ A.card := by exact_mod_cast hcard
  have hb : 0≤b := by dsimp [b]; positivity
  have hb1 : b≤1 := by dsimp [b]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have he : 6*(L:ℝ)*b=(L:ℝ)-1 := by dsimp [b]; field_simp
  have hn:=asymptotic_quadratic_loss hA L hL ht
  have hr : 4*(L:ℝ)*N + ((L-1:ℕ):ℝ)*(A.card:ℝ)^2 ≤ 2*(L:ℝ)*(A.card:ℝ)^3 := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 1≤L),Nat.cast_one] at hr
  have hcore : 2*(N:ℝ) ≤ (A.card:ℝ)^3-3*b*(A.card:ℝ)^2 := by
    apply le_of_mul_le_mul_left (a:=2*(L:ℝ)) _ (by positivity)
    nlinarith [congrArg (fun z : ℝ => z*(A.card:ℝ)^2) he]
  have hcube : 2*(N:ℝ)≤((A.card:ℝ)-b)^3 := by
    nlinarith [mul_nonneg (sq_nonneg b) (show 0≤3*(A.card:ℝ)-b by linarith)]
  have hpow:=Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0:ℝ)≤1/3)
  have hnon : 0≤(A.card:ℝ)-b := by linarith
  have root : (((A.card:ℝ)-b)^3)^(1/3:ℝ)=(A.card:ℝ)-b := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hnon]; norm_num
  rw [root] at hpow
  change _+b≤_
  linarith

private theorem eventually_minimum (L : ℕ) (hL : 0<L) :
    ∀ᶠ N : ℕ in atTop, (2*(N:ℝ))^(1/3:ℝ)+((L:ℝ)-1)/(6*L) ≤ (minMaximalSidonSet N:ℝ) := by
  let R:=100*L^2
  filter_upwards [eventually_ge_atTop (R^3+R+1)] with N hN
  obtain ⟨A,hA,eq⟩:=minMaximalSidonSet_attained N
  have ht : R≤A.card := by
    by_contra! small
    have h:=sidon_cover_count hA
    have hp:=Nat.pow_le_pow_left small.le 3
    omega
  rw [←eq]
  exact additive_correction hA L hL ht

private theorem eventually_one_sixth (ε : ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (2*(N:ℝ))^(1/3:ℝ)+(1/6-ε) ≤ (minMaximalSidonSet N:ℝ) := by
  obtain ⟨L,hL⟩:=exists_nat_gt (1/ε)
  have hp : 0 < (L:ℝ) := lt_trans (by positivity) hL
  have hLp : 0 < L := by exact_mod_cast hp
  have herr : 1 < (L:ℝ)*ε := (div_lt_iff₀ he).mp hL
  filter_upwards [eventually_minimum L hLp] with N hn
  apply le_trans _ hn
  apply add_le_add (le_refl _)
  apply (le_div_iff₀ (by positivity : 0 < 6*(L:ℝ))).mpr
  nlinarith




/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with Codex.
Moment obstruction for a threefold signed sum of independent samples. -/
private def sidonMoment_triples (A : Finset ℕ) := A ×ˢ (A ×ˢ A)
private def sidonMoment_obs (X : ℕ → ℝ) (p : ℕ × ℕ × ℕ) := X p.1+X p.2.1-X p.2.2
private noncomputable def sidonMoment_moment (A : Finset ℕ) (X : ℕ → ℝ) (k : ℕ) := (∑ a ∈ A, X a ^ k)/(A.card : ℝ)
private noncomputable def sidonMoment_tm (A : Finset ℕ) (X : ℕ → ℝ) (k : ℕ) :=
  (∑ p ∈ sidonMoment_triples A, sidonMoment_obs X p ^ k)/(A.card : ℝ)^3
private theorem sidonMoment_factor (A : Finset ℕ) (X : ℕ → ℝ) (i j k : ℕ) :
  (∑ p ∈ sidonMoment_triples A, X p.1^i * X p.2.1^j * X p.2.2^k) =
    (∑ a ∈ A, X a^i) * (∑ a ∈ A, X a^j) * (∑ a ∈ A, X a^k) := by
  simp only [sidonMoment_triples,Finset.sum_product]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul]
private theorem sidonMoment_mean_square (A : Finset ℕ) (X : ℕ → ℝ) (ha : A.Nonempty) :
    sidonMoment_moment A X 2 ^ 2 ≤ sidonMoment_moment A X 4 := by
  have hpos : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr ha
  have h:=sum_nonneg (s:=A) (fun i _ => sq_nonneg (X i^2-sidonMoment_moment A X 2))
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib] at h
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum] at h
  simp only [sum_const,nsmul_eq_mul] at h
  simp_rw [←pow_mul] at h
  unfold sidonMoment_moment at *
  field_simp at h ⊢
  nlinarith


private theorem sidonMoment_triple2 (A : Finset ℕ) (X : ℕ → ℝ) (hA : A.Nonempty)
    (hz : (∑ a ∈ A, X a)=0) : sidonMoment_tm A X 2=3*sidonMoment_moment A X 2 := by
  have hpos : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr hA
  have expand (p : ℕ × ℕ × ℕ) : sidonMoment_obs X p ^ 2 = (1:ℝ)*(X p.1^0 * X p.2.1^0 * X p.2.2^2) + (-2:ℝ)*(X p.1^0 * X p.2.1^1 * X p.2.2^1) + (1:ℝ)*(X p.1^0 * X p.2.1^2 * X p.2.2^0) + (-2:ℝ)*(X p.1^1 * X p.2.1^0 * X p.2.2^1) + (2:ℝ)*(X p.1^1 * X p.2.1^1 * X p.2.2^0) + (1:ℝ)*(X p.1^2 * X p.2.1^0 * X p.2.2^0) := by unfold sidonMoment_obs; ring
  unfold sidonMoment_tm sidonMoment_moment
  simp_rw [expand]
  simp only [sum_add_distrib,←Finset.mul_sum]
  simp only [sidonMoment_factor]
  simp only [pow_zero,pow_one,hz,sum_const,nsmul_eq_mul]
  field_simp
  <;> ring
private theorem sidonMoment_triple4 (A : Finset ℕ) (X : ℕ → ℝ) (hA : A.Nonempty)
    (hz : (∑ a ∈ A, X a)=0) : sidonMoment_tm A X 4=3*sidonMoment_moment A X 4+18*(sidonMoment_moment A X 2)^2 := by
  have hpos : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr hA
  have expand (p : ℕ × ℕ × ℕ) : sidonMoment_obs X p ^ 4 = (1:ℝ)*(X p.1^0 * X p.2.1^0 * X p.2.2^4) + (-4:ℝ)*(X p.1^0 * X p.2.1^1 * X p.2.2^3) + (6:ℝ)*(X p.1^0 * X p.2.1^2 * X p.2.2^2) + (-4:ℝ)*(X p.1^0 * X p.2.1^3 * X p.2.2^1) + (1:ℝ)*(X p.1^0 * X p.2.1^4 * X p.2.2^0) + (-4:ℝ)*(X p.1^1 * X p.2.1^0 * X p.2.2^3) + (12:ℝ)*(X p.1^1 * X p.2.1^1 * X p.2.2^2) + (-12:ℝ)*(X p.1^1 * X p.2.1^2 * X p.2.2^1) + (4:ℝ)*(X p.1^1 * X p.2.1^3 * X p.2.2^0) + (6:ℝ)*(X p.1^2 * X p.2.1^0 * X p.2.2^2) + (-12:ℝ)*(X p.1^2 * X p.2.1^1 * X p.2.2^1) + (6:ℝ)*(X p.1^2 * X p.2.1^2 * X p.2.2^0) + (-4:ℝ)*(X p.1^3 * X p.2.1^0 * X p.2.2^1) + (4:ℝ)*(X p.1^3 * X p.2.1^1 * X p.2.2^0) + (1:ℝ)*(X p.1^4 * X p.2.1^0 * X p.2.2^0) := by unfold sidonMoment_obs; ring
  unfold sidonMoment_tm sidonMoment_moment
  simp_rw [expand]
  simp only [sum_add_distrib,←Finset.mul_sum]
  simp only [sidonMoment_factor]
  simp only [pow_zero,pow_one,hz,sum_const,nsmul_eq_mul]
  field_simp
  <;> ring

private theorem sidonMoment_kurtosis (A : Finset ℕ) (X : ℕ → ℝ) (hA : A.Nonempty) (hz : (∑ a ∈ A,X a)=0) :
    7*(sidonMoment_tm A X 2)^2 ≤ 3*sidonMoment_tm A X 4 := by
  rw [sidonMoment_triple2 _ _ hA hz,sidonMoment_triple4 _ _ hA hz]
  nlinarith [sidonMoment_mean_square A X hA]

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
private def sidonMoment_grid (n : ℕ) := Icc 1 n
private theorem sidonMoment_grid_card (n : ℕ) : (sidonMoment_grid n).card=n := by simp [sidonMoment_grid,Nat.card_Icc]
private noncomputable def sidonMoment_coord (n : ℕ) (x : ℤ) : ℝ := (2*(x:ℝ)-((n:ℝ)+1))/n
private noncomputable def sidonMoment_gridAvg (n : ℕ) (F : ℤ → ℝ) := (∑ x ∈ sidonMoment_grid n, F x)/(n:ℝ)
private theorem sidonMoment_sums0 (n : ℕ) : 1*(∑ i ∈ sidonMoment_grid n,(i:ℝ)^0)=(n:ℝ) := by
  induction n with
  | zero => simp [sidonMoment_grid]
  | succ n ih =>
    have eq : sidonMoment_grid (n+1)=insert (n+1) (sidonMoment_grid n) := by ext i; simp [sidonMoment_grid]; omega
    rw [eq,sum_insert (by simp [sidonMoment_grid])]
    push_cast
    nlinarith
private theorem sidonMoment_sums1 (n : ℕ) : 2*(∑ i ∈ sidonMoment_grid n,(i:ℝ)^1)=(n:ℝ)*(n+1) := by
  induction n with
  | zero => simp [sidonMoment_grid]
  | succ n ih =>
    have eq : sidonMoment_grid (n+1)=insert (n+1) (sidonMoment_grid n) := by ext i; simp [sidonMoment_grid]; omega
    rw [eq,sum_insert (by simp [sidonMoment_grid])]
    push_cast
    nlinarith
private theorem sidonMoment_sums2 (n : ℕ) : 6*(∑ i ∈ sidonMoment_grid n,(i:ℝ)^2)=(n:ℝ)*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp [sidonMoment_grid]
  | succ n ih =>
    have eq : sidonMoment_grid (n+1)=insert (n+1) (sidonMoment_grid n) := by ext i; simp [sidonMoment_grid]; omega
    rw [eq,sum_insert (by simp [sidonMoment_grid])]
    push_cast
    nlinarith
private theorem sidonMoment_sums3 (n : ℕ) : 4*(∑ i ∈ sidonMoment_grid n,(i:ℝ)^3)=(n:ℝ)^2*(n+1)^2 := by
  induction n with
  | zero => simp [sidonMoment_grid]
  | succ n ih =>
    have eq : sidonMoment_grid (n+1)=insert (n+1) (sidonMoment_grid n) := by ext i; simp [sidonMoment_grid]; omega
    rw [eq,sum_insert (by simp [sidonMoment_grid])]
    push_cast
    nlinarith
private theorem sidonMoment_sums4 (n : ℕ) : 30*(∑ i ∈ sidonMoment_grid n,(i:ℝ)^4)=(n:ℝ)*(n+1)*(2*n+1)*(3*n^2+3*n-1) := by
  induction n with
  | zero => simp [sidonMoment_grid]
  | succ n ih =>
    have eq : sidonMoment_grid (n+1)=insert (n+1) (sidonMoment_grid n) := by ext i; simp [sidonMoment_grid]; omega
    rw [eq,sum_insert (by simp [sidonMoment_grid])]
    push_cast
    nlinarith
private theorem sidonMoment_centered2 (n : ℕ) (hn : 0 < n) (a : ℝ) :
    sidonMoment_gridAvg n (fun x => (sidonMoment_coord n x-a)^2) = ((n:ℝ)^2-1)/(3*(n:ℝ)^2)+a^2 := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have expn (x : ℕ) : (sidonMoment_coord n x-a)^2=((1:ℝ)*(2/(n:ℝ))^0*(-(((n:ℝ)+1)/n)-a)^2)*(x:ℝ)^0+((2:ℝ)*(2/(n:ℝ))^1*(-(((n:ℝ)+1)/n)-a)^1)*(x:ℝ)^1+((1:ℝ)*(2/(n:ℝ))^2*(-(((n:ℝ)+1)/n)-a)^0)*(x:ℝ)^2 := by unfold sidonMoment_coord; push_cast; ring
  unfold sidonMoment_gridAvg
  simp_rw [expn]
  simp only [sum_add_distrib,←Finset.mul_sum]
  have hs0 : (∑ i ∈ sidonMoment_grid n,(i:ℝ)^0)=((n:ℝ))/1 := by linarith [sidonMoment_sums0 n]
  have hs1 : (∑ i ∈ sidonMoment_grid n,(i:ℝ)^1)=((n:ℝ)*(n+1))/2 := by linarith [sidonMoment_sums1 n]
  have hs2 : (∑ i ∈ sidonMoment_grid n,(i:ℝ)^2)=((n:ℝ)*(n+1)*(2*n+1))/6 := by linarith [sidonMoment_sums2 n]
  rw [hs0,hs1,hs2]
  field_simp
  <;> ring
private theorem sidonMoment_centered4 (n : ℕ) (hn : 0 < n) (a : ℝ) :
    sidonMoment_gridAvg n (fun x => (sidonMoment_coord n x-a)^4) = (((n:ℝ)^2-1)*(3*(n:ℝ)^2-7))/(15*(n:ℝ)^4)+6*a^2*(((n:ℝ)^2-1)/(3*(n:ℝ)^2))+a^4 := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have expn (x : ℕ) : (sidonMoment_coord n x-a)^4=((1:ℝ)*(2/(n:ℝ))^0*(-(((n:ℝ)+1)/n)-a)^4)*(x:ℝ)^0+((4:ℝ)*(2/(n:ℝ))^1*(-(((n:ℝ)+1)/n)-a)^3)*(x:ℝ)^1+((6:ℝ)*(2/(n:ℝ))^2*(-(((n:ℝ)+1)/n)-a)^2)*(x:ℝ)^2+((4:ℝ)*(2/(n:ℝ))^3*(-(((n:ℝ)+1)/n)-a)^1)*(x:ℝ)^3+((1:ℝ)*(2/(n:ℝ))^4*(-(((n:ℝ)+1)/n)-a)^0)*(x:ℝ)^4 := by unfold sidonMoment_coord; push_cast; ring
  unfold sidonMoment_gridAvg
  simp_rw [expn]
  simp only [sum_add_distrib,←Finset.mul_sum]
  have hs0 : (∑ i ∈ sidonMoment_grid n,(i:ℝ)^0)=((n:ℝ))/1 := by linarith [sidonMoment_sums0 n]
  have hs1 : (∑ i ∈ sidonMoment_grid n,(i:ℝ)^1)=((n:ℝ)*(n+1))/2 := by linarith [sidonMoment_sums1 n]
  have hs2 : (∑ i ∈ sidonMoment_grid n,(i:ℝ)^2)=((n:ℝ)*(n+1)*(2*n+1))/6 := by linarith [sidonMoment_sums2 n]
  have hs3 : (∑ i ∈ sidonMoment_grid n,(i:ℝ)^3)=((n:ℝ)^2*(n+1)^2)/4 := by linarith [sidonMoment_sums3 n]
  have hs4 : (∑ i ∈ sidonMoment_grid n,(i:ℝ)^4)=((n:ℝ)*(n+1)*(2*n+1)*(3*n^2+3*n-1))/30 := by linarith [sidonMoment_sums4 n]
  rw [hs0,hs1,hs2,hs3,hs4]
  field_simp
  <;> ring

private theorem sidonMoment_grid_gap {n : ℕ} (hn : 10 ≤ n) (a : ℝ) :
    1/20 ≤ 7*(sidonMoment_gridAvg n (fun x => (sidonMoment_coord n x-a)^2))^2 -
      3*sidonMoment_gridAvg n (fun x => (sidonMoment_coord n x-a)^4) := by
  have hpos : 0<n := by omega
  rw [sidonMoment_centered2 n hpos,sidonMoment_centered4 n hpos]
  let v:=((n:ℝ)^2-1)/(3*(n:ℝ)^2)
  have sq:=sq_nonneg (2*a^2-v)
  have hreal : (10:ℝ)≤n := by exact_mod_cast hn
  have h0 : (n:ℝ)≠0 := by positivity
  have base : (1:ℝ)/20 ≤ 6*v^2-3*((((n:ℝ)^2-1)*(3*(n:ℝ)^2-7))/(15*(n:ℝ)^4)) := by
    dsimp [v]; field_simp; nlinarith [sq_nonneg ((n:ℝ)^2),sq_nonneg ((n:ℝ)-10)]
  change _≤7*(v+a^2)^2-3*(_+6*a^2*v+a^4)
  nlinarith

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with Codex.
The two permutations of each genuine off-diagonal obstruction provide two different sidonMoment_triples. -/
private def sidonMoment_bad (A : Finset ℕ) :=
  A ∪ (A ×ˢ A).image (fun p => (p.1+p.2)/2) ∪ (A ×ˢ A).image (fun p => 2*p.1-p.2)
private theorem sidonMoment_bad_card (A : Finset ℕ) : (sidonMoment_bad A).card ≤ A.card+2*A.card^2 := by
  unfold sidonMoment_bad
  apply (card_union_le ..).trans
  have h1:=card_union_le A ((A ×ˢ A).image (fun p => (p.1+p.2)/2))
  have h2:=card_image_le (s:=A ×ˢ A) (f:=fun p => (p.1+p.2)/2)
  have h3:=card_image_le (s:=A ×ˢ A) (f:=fun p => 2*p.1-p.2)
  rw [card_product] at h2 h3
  nlinarith
private abbrev sidonMoment_Space := ℕ × ℕ × ℕ
private def sidonMoment_value (p : sidonMoment_Space) : ℤ := (p.1:ℤ)+p.2.1-p.2.2
private def sidonMoment_flip (p : sidonMoment_Space) : sidonMoment_Space := (p.2.1,p.1,p.2.2)
private theorem sidonMoment_two_witnesses {A : Finset ℕ} {N i : ℕ}
    (hA : Set.IsMaximalSidonSetIn (A : Set ℕ) N) (hi : i∈sidonMoment_grid N) (hb : i∉sidonMoment_bad A) :
    ∃ p ∈ sidonMoment_triples A, sidonMoment_value p=(i:ℤ) ∧ p.1<p.2.1 := by
  have avoidA : i∉A := fun h => hb (mem_union_left _ (mem_union_left _ h))
  have hbad:=hA.2.2 (mem_Icc.mp hi) avoidA
  have cond:=mt (Set.IsSidon.insert hA.2.1).mpr hbad
  push_neg at cond
  obtain ⟨_,c,hc,a,ha,hh⟩:=cond
  have nohalf : i+i≠c+a := by
    intro e
    exact hb (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(c,a),mem_product.mpr ⟨hc,ha⟩,by change (c+a)/2=i;omega⟩)))
  obtain ⟨b,hb',eq⟩:=hh nohalf
  by_cases he : a=b
  · subst b
    exact (hb (mem_union_right _ (mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,by change 2*a-c=i;omega⟩))).elim
  rcases lt_or_gt_of_ne he with h|h
  · exact ⟨(a,b,c),mem_product.mpr ⟨ha,mem_product.mpr ⟨hb',hc⟩⟩,by unfold sidonMoment_value;dsimp;omega,h⟩
  · exact ⟨(b,a,c),mem_product.mpr ⟨hb',mem_product.mpr ⟨ha,hc⟩⟩,by unfold sidonMoment_value;dsimp;omega,h⟩
private theorem sidonMoment_weighted_cover {A : Finset ℕ} {N : ℕ} (hA : Set.IsMaximalSidonSetIn (A : Set ℕ) N)
    (F : ℤ → ℝ) (B : ℝ) (hB : 0≤B) (bound : ∀ x∈sidonMoment_grid N, F x≤B)
    (pos : ∀ p∈sidonMoment_triples A, 0≤F (sidonMoment_value p)) :
    2*(∑ x ∈ sidonMoment_grid N,F x) ≤ (∑ p ∈ sidonMoment_triples A,F (sidonMoment_value p))+2*(A.card+2*(A.card:ℝ)^2)*B := by
  classical
  let G:=sidonMoment_grid N \ sidonMoment_bad A
  have selectW (i : ℕ) : ∃ p : sidonMoment_Space, i∈G → p∈sidonMoment_triples A ∧ sidonMoment_value p=(i:ℤ) ∧ p.1<p.2.1 := by
    by_cases h : i∈G
    · obtain ⟨p,hm,hv,hlt⟩:=sidonMoment_two_witnesses hA (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
      exact ⟨p,fun _ => ⟨hm,hv,hlt⟩⟩
    · exact ⟨(0,0,0),fun e => (h e).elim⟩
  choose w hw using selectW
  let C:=G ×ˢ (univ : Finset Bool)
  let f (x : ℕ × Bool) := if x.2 then sidonMoment_flip (w x.1) else w x.1
  have recov (x : ℕ × Bool) (hx : x∈C) : sidonMoment_value (f x)=(x.1:ℤ) := by
    obtain ⟨_,hv,_⟩:=hw x.1 (mem_product.mp hx).1
    dsimp [f]; split
    · simpa [sidonMoment_value,sidonMoment_flip,add_comm] using hv
    · exact hv
  have inj : Set.InjOn f (C:Set _) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have er:= (recov _ hab).symm.trans ((congrArg sidonMoment_value he).trans (recov _ hcd))
    have eq : a=c := by exact_mod_cast er
    subst c
    have hlt:=(hw a (mem_product.mp hab).1).2.2
    cases b <;> cases d <;> first | rfl | (have h:=congrArg Prod.fst he; dsimp [f,sidonMoment_flip] at h; omega)
  have sub : C.image f ⊆ sidonMoment_triples A := by
    rintro p hp
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hp
    have hm:=(hw x.1 (mem_product.mp hx).1).1
    dsimp [f]; split
    · obtain ⟨h1,h2⟩:=mem_product.mp hm
      exact mem_product.mpr ⟨(mem_product.mp h2).1,mem_product.mpr ⟨h1,(mem_product.mp h2).2⟩⟩
    · exact hm
  have count : 2*(∑ i∈G,F i) ≤ ∑ p∈sidonMoment_triples A,F (sidonMoment_value p) := by
    calc
      _ = ∑ p∈C,F p.1 := by simp [C,sum_product,←Finset.mul_sum,←Finset.sum_mul,mul_comm 2]
      _ = ∑ p∈C,F (sidonMoment_value (f p)) := sum_congr rfl (fun p hp => by rw [recov p hp])
      _ = ∑ p∈C.image f,F (sidonMoment_value p) := (sum_image (f:=fun p => F (sidonMoment_value p)) inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => pos p hp)
  let H := sidonMoment_grid N ∩ sidonMoment_bad A
  have hsum : (∑ x∈G,F x)+(∑ x∈H,F x)=∑ x∈sidonMoment_grid N,F x := by
    have eq : sidonMoment_grid N \ H=G := by ext z; simp [G,H]
    rw [←eq]; exact sum_sdiff inter_subset_left
  have hH : (∑ x∈H,F x) ≤ (H.card:ℝ)*B := by
    simpa using (sum_le_sum (s:=H) (g:=fun _ => B) (fun x hx => bound x (mem_inter.mp hx).1))
  have hcard : H.card≤A.card+2*A.card^2 := (card_le_card inter_subset_right).trans (sidonMoment_bad_card A)
  have hcard' : (H.card:ℝ)≤A.card+2*(A.card:ℝ)^2 := by exact_mod_cast hcard
  nlinarith [mul_le_mul_of_nonneg_right hcard' hB]

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
private noncomputable def sidonMoment_trAvg (A : Finset ℕ) (F : ℤ → ℝ) :=
  (∑ p ∈ sidonMoment_triples A, F (sidonMoment_value p))/(A.card:ℝ)^3
private theorem sidonMoment_transfer_one {n s e U V B : ℝ} (hn : 0<n) (hB : 0≤B)
    (hs : s ≤ (2+1/65536)*n) (he : e≤n/65536) (hv : 0≤V) (hv' : V≤B)
    (h : 2*n*U ≤ s*V+2*e*B) : U≤V+B/32768 := by
  apply (mul_le_mul_iff_right₀ (show 0<2*n by positivity)).mp
  nlinarith only [h,mul_le_mul_of_nonneg_right hs hv,
    mul_le_mul_of_nonneg_right he hB, mul_le_mul_of_nonneg_left hv' hn.le,
    mul_nonneg hn.le hB]
private theorem sidonMoment_transfer {A : Finset ℕ} {n : ℕ} (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n)
    (hn : 0<n) (ha : A.Nonempty)
    (hs : (A.card:ℝ)^3 ≤ (2+1/65536)*(n:ℝ))
    (he : (A.card:ℝ)+2*(A.card:ℝ)^2≤(n:ℝ)/65536)
    (F : ℤ → ℝ) (B : ℝ) (hB : 0≤B)
    (hg : ∀ x∈sidonMoment_grid n, 0≤F x ∧ F x≤B)
    (ht : ∀ p∈sidonMoment_triples A, 0≤F (sidonMoment_value p) ∧ F (sidonMoment_value p)≤B) :
    sidonMoment_gridAvg n F≤ sidonMoment_trAvg A F+B/32768 ∧ sidonMoment_trAvg A F≤ sidonMoment_gridAvg n F+B/32768 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have ht' : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have cc : ((sidonMoment_triples A).card:ℝ)=(A.card:ℝ)^3 := by simp [sidonMoment_triples,card_product];ring
  have sumg (f : ℤ → ℝ) : (∑ x ∈ sidonMoment_grid n,f x)=(n:ℝ)*sidonMoment_gridAvg n f := by
    unfold sidonMoment_gridAvg; field_simp
  have sumt (f : ℤ → ℝ) : (∑ p ∈ sidonMoment_triples A,f (sidonMoment_value p))=(A.card:ℝ)^3*sidonMoment_trAvg A f := by
    unfold sidonMoment_trAvg; field_simp
  have step (f : ℤ → ℝ) (bg : ∀ x∈sidonMoment_grid n, f x≤B)
      (bt : ∀ p∈sidonMoment_triples A, 0≤f (sidonMoment_value p) ∧ f (sidonMoment_value p)≤B) : sidonMoment_gridAvg n f ≤ sidonMoment_trAvg A f+B/32768 := by
    have posV : 0≤ sidonMoment_trAvg A f := div_nonneg (sum_nonneg (fun p hp => (bt p hp).1)) (by positivity)
    have maxV : sidonMoment_trAvg A f≤B := by
      apply (div_le_iff₀ (by positivity : 0<(A.card:ℝ)^3)).mpr
      calc
        _ ≤ ∑ _p∈sidonMoment_triples A,B := sum_le_sum (fun p hp => (bt p hp).2)
        _ = _ := by simp only [sum_const,nsmul_eq_mul,cc];ring
    have cov:=sidonMoment_weighted_cover hA f B hB bg (fun p hp => (bt p hp).1)
    rw [sumg,sumt] at cov
    exact sidonMoment_transfer_one hn' hB hs he posV maxV (by linarith)
  refine ⟨step F (fun x hx => (hg x hx).2) ht,?_⟩
  have rev:=step (fun x => B-F x) (fun x hx => by linarith [(hg x hx).1])
    (fun p hp => by constructor <;> linarith [(ht p hp).1,(ht p hp).2])
  have ig : sidonMoment_gridAvg n (fun x => B-F x)=B-sidonMoment_gridAvg n F := by
    unfold sidonMoment_gridAvg; simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,sidonMoment_grid_card];field_simp
  have it : sidonMoment_trAvg A (fun x => B-F x)=B-sidonMoment_trAvg A F := by
    unfold sidonMoment_trAvg; simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,cc];field_simp
  rw [ig,it] at rev
  linarith

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
private theorem sidonMoment_coord_range {n x : ℕ} (hn : 0<n) (hx : x∈sidonMoment_grid n) :
    -1≤ sidonMoment_coord n x ∧ sidonMoment_coord n x≤1 := by
  obtain ⟨hl,hr⟩:=mem_Icc.mp hx
  have h : (0:ℝ)<n := by exact_mod_cast hn
  have l : (1:ℝ)≤x := by exact_mod_cast hl
  have r : (x:ℝ)≤n := by exact_mod_cast hr
  unfold sidonMoment_coord; push_cast
  exact ⟨(le_div_iff₀ h).mpr (by linarith),(div_le_iff₀ h).mpr (by linarith)⟩
private theorem sidonMoment_powers_range {x : ℝ} (l : -4≤x) (r : x≤4) :
    (0≤x^2 ∧ x^2≤16) ∧ (0≤x^4 ∧ x^4≤256) := by
  have h : x^2≤16 := by nlinarith [mul_nonneg (sub_nonneg.mpr r) (show 0≤4+x by linarith)]
  exact ⟨⟨sq_nonneg _,h⟩,⟨by positivity,by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤16+x^2 by positivity)]⟩⟩
private theorem sidonMoment_moment_conflict {U T V W : ℝ}
    (hu : 0≤U) (ht : 0≤T) (hU : U≤2)
    (close2 : U≤T+16/32768) (close4 : W≤V+256/32768)
    (gridgap : 1/20≤7*U^2-3*V) (kurt : 7*T^2≤3*W) : False := by
  have dif : U^2≤T^2+4*(16/32768) := by
    rcases le_total U T with h|h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht hu)]
    · nlinarith only [mul_le_mul_of_nonneg_right (show U-T≤16/32768 by linarith) (add_nonneg hu ht),
        show U+T≤4 by linarith]
  linarith
/-- For large intervals, doubling the sidonMoment_grid count alone misses a positive proportion of sidonMoment_triples. -/
private theorem sidonMoment_maximal_sidon_cubic_gap {n : ℕ} {A : Finset ℕ}
    (hn : (1048577:ℕ)^3≤n) (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n) :
    131073*n<65536*A.card^3 := by
  by_contra! contrary
  have cardlo : 1048576≤A.card := by
    by_contra! small
    have cube:=Nat.pow_le_pow_left (show A.card≤1048576 by omega) 3
    have ct:=sidon_cover_count hA
    omega
  have ha:=card_pos.mp (show 0<A.card by omega)
  have hn0 : 0<n := by omega
  have hr : 0<(n:ℝ) := by exact_mod_cast hn0
  have hc : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have big : (1048576:ℝ)≤A.card := by exact_mod_cast cardlo
  have lim : 65536*(A.card:ℝ)^3≤131073*(n:ℝ) := by exact_mod_cast contrary
  have hs : (A.card:ℝ)^3≤(2+1/65536)*(n:ℝ) := by linarith
  have exc : (A.card:ℝ)+2*(A.card:ℝ)^2≤(n:ℝ)/65536 := by
    have q := mul_le_mul_of_nonneg_right big (sq_nonneg (A.card:ℝ))
    have u := mul_le_mul_of_nonneg_right (show (1:ℝ)≤A.card by linarith) hc.le
    nlinarith only [q,u,lim]
  let a : ℝ := (∑ x∈A,sidonMoment_coord n x)/(A.card:ℝ)
  let X (x : ℕ) := sidonMoment_coord n x-a
  have ar (x : ℕ) (hx : x∈A) := sidonMoment_coord_range hn0 (show x∈sidonMoment_grid n from mem_Icc.mpr (hA.1 hx))
  have boundsA : -1≤a ∧ a≤1 := by
    constructor
    · apply (le_div_iff₀ hc).mpr
      have e:=(sum_le_sum (s:=A) (f:=fun _ => (-1:ℝ)) (g:=fun x : ℕ => sidonMoment_coord n x) (fun x hx => (ar x hx).1))
      simpa [mul_comm] using e
    · apply (div_le_iff₀ hc).mpr
      have e:=(sum_le_sum (s:=A) (f:=fun x : ℕ => sidonMoment_coord n x) (g:=fun _ => (1:ℝ)) (fun x hx => (ar x hx).2))
      simpa using e
  have zeroX : (∑ x∈A,X x)=0 := by
    simp only [X,sum_sub_distrib,sum_const,nsmul_eq_mul,a]
    field_simp <;> ring
  have evalT (p : sidonMoment_Space) : sidonMoment_coord n (sidonMoment_value p)-a=sidonMoment_obs X p := by
    simp only [sidonMoment_coord,sidonMoment_value,sidonMoment_obs,X,Int.cast_sub,Int.cast_add,Int.cast_natCast]
    ring
  have link (k : ℕ) : sidonMoment_trAvg A (fun z => (sidonMoment_coord n z-a)^k)=sidonMoment_tm A X k := by
    unfold sidonMoment_trAvg sidonMoment_tm; simp_rw [evalT]
  have bg (x : ℕ) (hx : x∈sidonMoment_grid n) := sidonMoment_powers_range (x:=sidonMoment_coord n x-a)
    (by linarith [(sidonMoment_coord_range hn0 hx).1,boundsA.2]) (by linarith [(sidonMoment_coord_range hn0 hx).2,boundsA.1])
  have bt (p : sidonMoment_Space) (hp : p∈sidonMoment_triples A) :
      (0≤(sidonMoment_coord n (sidonMoment_value p)-a)^2 ∧ (sidonMoment_coord n (sidonMoment_value p)-a)^2≤16) ∧
      (0≤(sidonMoment_coord n (sidonMoment_value p)-a)^4 ∧ (sidonMoment_coord n (sidonMoment_value p)-a)^4≤256) := by
    obtain ⟨h1,h23⟩:=mem_product.mp hp
    obtain ⟨h2,h3⟩:=mem_product.mp h23
    rw [evalT]; unfold sidonMoment_obs X
    apply sidonMoment_powers_range <;> linarith [(ar _ h1).1,(ar _ h1).2,(ar _ h2).1,(ar _ h2).2,
      (ar _ h3).1,(ar _ h3).2,boundsA.1,boundsA.2]
  have t2:=(sidonMoment_transfer hA hn0 ha hs exc (fun z => (sidonMoment_coord n z-a)^2) 16 (by norm_num)
      (fun x hx => (bg x hx).1) (fun p hp => (bt p hp).1)).1
  have t4:=(sidonMoment_transfer hA hn0 ha hs exc (fun z => (sidonMoment_coord n z-a)^4) 256 (by norm_num)
      (fun x hx => (bg x hx).2) (fun p hp => (bt p hp).2)).2
  rw [link] at t2 t4
  have u2 : sidonMoment_gridAvg n (fun z => (sidonMoment_coord n z-a)^2)≤2 := by
    rw [sidonMoment_centered2 n hn0]
    have hv : ((n:ℝ)^2-1)/(3*(n:ℝ)^2)≤1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (n:ℝ)])
    nlinarith [mul_nonneg (sub_nonneg.mpr boundsA.2) (show 0≤1+a by linarith [boundsA.1])]
  exact sidonMoment_moment_conflict (div_nonneg (sum_nonneg (fun x _ => sq_nonneg _)) hr.le)
    (div_nonneg (sum_nonneg (fun p _ => sq_nonneg _)) (by positivity))
    u2 t2 t4 (sidonMoment_grid_gap (n:=n) (by omega) a) (sidonMoment_kurtosis A X ha zeroX)

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex.
Two frequencies of a finite measure on the unit circle satisfy an elementary positivity inequality. -/
private theorem sidonMoment_unit_direction (z : ℂ) : ∃ w : ℂ, ‖w‖=1 ∧ (w*z).re=‖z‖ := by
  by_cases hz : z=0
  · exact ⟨1,by simp,by simp [hz]⟩
  have hp:=norm_pos_iff.mpr hz
  let w:=starRingEnd ℂ z/(‖z‖:ℂ)
  have unit : ‖w‖=1 := by simp [w,norm_div,Complex.norm_conj,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),hp.ne']
  refine ⟨w,unit,?_⟩
  have eq : w*z=(‖z‖:ℂ) := by
    calc
      _ = ((starRingEnd ℂ z)*z)/(‖z‖:ℂ) := by dsimp [w];ring
      _ = (Complex.normSq z:ℂ)/(‖z‖:ℂ) := by rw [Complex.normSq_eq_conj_mul_self]
      _ = _ := by rw [←Complex.sq_norm,Complex.ofReal_pow];field_simp
  simp [eq]
private theorem sidonMoment_phase_square {z : ℂ} (h : ‖z‖=1) : 2*z.re^2=1+(z^2).re := by
  have hn:=Complex.sq_norm z
  rw [h,Complex.normSq_apply] at hn
  simp only [pow_two,Complex.mul_re]
  nlinarith
private theorem sidonMoment_two_frequencies (A : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ i∈A, ‖f i‖=1) :
    2*‖∑ i∈A,f i‖^2 ≤ (A.card:ℝ)^2+(A.card:ℝ)*‖∑ i∈A,(f i)^2‖ := by
  obtain ⟨w,hw,he⟩:=sidonMoment_unit_direction (∑ i∈A,f i)
  let r (i : ℕ) := (w*f i).re
  have eq : (∑ i∈A,r i)=‖∑ i∈A,f i‖ := by simpa only [r,Finset.mul_sum,Complex.re_sum] using he
  have h:=sq_sum_le_card_mul_sum_sq (s:=A) (f:=r)
  rw [eq] at h
  have term (i : ℕ) (hi : i∈A) : 2*(r i)^2=1+(w^2*(f i)^2).re := by
    simpa only [r,mul_pow] using sidonMoment_phase_square (z:=w*f i) (by simp [norm_mul,hw,hf i hi])
  have db : 2*(∑ i∈A,(r i)^2)=(A.card:ℝ)+(w^2*∑ i∈A,(f i)^2).re := by
    calc
      _ = ∑ i∈A,2*(r i)^2 := Finset.mul_sum ..
      _ = ∑ i∈A,(1+(w^2*(f i)^2).re) := sum_congr rfl term
      _ = _ := by simp [sum_add_distrib,Finset.mul_sum,Complex.re_sum]
  have bound:=Complex.re_le_norm (w^2*∑ i∈A,(f i)^2)
  rw [norm_mul,norm_pow,hw] at bound
  have d : 2*(∑ i∈A,(r i)^2)≤(A.card:ℝ)+‖∑ i∈A,(f i)^2‖ := by linarith
  nlinarith only [h,mul_le_mul_of_nonneg_left d (show 0≤(A.card:ℝ) by positivity)]

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
private theorem sidonMoment_grid_geom (n : ℕ) (z : ℂ) :
    (∑ i∈sidonMoment_grid n,z^i) = z* ∑ i∈range n,z^i := by
  induction n with
  | zero => simp [sidonMoment_grid]
  | succ n ih =>
    have eq : sidonMoment_grid (n+1)=insert (n+1) (sidonMoment_grid n) := by ext i; simp [sidonMoment_grid]; omega
    rw [eq,sum_insert (by simp [sidonMoment_grid]),sum_range_succ,ih,pow_succ];ring
private theorem sidonMoment_grid_character {n : ℕ} (hn : 1<n) :
    ∃ z : ℂ, ‖z‖=1 ∧ (19/30:ℝ)*n≤‖∑ i∈sidonMoment_grid n,z^i‖ ∧ (∑ i∈sidonMoment_grid n,(z^2)^i)=0 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hnC : (n:ℂ)≠0 := by exact_mod_cast (show n≠0 by omega)
  let θ : ℝ := Real.pi/n
  let z := Complex.exp (Complex.I*(θ:ℂ))
  have unit : ‖z‖=1 := by simp [z,Complex.norm_exp]
  have power : z^n=(-1:ℂ) := by
    rw [show z^n=Complex.exp ((n:ℂ)*(Complex.I*(θ:ℂ))) from (Complex.exp_nat_mul _ _).symm]
    convert Complex.exp_pi_mul_I using 2
    dsimp [θ];push_cast;field_simp
  have sq : z^2=Complex.exp (2*Real.pi*Complex.I/n) := by
    dsimp [z,θ];rw [←Complex.exp_nat_mul];push_cast;ring
  have second : (∑ i∈sidonMoment_grid n,(z^2)^i)=0 := by
    rw [sidonMoment_grid_geom,sq,(Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero hn,mul_zero]
  let S:=∑ i∈range n,z^i
  have product : S*(z-1)=(-1:ℂ)-1 := (geom_sum_mul z n).trans (by rw [power])
  have size : ‖S‖*‖z-1‖=2 := by
    rw [←norm_mul,product,show (-1:ℂ)-1=(-2:ℝ) by norm_num]
    norm_num
  have chord : ‖z-1‖ ≤ Real.pi/n := by
    simpa only [z,θ,Real.norm_eq_abs,abs_of_nonneg (div_nonneg Real.pi_pos.le hn'.le)] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ))
  have low : (19/30:ℝ)*n≤‖S‖ := by
    have gain:=mul_le_mul_of_nonneg_left chord (norm_nonneg S)
    rw [size] at gain
    have e : 2*(n:ℝ)≤‖S‖*Real.pi := (le_div_iff₀ hn').mp (by simpa [mul_div_assoc] using gain)
    nlinarith only [e,mul_le_mul_of_nonneg_left Real.pi_lt_d2.le (norm_nonneg S)]
  refine ⟨z,unit,?_,second⟩
  simpa only [sidonMoment_grid_geom,norm_mul,unit,one_mul,S] using low

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex.
The excess mass in the signed-triple count controls every unit-circle Fourier coefficient. -/
private theorem sidonMoment_complex_cover {A : Finset ℕ} {n : ℕ} (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n)
    (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖=1) :
    ‖(∑ p∈sidonMoment_triples A,f (sidonMoment_value p))-2*(∑ i∈sidonMoment_grid n,f i)‖ ≤
      (A.card:ℝ)^3-2*n+4*(A.card+2*(A.card:ℝ)^2) := by
  obtain ⟨w,hw,hd⟩:=sidonMoment_unit_direction ((∑ p∈sidonMoment_triples A,f (sidonMoment_value p))-2*(∑ i∈sidonMoment_grid n,f i))
  have bound (x : ℤ) : -1≤(w*f x).re ∧ (w*f x).re≤1 := by
    simpa only [norm_mul,hw,hf,one_mul] using abs_le.mp (Complex.abs_re_le_norm (w*f x))
  have c:=sidonMoment_weighted_cover hA (fun x => 1-(w*f x).re) 2 (by norm_num)
    (fun x _ => by linarith [(bound x).1]) (fun p _ => by linarith [(bound (sidonMoment_value p)).2])
  have cc : ((sidonMoment_triples A).card:ℝ)=(A.card:ℝ)^3 := by simp [sidonMoment_triples,card_product];ring
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sidonMoment_grid_card,cc] at c
  rw [←hd,mul_sub,show w*(2*∑ i∈sidonMoment_grid n,f i)=(w*∑ i∈sidonMoment_grid n,f i)+(w*∑ i∈sidonMoment_grid n,f i) by ring]
  simp only [Complex.sub_re,Complex.add_re,Finset.mul_sum,Complex.re_sum]
  linarith
private theorem sidonMoment_triple_fourier (A : Finset ℕ) {z : ℂ} (hz : ‖z‖=1) :
    ‖∑ p∈sidonMoment_triples A,z^(sidonMoment_value p)‖=‖∑ i∈A,z^i‖^3 := by
  have hne : z≠0 := by intro h; simp [h] at hz
  have tf (p : sidonMoment_Space) : z^(sidonMoment_value p)=z^p.1*z^p.2.1*(starRingEnd ℂ (z^p.2.2)) := by
    simp only [sidonMoment_value,zpow_sub₀ hne,zpow_add₀ hne,zpow_natCast,div_eq_mul_inv]
    rw [Complex.inv_eq_conj (by simp [norm_pow,hz])]
  simp_rw [tf]
  simp only [sidonMoment_triples,Finset.sum_product]
  simp_rw [←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul]
  rw [←map_sum,norm_mul,norm_mul,Complex.norm_conj];ring
private theorem sidonMoment_discrepancy {A : Finset ℕ} {n : ℕ} (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n)
    {z : ℂ} (hz : ‖z‖=1) :
    |‖∑ i∈A,z^i‖^3 - 2*‖∑ i∈sidonMoment_grid n,z^i‖| ≤
      (A.card:ℝ)^3-2*n+4*(A.card+2*(A.card:ℝ)^2) := by
  have h:=sidonMoment_complex_cover hA (fun x : ℤ => z^x) (fun x => by simp [norm_zpow,hz])
  simp only [zpow_natCast] at h
  have triangle:=(abs_norm_sub_norm_le (∑ p∈sidonMoment_triples A,z^(sidonMoment_value p)) (2*(∑ i∈sidonMoment_grid n,z^i))).trans h
  simpa only [sidonMoment_triple_fourier A hz,norm_mul,Complex.norm_ofNat] using triangle

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex.
The two-frequency obstruction gives a uniform finite bound with an explicit quadratic error. -/
private theorem sidonMoment_phase_conflict {n t e x y : ℝ} (hn : 0<n) (ht : 0≤t) (he : 0≤e)
    (hx : 0≤x) (hy : 0≤y)
    (h1 : 2*(19/30)*n ≤ x^3+t^3-2*n+4*e) (h2 : y^3 ≤ t^3-2*n+4*e)
    (hf : 2*x^2≤t^2+t*y) :
    2091*n < 1000*(t^3+5*e) := by
  by_contra! h
  have first : 33/40*t<x := by
    by_contra! small
    have p:=pow_le_pow_left₀ hx small 3
    nlinarith only [p,h1,h,he,hn]
  have second : y<9/25*t := by
    by_contra! big
    have p:=pow_le_pow_left₀ (by positivity : 0≤9/25*t) big 3
    nlinarith only [p,h2,h,he,hn]
  have hq:=pow_lt_pow_left₀ first (by positivity) (by decide : (2:ℕ)≠0)
  have hp : 0<t := by by_contra! nl; have eq : t=0 := le_antisymm nl ht; rw [eq] at second; linarith
  nlinarith only [hq,mul_lt_mul_of_pos_left second hp,hf,sq_nonneg t]
private theorem sidonMoment_maximal_sidon_fourier_finite {n : ℕ} {A : Finset ℕ} (hn : 1<n)
    (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n) :
    2091*n < 1000*(A.card^3+5*(A.card+2*A.card^2)) := by
  obtain ⟨z,hz,first,second⟩:=sidonMoment_grid_character hn
  have h1:=(abs_le.mp (sidonMoment_discrepancy hA hz)).1
  have h2:=(abs_le.mp (sidonMoment_discrepancy hA (z:=z^2) (by simp [norm_pow,hz]))).2
  rw [second,norm_zero,mul_zero,sub_zero] at h2
  have h:=sidonMoment_two_frequencies A (fun i => z^i) (fun i _ => by simp [norm_pow,hz])
  have sq (i : ℕ) : (z^i)^2=(z^2)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  simp_rw [sq] at h
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have r:=sidonMoment_phase_conflict (t:=(A.card:ℝ)) (e:=(A.card:ℝ)+2*(A.card:ℝ)^2)
    (x:=‖∑ i∈A,z^i‖) (y:=‖∑ i∈A,(z^2)^i‖)
    hp (by positivity) (by positivity) (norm_nonneg _) (norm_nonneg _) (by linarith) h2 h
  exact_mod_cast r
private theorem sidonMoment_maximal_sidon_fourier_gap {n : ℕ} {A : Finset ℕ}
    (hn : (1048577:ℕ)^3≤n) (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n) :
    209*n < 100*A.card^3 := by
  by_contra! contrary
  have cardlo : 1048576≤A.card := by
    by_contra! small
    have cube:=Nat.pow_le_pow_left (show A.card≤1048576 by omega) 3
    have ct:=sidon_cover_count hA
    omega
  have bd:=sidonMoment_maximal_sidon_fourier_finite (n:=n) (by omega) hA
  have q := Nat.mul_le_mul_right (A.card^2) cardlo
  have u : A.card≤A.card^2 := by nlinarith [Nat.mul_le_mul_right A.card (show 1≤A.card by omega)]
  nlinarith only [bd,q,u,contrary]

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex.
A disk constraint on a cubic Fourier coefficient gives a certified real-part bound. -/
private theorem sidonMoment_disk_barrier {P : ℂ} {c b g k d K : ℝ} (hc : 0≤c) (hc' : c≤K)
    (hb : 0<b) (hg : b≤g) (hk : 0≤k) (hd : 0≤d)
    (disk : ‖((c*‖P‖^2:ℝ):ℂ)*P-(g:ℂ)‖≤d)
    (cert : ∀ x : ℝ, b-d≤x → (K)*k^3*(2*b*x-b^2+d^2)<x^3) : k<P.re := by
  have gpos : 0<g := hb.trans_le hg
  let a := b/g
  have ha : 0≤a := div_nonneg hb.le gpos.le
  have ha' : a≤1 := (div_le_iff₀ gpos).mpr (by simpa using hg)
  have ag : a*g=b := div_mul_cancel₀ _ gpos.ne'
  let t:=a*c*‖P‖^2
  have ht : 0≤t := mul_nonneg (mul_nonneg ha hc) (sq_nonneg _)
  let W := (t:ℂ)*P
  have scale : W-(b:ℂ)=(a:ℂ)*(((c*‖P‖^2:ℝ):ℂ)*P-(g:ℂ)) := by
    rw [←ag];dsimp only [W,t];push_cast;ring
  have near : ‖W-(b:ℂ)‖≤d := by
    rw [scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left disk ha).trans (mul_le_of_le_one_left hd ha')
  have lx := (abs_le.mp ((Complex.abs_re_le_norm (W-(b:ℂ))).trans near)).1
  simp only [Complex.sub_re,Complex.ofReal_re] at lx
  have ub : ‖W‖^2≤2*b*W.re-b^2+d^2 := by
    have q:=pow_le_pow_left₀ (norm_nonneg _) near 2
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero] at q ⊢
    nlinarith only [q]
  by_contra! small
  have wr : W.re=t*P.re := by simp [W,Complex.mul_re]
  have wn : ‖W‖=t*‖P‖ := by simp [W,norm_mul,Real.norm_eq_abs,abs_of_nonneg ht]
  have wp : W.re^3≤t^3*k^3 := by
    rw [wr,mul_pow]
    exact mul_le_mul_of_nonneg_left ((Odd.pow_le_pow (by decide : Odd 3)).mpr small) (by positivity)
  have ac : a*c≤K := (mul_le_of_le_one_left hc ha').trans hc'
  have id : t^3*k^3=(a*c)*k^3*‖W‖^2 := by rw [wn];dsimp [t];ring
  rw [id] at wp
  have cpos : 0≤(K:ℝ)*k^3 := mul_nonneg (hc.trans hc') (pow_nonneg hk _)
  have cap := mul_le_mul_of_nonneg_right ac (show 0≤k^3*‖W‖^2 by positivity)
  nlinarith only [wp,cap,mul_le_mul_of_nonneg_left ub cpos,cert W.re (by linarith)]
private theorem sidonMoment_disk_first {P : ℂ} {c g : ℝ} (hc : 0≤c) (hc' : c≤1101/1000)
    (hg : 19/30≤g) (hd : ‖((c*‖P‖^2:ℝ):ℂ)*P-(g:ℂ)‖≤101/1000) : 783/1000<P.re := by
  apply sidonMoment_disk_barrier hc hc' (b:=19/30) (by norm_num) hg (by norm_num) (by norm_num) hd
  intro x hx
  have e:=mul_nonneg (sq_nonneg (x-533/1000)) (show 0≤x+2*(533/1000) by linarith)
  nlinarith only [hx,e]
private theorem sidonMoment_disk_third {P : ℂ} {c g : ℝ} (hc : 0≤c) (hc' : c≤1101/1000)
    (hg : 21/100≤g) (hd : ‖((c*‖P‖^2:ℝ):ℂ)*P-(g:ℂ)‖≤101/1000) : 44/100<P.re := by
  apply sidonMoment_disk_barrier hc hc' (b:=21/100) (by norm_num) hg (by norm_num) (by norm_num) hd
  intro x hx
  have e:=mul_nonneg (sq_nonneg (x-115/1000)) (show 0≤x+2*(115/1000) by linarith)
  nlinarith only [hx,e]

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex.
The centered sidonMoment_grid supported on a semicircle has opposite signs at harmonics one and three. -/
private noncomputable def sidonMoment_cisR (u : ℝ) : ℂ := Complex.exp ((u:ℂ)*Complex.I)
private theorem sidonMoment_cisR_add (u v : ℝ) : sidonMoment_cisR (u+v)=sidonMoment_cisR u*sidonMoment_cisR v := by
  simp only [sidonMoment_cisR,Complex.ofReal_add,add_mul,Complex.exp_add]
private theorem sidonMoment_cisR_norm (u : ℝ) : ‖sidonMoment_cisR u‖=1 := by simp [sidonMoment_cisR,Complex.norm_exp]
private theorem sidonMoment_cisR_real (u : ℝ) : (sidonMoment_cisR u).re=Real.cos u := Complex.exp_ofReal_mul_I_re _
private theorem sidonMoment_cisR_sine (u : ℝ) : sidonMoment_cisR u-sidonMoment_cisR (-u)=2*(Real.sin u:ℂ)*Complex.I := by
  simp only [sidonMoment_cisR,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_sin];ring
private noncomputable def sidonMoment_arc (n : ℕ) (a : ℝ) (x : ℤ) := sidonMoment_cisR ((2*(x:ℝ)-n-1)*a)
private theorem sidonMoment_telescope (n : ℕ) (F : ℤ → ℂ) :
    (∑ i∈sidonMoment_grid n,(F i-F ((i:ℤ)-1)))=F n-F 0 := by
  induction n with
  | zero => simp [sidonMoment_grid]
  | succ n ih =>
    have eq : sidonMoment_grid (n+1)=insert (n+1) (sidonMoment_grid n) := by ext i; simp [sidonMoment_grid]; omega
    rw [eq,sum_insert (by simp [sidonMoment_grid]),ih];push_cast;ring_nf
private theorem sidonMoment_grid_arc (n : ℕ) {a : ℝ} (ha : 0<Real.sin a) :
    (∑ i∈sidonMoment_grid n,sidonMoment_arc n a i)=((Real.sin (n*a)/Real.sin a:ℝ):ℂ) := by
  let F (x : ℤ):=sidonMoment_cisR ((2*(x:ℝ)-n)*a)
  have step (i : ℕ) : sidonMoment_arc n a i*(sidonMoment_cisR a-sidonMoment_cisR (-a))=F i-F ((i:ℤ)-1) := by
    simp only [sidonMoment_arc,F,mul_sub,←sidonMoment_cisR_add,Int.cast_natCast,Int.cast_sub,Int.cast_one]
    congr 1 <;> congr 1 <;> ring
  have eg := sidonMoment_telescope n F
  have hs : (∑ i∈sidonMoment_grid n,sidonMoment_arc n a i)*(sidonMoment_cisR a-sidonMoment_cisR (-a))=sidonMoment_cisR (n*a)-sidonMoment_cisR (-(n*a)) := by
    rw [Finset.sum_mul,sum_congr rfl (fun i _ => step i),eg]
    simp [F];ring_nf
  rw [sidonMoment_cisR_sine,sidonMoment_cisR_sine] at hs
  have nz : (Real.sin a:ℂ)≠0 := by exact_mod_cast ha.ne'
  apply mul_right_cancel₀ (b:=2*(Real.sin a:ℂ)*Complex.I) (mul_ne_zero (mul_ne_zero (by norm_num) nz) Complex.I_ne_zero)
  rw [hs,Complex.ofReal_div];field_simp
private theorem sidonMoment_arc_phases {n : ℕ} (hn : 2≤n) :
    ∃ a g h : ℝ, 19/30≤g ∧ 21/100≤h ∧ (n:ℝ)*a=Real.pi/2 ∧
      (∑ i∈sidonMoment_grid n,sidonMoment_arc n a i)=(n:ℂ)*g ∧
      (∑ i∈sidonMoment_grid n,-sidonMoment_arc n (3*a) i)=(n:ℂ)*h ∧
      ∀ i∈sidonMoment_grid n, 0≤(sidonMoment_arc n a i).re := by
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have hr : 0<(n:ℝ) := by linarith
  let a:=Real.pi/(2*n)
  have ha : 0<a := by dsimp [a];positivity
  have na : (n:ℝ)*a=Real.pi/2 := by dsimp [a];field_simp
  have short : 3*a<Real.pi := by nlinarith [mul_le_mul_of_nonneg_right hn' ha.le]
  have s1:=Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have s3:=Real.sin_pos_of_pos_of_lt_pi (by positivity : 0<3*a) short
  let g:=1/((n:ℝ)*Real.sin a)
  let h:=1/((n:ℝ)*Real.sin (3*a))
  have gpos : 19/30≤g := by
    apply (le_div_iff₀ (mul_pos hr s1)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le ha.le) hr.le,Real.pi_lt_d2]
  have hpos : 21/100≤h := by
    apply (le_div_iff₀ (mul_pos hr s3)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le (show 0≤3*a by positivity)) hr.le,Real.pi_lt_d2]
  refine ⟨a,g,h,gpos,hpos,na,?_,?_,?_⟩
  · rw [sidonMoment_grid_arc n s1,na,Real.sin_pi_div_two]
    exact_mod_cast (show 1/Real.sin a=(n:ℝ)*g by dsimp [g];field_simp)
  · rw [sum_neg_distrib,sidonMoment_grid_arc n s3,show (n:ℝ)*(3*a)=3*(Real.pi/2) by linarith,
      Real.sin_three_mul,Real.sin_pi_div_two]
    exact_mod_cast (show -((3*1-4*1^3)/Real.sin (3*a))=(n:ℝ)*h by dsimp [h];field_simp <;> ring)
  · intro i hi
    obtain ⟨l,r⟩:=mem_Icc.mp hi
    have l' : (1:ℝ) ≤ i := by exact_mod_cast l
    have r' : (i:ℝ)≤n := by exact_mod_cast r
    rw [sidonMoment_arc,sidonMoment_cisR_real,Int.cast_natCast]
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right l' ha.le,mul_le_mul_of_nonneg_right r' ha.le]

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
private theorem sidonMoment_arc_mult (n : ℕ) (a : ℝ) (p : sidonMoment_Space) :
    sidonMoment_arc n a (sidonMoment_value p)=sidonMoment_arc n a p.1*sidonMoment_arc n a p.2.1*(starRingEnd ℂ (sidonMoment_arc n a p.2.2)) := by
  have neg (r : ℝ) : starRingEnd ℂ (sidonMoment_cisR r) = sidonMoment_cisR (-r) := by
    rw [←Complex.inv_eq_conj (sidonMoment_cisR_norm r)]
    simp [sidonMoment_cisR,Complex.exp_neg]
  simp only [sidonMoment_arc,neg,←sidonMoment_cisR_add,sidonMoment_value,Int.cast_add,Int.cast_sub,Int.cast_natCast]
  congr 1;ring
private theorem sidonMoment_arc_transfer {A : Finset ℕ} {n : ℕ} (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n)
    (hn : 0<n) {d : ℝ} (hs : (A.card:ℝ)^3-2*n+4*(A.card+2*(A.card:ℝ)^2)≤2*n*d)
    (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖=1)
    (hom : ∀ p : sidonMoment_Space, f (sidonMoment_value p)=f p.1*f p.2.1*(starRingEnd ℂ (f p.2.2)))
    (g : ℝ) (P : ℂ) (gridSum : (∑ i∈sidonMoment_grid n,f i)=(n:ℂ)*g)
    (sampleSum : (∑ i∈A,f i)=(A.card:ℂ)*P) :
    ‖((((A.card:ℝ)^3/(2*n))*‖P‖^2:ℝ):ℂ)*P-(g:ℂ)‖≤d := by
  have hr : (0:ℝ)<n := by exact_mod_cast hn
  have hcn : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have sumF : (∑ p∈sidonMoment_triples A,f (sidonMoment_value p))=(A.card:ℂ)^3*(‖P‖^2:ℝ)*P := by
    simp_rw [hom]
    simp only [sidonMoment_triples,Finset.sum_product]
    simp_rw [←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul]
    rw [←map_sum,sampleSum,map_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    simp only [map_natCast];ring
  have e:=sidonMoment_complex_cover hA f hf
  rw [sumF,gridSum] at e
  let Z : ℂ := (((((A.card:ℝ)^3/(2*n))*‖P‖^2:ℝ):ℂ)*P-(g:ℂ))
  have eq : (A.card:ℂ)^3*(‖P‖^2:ℝ)*P-2*((n:ℂ)*g)=((2*(n:ℝ):ℝ):ℂ)*Z := by
    dsimp [Z];push_cast;field_simp <;> ring
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at e
  change ‖Z‖≤_
  apply (mul_le_mul_iff_right₀ (show 0<2*(n:ℝ) by positivity)).mp
  linarith

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/-- An explicit finite inequality from the first and third harmonics of a semicircle. -/
private theorem sidonMoment_third_harmonic_finite {n : ℕ} {A : Finset ℕ}
    (hn : 2≤n) (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n) :
    1101*n < 500*(A.card^3+4*(A.card+2*A.card^2)) := by
  by_contra! contrary
  have hn0 : 0<n := by omega
  have hp : (0:ℝ)<n := by exact_mod_cast hn0
  have cardpos : 0<A.card := by
    by_contra! hz
    have he : A.card=0 := by omega
    have ct:=sidon_cover_count hA
    rw [he] at ct;omega
  have ht : 0<(A.card:ℝ) := by exact_mod_cast cardpos
  have htc : (A.card:ℂ)≠0 := by exact_mod_cast cardpos.ne'
  have lim : 500*((A.card:ℝ)^3+4*(A.card+2*(A.card:ℝ)^2))≤1101*(n:ℝ) := by exact_mod_cast contrary
  have hs : (A.card:ℝ)^3+4*(A.card+2*(A.card:ℝ)^2)≤(2202/1000)*(n:ℝ) := by linarith
  obtain ⟨a,g,h,hg,hh,_,sg,sh,positive⟩:=sidonMoment_arc_phases (n:=n) (by omega)
  let f : ℤ→ℂ := sidonMoment_arc n a
  let q (x : ℤ) := -sidonMoment_arc n (3*a) x
  let P:=(∑ i∈A,f i)/(A.card:ℂ)
  let Q:=(∑ i∈A,q i)/(A.card:ℂ)
  have sumP : (∑ i∈A,f i)=(A.card:ℂ)*P := by dsimp [P];field_simp
  have sumQ : (∑ i∈A,q i)=(A.card:ℂ)*Q := by dsimp [Q];field_simp
  have diff : (A.card:ℝ)^3-2*n+4*(A.card+2*(A.card:ℝ)^2)≤2*n*(101/1000) := by linarith
  have df:=sidonMoment_arc_transfer hA hn0 diff f (fun x => sidonMoment_cisR_norm _) (sidonMoment_arc_mult n a) g P sg sumP
  have dq:=sidonMoment_arc_transfer hA hn0 diff q (fun x => by dsimp only [q];rw [norm_neg];exact sidonMoment_cisR_norm _)
    (fun p => by dsimp only [q];rw [sidonMoment_arc_mult n (3*a) p,map_neg];ring) h Q sh sumQ
  have denom : 0<2*(n:ℝ) := mul_pos (by norm_num) hp
  have cpos : 0≤(A.card:ℝ)^3/(2*n) := div_nonneg (pow_nonneg ht.le _) denom.le
  have cmax : (A.card:ℝ)^3/(2*n)≤1101/1000 := (div_le_iff₀ denom).mpr (by nlinarith only [hs,sq_nonneg (A.card:ℝ),ht])
  have rp:=sidonMoment_disk_first cpos cmax hg df
  have rq:=sidonMoment_disk_third cpos cmax hh dq
  let k:ℝ:=783/1000
  have point (i : ℕ) (hi : i∈A) : (12*k^2-3)*(f i).re-8*k^3 ≤ -(q i).re := by
    have nonneg:=(positive i (mem_Icc.mpr (hA.1 hi)))
    have cub:=mul_nonneg (sq_nonneg ((f i).re-k)) (show 0≤(f i).re+2*k by dsimp [f,k];linarith)
    have id : -(q i).re=4*(f i).re^3-3*(f i).re := by
      simp only [q,Complex.neg_re,neg_neg,f,sidonMoment_arc,sidonMoment_cisR_real]
      rw [show (2*((i:ℤ):ℝ)-(n:ℝ)-1)*(3*a)=3*((2*((i:ℤ):ℝ)-(n:ℝ)-1)*a) by ring,Real.cos_three_mul]
    rw [id];nlinarith only [cub]
  have bulk:=sum_le_sum point
  simp only [sum_sub_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul,sum_neg_distrib,
    ←Complex.re_sum,sumP,sumQ,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at bulk
  have pgt:=mul_lt_mul_of_pos_left rp ht
  have qgt:=mul_lt_mul_of_pos_left rq ht
  dsimp [k] at bulk
  linarith
/-- Once the quadratic term is small, eleven fifths is a strict cubic lower bound. -/
private theorem sidonMoment_third_harmonic_lower {n : ℕ} {A : Finset ℕ}
    (hn : (10001:ℕ)^3≤n) (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n) :
    11*n < 5*A.card^3 := by
  by_contra! contrary
  have cardlo : 10000≤A.card := by
    by_contra! small
    have cube:=Nat.pow_le_pow_left (show A.card≤10000 by omega) 3
    have ct:=sidon_cover_count hA
    omega
  have bd:=sidonMoment_third_harmonic_finite (n:=n) (by omega) hA
  have q:=Nat.mul_le_mul_right (A.card^2) cardlo
  have u:=Nat.mul_le_mul_right A.card cardlo
  nlinarith only [bd,q,u,contrary]

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex.
Exact rational dual certificate for a degree-four trigonometric sidonMoment_moment constraint. -/
private theorem sidonMoment_quartic_first {P : ℂ} {c g : ℝ} (hc : 0≤c) (hc' : c≤57/50)
    (hg : 19/30≤g) (hd : ‖((c*‖P‖^2:ℝ):ℂ)*P-(g:ℂ)‖≤7/50) : 755/1000<P.re := by
  apply sidonMoment_disk_barrier hc hc' (b:=19/30) (by norm_num) hg (by norm_num) (by norm_num) hd
  intro x hx
  have e:=mul_nonneg (sq_nonneg (x-494/1000)) (show 0≤x+2*(494/1000) by linarith)
  nlinarith only [hx,e]
private theorem sidonMoment_quartic_third {P : ℂ} {c g : ℝ} (hc : 0≤c) (hc' : c≤57/50)
    (hg : 21/100≤g) (hd : ‖((c*‖P‖^2:ℝ):ℂ)*P-(g:ℂ)‖≤7/50) : 36/100<P.re := by
  apply sidonMoment_disk_barrier hc hc' (b:=21/100) (by norm_num) hg (by norm_num) (by norm_num) hd
  intro x hx
  have e:=mul_nonneg (sq_nonneg (x-87/1000)) (show 0≤x+2*(87/1000) by linarith)
  nlinarith only [hx,e]
private theorem sidonMoment_grid_fourth_zero {n : ℕ} {a : ℝ} (hn : 3≤n) (ha : (n:ℝ)*a=Real.pi/2) :
    (∑ i∈sidonMoment_grid n,sidonMoment_arc n (4*a) i)=0 := by
  have h' : (3:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<a := by by_contra! hl; nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤n by linarith) hl,Real.pi_pos]
  have short : 4*a<Real.pi := by nlinarith [mul_le_mul_of_nonneg_right h' hp.le]
  rw [sidonMoment_grid_arc n (Real.sin_pos_of_pos_of_lt_pi (by positivity) short),
    show (n:ℝ)*(4*a)=2*Real.pi by linarith,Real.sin_two_pi]
  simp
private theorem sidonMoment_arc_moment_certificate (n : ℕ) (a : ℝ) (i : ℕ) (h : 0≤(sidonMoment_arc n a i).re) :
    1232*(sidonMoment_arc n a i).re-432*(sidonMoment_arc n (3*a) i).re+189*(sidonMoment_arc n (4*a) i).re≤989 := by
  let t := (2*((i:ℤ):ℝ)-n-1)*a
  have hu : 0≤Real.cos t := by simpa only [sidonMoment_arc,sidonMoment_cisR_real,t] using h
  have upper := Real.cos_le_one t
  have sos:=mul_nonneg (mul_nonneg (sub_nonneg.mpr upper) (sq_nonneg (3*Real.cos t-2)))
    (show 0≤168*Real.cos t+200 by linarith)
  simp only [sidonMoment_arc,sidonMoment_cisR_real]
  rw [show (2*((i:ℤ):ℝ)-n-1)*(3*a)=3*t by dsimp [t];ring,
      show (2*((i:ℤ):ℝ)-n-1)*(4*a)=2*(2*t) by dsimp [t];ring,
      Real.cos_three_mul,Real.cos_two_mul,Real.cos_two_mul]
  change 1232*Real.cos t-432*_+189*_≤989
  nlinarith only [sos]

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/-- An explicit finite inequality from the first and third harmonics of a semicircle. -/
private theorem sidonMoment_quartic_finite {n : ℕ} {A : Finset ℕ}
    (hn : 3≤n) (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n) :
    57*n < 25*(A.card^3+5*(A.card+2*A.card^2)) := by
  by_contra! contrary
  have hn0 : 0<n := by omega
  have hp : (0:ℝ)<n := by exact_mod_cast hn0
  have cardpos : 0<A.card := by
    by_contra! hz
    have he : A.card=0 := by omega
    have ct:=sidon_cover_count hA
    rw [he] at ct;omega
  have ht : 0<(A.card:ℝ) := by exact_mod_cast cardpos
  have htc : (A.card:ℂ)≠0 := by exact_mod_cast cardpos.ne'
  have lim : 25*((A.card:ℝ)^3+5*(A.card+2*(A.card:ℝ)^2))≤57*(n:ℝ) := by exact_mod_cast contrary
  have hs : (A.card:ℝ)^3+4*(A.card+2*(A.card:ℝ)^2)≤(57/25)*(n:ℝ) := by nlinarith only [lim,sq_nonneg (A.card:ℝ),ht]
  obtain ⟨a,g,h,hg,hh,na,sg,sh,positive⟩:=sidonMoment_arc_phases (n:=n) (by omega)
  let f : ℤ→ℂ := sidonMoment_arc n a
  let q (x : ℤ) := -sidonMoment_arc n (3*a) x
  let P:=(∑ i∈A,f i)/(A.card:ℂ)
  let Q:=(∑ i∈A,q i)/(A.card:ℂ)
  have sumP : (∑ i∈A,f i)=(A.card:ℂ)*P := by dsimp [P];field_simp
  have sumQ : (∑ i∈A,q i)=(A.card:ℂ)*Q := by dsimp [Q];field_simp
  have diff : (A.card:ℝ)^3-2*n+4*(A.card+2*(A.card:ℝ)^2)≤2*n*(7/50) := by linarith
  have df:=sidonMoment_arc_transfer hA hn0 diff f (fun x => sidonMoment_cisR_norm _) (sidonMoment_arc_mult n a) g P sg sumP
  have dq:=sidonMoment_arc_transfer hA hn0 diff q (fun x => by dsimp only [q];rw [norm_neg];exact sidonMoment_cisR_norm _)
    (fun p => by dsimp only [q];rw [sidonMoment_arc_mult n (3*a) p,map_neg];ring) h Q sh sumQ
  have denom : 0<2*(n:ℝ) := mul_pos (by norm_num) hp
  have cpos : 0≤(A.card:ℝ)^3/(2*n) := div_nonneg (pow_nonneg ht.le _) denom.le
  have cmax : (A.card:ℝ)^3/(2*n)≤57/50 := (div_le_iff₀ denom).mpr (by nlinarith only [hs,sq_nonneg (A.card:ℝ),ht])
  have rp:=sidonMoment_quartic_first cpos cmax hg df
  have rq:=sidonMoment_quartic_third cpos cmax hh dq

  let f4 := sidonMoment_arc n (4*a)
  let R:=(∑ i∈A,f4 i)/(A.card:ℂ)
  have sumR : (∑ i∈A,f4 i)=(A.card:ℂ)*R := by dsimp [R];field_simp
  let c:=(A.card:ℝ)^3/(2*n)
  have ct : 2*(n:ℝ)*c=(A.card:ℝ)^3 := by rw [mul_comm];exact div_mul_cancel₀ _ denom.ne'
  have d4 : (A.card:ℝ)^3-2*n+4*(A.card+2*(A.card:ℝ)^2)≤2*n*(c/8) := by
    nlinarith only [lim,ct,ht,sq_nonneg (A.card:ℝ),hp]
  have dr:=sidonMoment_arc_transfer hA hn0 d4 f4 (fun x => sidonMoment_cisR_norm _) (sidonMoment_arc_mult n (4*a)) 0 R
    (by simpa [f4] using sidonMoment_grid_fourth_zero hn na) sumR
  have pc : 0<c := div_pos (pow_pos ht _) denom
  change ‖((c*‖R‖^2:ℝ):ℂ)*R-(0:ℝ)‖≤c/8 at dr
  simp only [Complex.ofReal_zero,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg pc.le,abs_of_nonneg (sq_nonneg ‖R‖),abs_of_nonneg (mul_nonneg pc.le (sq_nonneg ‖R‖))] at dr
  have cube : ‖R‖^3≤(1/2:ℝ)^3 := (mul_le_mul_iff_right₀ pc).mp (by nlinarith only [dr])
  have nb : ‖R‖≤1/2 := (Odd.pow_le_pow (by decide : Odd 3)).mp cube
  have rb : -(1/2:ℝ)≤R.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm R)).1]
  have point (i : ℕ) (hi : i∈A) : 1232*(f i).re+432*(q i).re+189*(f4 i).re≤989 := by
    have e:=sidonMoment_arc_moment_certificate n a i (positive i (mem_Icc.mpr (hA.1 hi)))
    dsimp only [f,q,f4,Complex.neg_re];linarith
  have bulk:=sum_le_sum point
  simp only [sum_add_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul,←Complex.re_sum,
    sumP,sumQ,sumR,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at bulk
  linarith only [bulk,mul_lt_mul_of_pos_left rp ht,mul_lt_mul_of_pos_left rq ht,mul_le_mul_of_nonneg_left rb ht.le,ht]
/-- An all-size cube-root bound with additive shift 10/3 (written without fractional powers). -/
private theorem sidonMoment_quartic_shift {n : ℕ} {A : Finset ℕ} (hn : 3≤n) (hA : Set.IsMaximalSidonSetIn (A:Set ℕ) n) :
    1539*n < 25*(3*A.card+10)^3 := by
  have h:=sidonMoment_quartic_finite hn hA
  nlinarith only [h]

private theorem minimum_strict_moment_bound {N : ℕ} (h : (1048577:ℕ)^3≤N) :
    131073*N<65536*(Erdos156.minMaximalSidonSet N)^3 := by
  obtain ⟨A,hA,e⟩:=minMaximalSidonSet_attained N
  simpa only [←e] using sidonMoment_maximal_sidon_cubic_gap h hA

private theorem minimum_fourier_bound {N : ℕ} (h : 1<N) :
    2091*N < 1000*((Erdos156.minMaximalSidonSet N)^3+
      5*((Erdos156.minMaximalSidonSet N)+2*(Erdos156.minMaximalSidonSet N)^2)) := by
  obtain ⟨A,hA,e⟩:=minMaximalSidonSet_attained N
  simpa only [←e] using sidonMoment_maximal_sidon_fourier_finite h hA
private theorem minimum_fourier_asymptotic {N : ℕ} (h : (1048577:ℕ)^3≤N) :
    209*N<100*(Erdos156.minMaximalSidonSet N)^3 := by
  obtain ⟨A,hA,e⟩:=minMaximalSidonSet_attained N
  simpa only [←e] using sidonMoment_maximal_sidon_fourier_gap h hA

private theorem minimum_semicircle_finite {N : ℕ} (h : 2≤N) :
    1101*N < 500*((Erdos156.minMaximalSidonSet N)^3+
      4*((Erdos156.minMaximalSidonSet N)+2*(Erdos156.minMaximalSidonSet N)^2)) := by
  obtain ⟨A,hA,e⟩:=minMaximalSidonSet_attained N
  simpa only [←e] using sidonMoment_third_harmonic_finite h hA
private theorem minimum_semicircle_lower {N : ℕ} (h : (10001:ℕ)^3≤N) :
    11*N<5*(Erdos156.minMaximalSidonSet N)^3 := by
  obtain ⟨A,hA,e⟩:=minMaximalSidonSet_attained N
  simpa only [←e] using sidonMoment_third_harmonic_lower h hA

private theorem minimum_quartic_bound {N : ℕ} (h : 3≤N) :
    57*N < 25*((Erdos156.minMaximalSidonSet N)^3+
      5*((Erdos156.minMaximalSidonSet N)+2*(Erdos156.minMaximalSidonSet N)^2)) := by
  obtain ⟨A,hA,e⟩:=minMaximalSidonSet_attained N
  simpa only [←e] using sidonMoment_quartic_finite h hA
private theorem minimum_quartic_shift {N : ℕ} (h : 3≤N) :
    1539*N < 25*(3*Erdos156.minMaximalSidonSet N+10)^3 := by
  obtain ⟨A,hA,e⟩:=minMaximalSidonSet_attained N
  simpa only [←e] using sidonMoment_quartic_shift h hA

theorem Opn.erdos_156 :
    (fun N ↦ (minMaximalSidonSet N : ℝ)) =O[atTop] (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ)) := by
  exact target
