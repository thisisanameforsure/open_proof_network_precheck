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
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.DataSymSym2
import Defs.FieldTheoryMilnorKTheory
import Defs.GeometryEuclidean
import Defs.GeometryMetric
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Erdős problem 1088: Let $f_d(n)$ be the minimal $m$ such that any set of $m$ points in $\mathbb{R}^d$ contains a set of $n$ points for which any two determined distances are distinct. — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/1088.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter
open scoped EuclideanGeometry
open Erdos1088

/- Erdős problem 1088. Independent formalization with OpenAI Codex (GPT-6).
The signed-moment argument is due to Pardhu Kandipati, A polynomial bound for
distinct-distance subsets in high dimension, https://doi.org/10.5281/zenodo.25436227 .
For an earlier Lean resolution see https://lefttosolve.com/p/Erdos1088.erdos_1088 ,
PR 4640 by marcusbuffett. No proof code from either source was consulted.
Here ordered coordinate words with padding replace the dimension count for
monomials. We use a coarser degree budget, dual moment tests for polynomial
products, and finite coordinate swaps for the passage from spheres to space. -/

-- Ordered coordinate words and their signed moments. rzTop compares leading terms by testing against weights.
private noncomputable def rzP {X : Type} {d m : ℕ} (v : X → Fin d → ℝ)
    (a : Fin m → Fin d) (x : X) : ℝ := ∏ i, v x (a i)

private noncomputable def rzI {X : Type} {d : ℕ} (v : X → Fin d → ℝ)
    (x y : X) : ℝ := ∑ i, v x i * v y i

private noncomputable def rzM {X : Type} [Fintype X] {d : ℕ} {m : ℕ} (v : X → Fin d → ℝ)
    (w : X → ℝ) (a : Fin m → Fin d) : ℝ := ∑ x, w x * rzP v a x

private def rzLow {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (w : X → ℝ) (t : ℕ) : Prop :=
  ∀ m < t, ∀ a : Fin m → Fin d, rzM v w a = 0

private theorem rzIl {X : Type} {d : ℕ} (v : X → Fin d → ℝ) (x y : X) : rzI v x y = rzI v y x := by
  simp [rzI, mul_comm]

private theorem rzPow {X : Type} {d : ℕ} (v : X → Fin d → ℝ) (x y : X) (t : ℕ) :
    rzI v x y ^ t = ∑ a : Fin t → Fin d, rzP v a x * rzP v a y := by
  simp only [rzI, Fintype.sum_pow, rzP, Finset.prod_mul_distrib]

private theorem rzMomentI {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (w : X → ℝ) (x : X) (t : ℕ) :
    (∑ y, w y * rzI v y x ^ t) =
    ∑ a : Fin t → Fin d, rzM v w a * rzP v a x := by
  simp only [rzPow, rzM, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem rzEnergy {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (w : X → ℝ) {t : ℕ}
    (hw : ∃ a : Fin t → Fin d, rzM v w a ≠ 0) :
    0 < ∑ x, w x * ∑ y, w y * rzI v y x ^ t := by
  have h : (∑ x, w x * ∑ y, w y * rzI v y x ^ t) =
      ∑ a : Fin t → Fin d, (rzM v w a)^2 := by
    simp_rw [rzMomentI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq]
    conv => rhs; arg 2; unfold rzM
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h]
  obtain ⟨a,ha⟩ := hw
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a,Finset.mem_univ _,sq_pos_of_ne_zero ha⟩

private theorem rzDrop {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {w : X → ℝ} {t s : ℕ}
    (hw : rzLow v w t) (hs : s ≤ t) : rzLow v w s :=
  fun m hm => hw m (lt_of_lt_of_le hm hs)

private theorem rzAdd {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {w u : X → ℝ} {t : ℕ}
    (hw : rzLow v w t) (hu : rzLow v u t) :
    rzLow v (fun x => w x + u x) t := by
  intro m hm a
  simpa only [rzM, add_mul, Finset.sum_add_distrib,add_zero] using
    congrArg₂ (· + ·) (hw m hm a) (hu m hm a)

private theorem rzSub {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {w u : X → ℝ} {t : ℕ}
    (hw : rzLow v w t) (hu : rzLow v u t) :
    rzLow v (fun x => w x - u x) t := by
  intro m hm a
  simpa only [rzM, sub_mul, Finset.sum_sub_distrib,sub_zero] using
    congrArg₂ (· - ·) (hw m hm a) (hu m hm a)

private theorem rzScale {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {w : X → ℝ} {t : ℕ}
    (hw : rzLow v w t) (c : ℝ) : rzLow v (fun x => w x * c) t := by
  intro m hm a
  calc
    _ = rzM v w a * c := by
      unfold rzM
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [hw m hm a, zero_mul]

private theorem rzTotal {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {w : X → ℝ} {t : ℕ}
    (hw : rzLow v w (t+1)) : ∑ x, w x = 0 := by
  simpa only [rzM, rzP, Finset.univ_eq_empty,Finset.prod_empty, mul_one] using
    hw 0 (by omega) Fin.elim0

private theorem rzLin {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {w : X → ℝ} {t : ℕ}
    (hw : rzLow v w (t+1)) (y : X) :
    rzLow v (fun x => w x * rzI v y x) t := by
  intro m hm a
  unfold rzM rzI
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc
    _ = v y i * rzM v w (Fin.cons i a) := by
      unfold rzM rzP
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.prod_univ_succ]
      simp [Fin.cons_succ]
      ring
    _ = 0 := by rw [hw _ (by omega), mul_zero]

private def rzTop {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (n : ℕ) (f g : X → ℝ) : Prop :=
  ∀ (w : X → ℝ) (m : ℕ), rzLow v w (m+n) →
    rzLow v (fun x => w x * f x) m ∧
    rzLow v (fun x => w x * g x) m ∧
    rzLow v (fun x => w x * f x - w x * g x) (m+1)

private theorem rzTopOne {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) :
    rzTop v 0 (fun _ => 1) (fun _ => 1) := by
  intro w m hw
  exact ⟨by simpa,by simpa,by intro k _ a; simp [rzM]⟩

private theorem rzTopI {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (y : X) :
    rzTop v 1 (rzI v y) (rzI v y) := by
  intro w m hw
  exact ⟨rzLin hw y,rzLin hw y,by intro k _ a; simp [rzM]⟩

private theorem rzTopShift {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (y : X) (b : ℝ) :
    rzTop v 1 (fun x => rzI v y x - b) (rzI v y) := by
  intro w m hw
  constructor
  · simp only [mul_sub]
    exact rzSub (rzLin hw y) (rzDrop (rzScale hw b) (by omega))
  refine ⟨rzLin hw y,?_⟩
  simp only [mul_sub,sub_right_comm _ _ (_ * rzI v y _),sub_self,zero_sub]
  simpa only [mul_neg] using rzScale hw (-b)

private theorem rzTopDiff {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (y z : X) :
    rzTop v 1 (fun x => rzI v y x - rzI v z x) (fun x => rzI v y x - rzI v z x) := by
  intro w m hw
  simp only [mul_sub]
  have h := rzSub (rzLin hw y) (rzLin hw z)
  exact ⟨h,h,by intro k _ a; simp [rzM]⟩

private theorem rzTopMul {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {a b : ℕ} {f g u r : X → ℝ}
    (hf : rzTop v a f g) (hu : rzTop v b u r) :
    rzTop v (a+b) (fun x => f x * u x) (fun x => g x * r x) := by
  intro w m hw
  obtain ⟨hf₁,hf₂,hf₃⟩ := hf w (m+b) (rzDrop hw (by omega))
  have h₁ := hu _ m hf₁
  have h₂ := hu _ m hf₂
  have h₃ := hu _ (m+1) (rzDrop hf₃ (by omega))
  simp only [← mul_assoc]
  refine ⟨h₁.1,h₂.2.1,?_⟩
  have h := rzAdd h₁.2.2 h₃.2.1
  simp only [sub_mul, sub_add_sub_cancel] at h
  exact h

private theorem rzTopPow {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {a : ℕ} {f g : X → ℝ}
    (hf : rzTop v a f g) (k : ℕ) :
    rzTop v (k*a) (fun x => f x ^ k) (fun x => g x ^ k) := by
  induction k with
  | zero => simpa using rzTopOne v
  | succ k ih =>
    simpa only [Nat.succ_mul, pow_succ] using rzTopMul ih hf

private theorem rzTopProd {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {Y : Type} {a : ℕ} {f g : Y → X → ℝ}
    (S : Finset Y) (hf : ∀ z ∈ S, rzTop v a (f z) (g z)) :
    rzTop v (S.card*a) (fun x => ∏ z ∈ S, f z x) (fun x => ∏ z ∈ S, g z x) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using rzTopOne v
  | @insert z S hz ih =>
    have h := rzTopMul (hf z (Finset.mem_insert_self _ _))
      (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))
    simp only [Finset.card_insert_of_notMem hz,Finset.prod_insert hz,Nat.succ_mul]
    rwa [Nat.add_comm a] at h

private theorem rzCmp {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {a : ℕ} {f g w : X → ℝ} (h : rzTop v a f g)
    (hw : rzLow v w a) : ∑ x, w x * f x = ∑ x, w x * g x := by
  have hh := rzTotal (h w 0 (rzDrop hw (by omega))).2.2
  rwa [Finset.sum_sub_distrib, sub_eq_zero] at hh

-- Padded words give at most (d+1)^D conditions. A separating product gives a first nonzero moment.
private theorem rzWeights {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (D : ℕ)
    (h : (d+1)^D < Fintype.card X) :
    ∃ w : X → ℝ, (∃ x, w x ≠ 0) ∧ rzLow v w D := by
  classical
  let row : X → (Fin D → Option (Fin d)) → ℝ :=
    fun x a => ∏ i, Option.elim (a i) 1 (v x)
  have hd : ¬ LinearIndependent ℝ row := by
    intro hi
    have h₁ := hi.fintype_card_le_finrank
    apply not_le_of_gt h
    simpa [Module.finrank_pi, Fintype.card_fun] using h₁
  rw [Fintype.linearIndependent_iff] at hd
  push Not at hd
  obtain ⟨w,hw,x,hx⟩ := hd
  refine ⟨w,⟨x,hx⟩,?_⟩
  intro m hm a
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hm.le
  subst D
  let b : Fin (m+r) → Option (Fin d) :=
    Fin.append (fun i => some (a i)) (fun _ => none)
  have hu := congrFun hw b
  have he (y : X) : row y b = rzP v a y := by
    simp [row, rzP, b, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  simpa only [rzM,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,Pi.zero_apply] using hu

private theorem rzDelta {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ)
    (sep : ∀ x y, x ≠ y → rzI v x x ≠ rzI v x y)
    (w : X → ℝ) (hw : ∃ x, w x ≠ 0) :
    ∃ t : ℕ, ∃ a : Fin t → Fin d, rzM v w a ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := hw
  let S := Finset.univ.erase x
  let f : X → X → ℝ := fun y z => rzI v x z - rzI v x y
  have h := rzTopProd (f:=f) (g:=fun _ => rzI v x) S
    (fun y _ => rzTopShift v x (rzI v x y))
  by_contra! hn
  have hw' : rzLow v w (1 + S.card*1) := fun t _ a => hn t a
  have hh := rzTotal (h w 1 hw').1
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (by
      intro y _ hy
      have hmem : y ∈ S := Finset.mem_erase.mpr ⟨hy,Finset.mem_univ _⟩
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hmem (by simp [f])))] at hh
  exact mul_ne_zero hx (Finset.prod_ne_zero_iff.mpr (fun y hy =>
    sub_ne_zero.mpr (sep x y (Finset.mem_erase.mp hy).1.symm))) hh

private theorem rzStart {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (D : ℕ)
    (sep : ∀ x y, x ≠ y → rzI v x x ≠ rzI v x y)
    (h : (d+1)^D < Fintype.card X) :
    ∃ (w : X → ℝ) (t : ℕ), D ≤ t ∧ rzLow v w t ∧
      ∃ a : Fin t → Fin d, rzM v w a ≠ 0 := by
  classical
  obtain ⟨w,hw,hv⟩ := rzWeights v D h
  have he := rzDelta v sep w hw
  let t := Nat.find he
  obtain ⟨a,ha⟩ := Nat.find_spec he
  refine ⟨w,t,le_of_not_gt (fun ht => ha (hv _ ht _)),?_,a,ha⟩
  intro m hm b
  by_contra hne
  exact Nat.find_min he hm ⟨b, hne⟩

-- The auxiliary factors guard against all old distances, including repeats. Old pairs are ordered.
private noncomputable def rzFresh {X : Type} {d : ℕ} (v : X → Fin d → ℝ)
    (S : Finset X) (L : ℕ) (a x : X) : ℝ :=
  rzI v a x ^ (L-S.card*S.card) *
    ∏ p ∈ S ×ˢ S, (rzI v a x - rzI v p.1 p.2)

private noncomputable def rzK {X : Type} {d : ℕ} (v : X → Fin d → ℝ)
    (S : Finset X) (L : ℕ) (g : X → ℝ) (x : X) : ℝ :=
  g x * ∏ a ∈ S, rzI v a x ^ L

private noncomputable def rzJ {X : Type} {d : ℕ} (v : X → Fin d → ℝ)
    (S : Finset X) (L : ℕ) (g : X → ℝ) (x : X) : ℝ :=
  g x * ∏ a ∈ S, rzFresh v S L a x

private noncomputable def rzExtend {X : Type} {d : ℕ} (v : X → Fin d → ℝ)
    (S : Finset X) (z y : X) : ℝ :=
  ∏ a ∈ S, (rzI v z y - rzI v a y)

private theorem rzTopFresh {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ)
    (S : Finset X) {L : ℕ} (hL : S.card*S.card ≤ L) (a : X) :
    rzTop v L (rzFresh v S L a) (fun x => rzI v a x ^ L) := by
  have h := rzTopProd (f:=fun p x => rzI v a x - rzI v p.1 p.2)
    (g:=fun _ => rzI v a) (S ×ˢ S) (fun p _ => rzTopShift v a _)
  have hh := rzTopMul (rzTopPow (rzTopI v a) (L-S.card*S.card)) h
  simp only [Nat.mul_one,Finset.card_product,Nat.sub_add_cancel hL,
    Finset.prod_const, ← pow_add] at hh
  exact hh

private theorem rzTopJ {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {g : X → ℝ} {k L : ℕ}
    (hg : rzTop v k g g) (S : Finset X) (hL : S.card*S.card ≤ L) :
    rzTop v (k+S.card*L) (rzJ v S L g) (rzK v S L g) :=
  rzTopMul hg (rzTopProd (f:=rzFresh v S L) (g:=fun a x => rzI v a x ^ L) S
    (fun a _ => rzTopFresh v S hL a))

private theorem rzTopE {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (S : Finset X) (z : X) :
    rzTop v S.card (rzExtend v S z) (rzExtend v S z) := by
  have h := rzTopProd (f:=fun a x => rzI v z x - rzI v a x)
    (g:=fun a x => rzI v z x - rzI v a x) S (fun a _ => rzTopDiff v z a)
  rwa [Nat.mul_one] at h

private theorem rzReplace {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (S : Finset X) (y : X) (t : ℕ) :
    rzTop v (S.card+t) (fun z => rzExtend v S z y * rzI v y z ^ t)
      (fun z => rzI v y z ^ (S.card+t)) := by
  have h := rzTopProd (f:=fun a z => rzI v y z - rzI v a y)
    (g:=fun _ => rzI v y) S (fun a _ => rzTopShift v y _)
  have hh := rzTopMul h (rzTopPow (rzTopI v y) t)
  simp only [Nat.mul_one,Finset.prod_const,← pow_add] at hh
  unfold rzExtend
  conv => lhs; ext z; arg 1; arg 2; ext a; lhs; rw [rzIl v z y]
  exact hh

private theorem rzNewK {X : Type} [DecidableEq X] {d : ℕ} (v : X → Fin d → ℝ)
    (w g : X → ℝ) (S : Finset X) {z : X} (hz : z ∉ S) (L t : ℕ) (y : X) :
    w y * rzK v (insert z S) L (fun x => g x * rzExtend v S z x) y * rzI v y z ^ t =
      (w y * rzK v S L g y) * (rzExtend v S z y * rzI v y z ^ (L+t)) := by
  unfold rzK
  rw [Finset.prod_insert hz,rzIl v z y,pow_add]
  ring

-- The guard detects identical new values. Together with fresh colors this preserves distinct edges.
private def rzGuard {X : Type} {d : ℕ} (v : X → Fin d → ℝ) (S : Finset X) (g : X → ℝ) : Prop :=
  ∀ z, g z ≠ 0 → ∀ a ∈ S, ∀ b ∈ S, rzI v a z = rzI v b z → a = b

private def rzValid {X : Type} {d : ℕ} (v : X → Fin d → ℝ) (S : Finset X) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, a ≠ b → c ≠ e →
    rzI v a b = rzI v c e → (a = c ∧ b = e) ∨ (a = e ∧ b = c)

private theorem rzGuardStep {X : Type} [DecidableEq X] {d : ℕ} {v : X → Fin d → ℝ} {S : Finset X}
    {g : X → ℝ} (hg : rzGuard v S g) (z : X) :
    rzGuard v (insert z S) (fun y => g y * rzExtend v S z y) := by
  intro y hy a ha₀ b hb₀ e
  have h₁ := hg y (left_ne_zero_of_mul hy)
  have h₂ := Finset.prod_ne_zero_iff.mp (show (∏ i ∈ S, (rzI v z y - rzI v i y)) ≠ 0
    from right_ne_zero_of_mul hy)
  rcases Finset.mem_insert.mp ha₀ with rfl | ha <;> rcases Finset.mem_insert.mp hb₀ with rfl | hb
  · rfl
  · exact False.elim (h₂ b hb (sub_eq_zero.mpr e))
  · exact False.elim (h₂ a ha (sub_eq_zero.mpr e.symm))
  exact h₁ a ha b hb e

private theorem rzValidStep {X : Type} [DecidableEq X] {d : ℕ} {v : X → Fin d → ℝ}
    {S : Finset X} {g : X → ℝ} {z : X} {L : ℕ}
    (hs : rzValid v S) (hg : rzGuard v S g) (hz : rzJ v S L g z ≠ 0) :
    z ∉ S ∧ rzValid v (insert z S) := by
  unfold rzJ at hz
  have hj (a : X) (ha : a ∈ S) (b : X) (hb : b ∈ S) (c : X) (hc : c ∈ S) :
      rzI v a z ≠ rzI v b c := by
    have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) a ha
    unfold rzFresh at h
    have h' := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) (b,c)
      (Finset.mem_product.mpr ⟨hb,hc⟩)
    exact fun he => h' (sub_eq_zero.mpr he)
  have hi := hg z (left_ne_zero_of_mul hz)
  have hj' (a : X) (ha : a ∈ S) (b : X) (hb : b ∈ S) (c : X) (hc : c ∈ S) :
      rzI v z a ≠ rzI v b c := by rw [rzIl v z a]; exact hj a ha b hb c hc
  refine ⟨fun h => hj z h z h z h rfl,?_⟩
  intro a ha b hb c hc e he hab hce heq
  simp only [Finset.mem_insert] at ha hb hc he
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases he with he | he <;>
    try contradiction
  all_goals
    try subst a
    try subst b
    try subst c
    try subst e
  all_goals try contradiction
  all_goals try exact hs _ ha _ hb _ hc _ he hab hce heq
  all_goals try exact False.elim (hj _ hb _ hc _ he (by rw [← heq];exact rzIl _ _ _))
  all_goals try exact False.elim (hj _ ha _ hc _ he heq)
  all_goals try exact False.elim (hj' _ he _ ha _ hb heq.symm)
  all_goals try exact False.elim (hj _ hc _ ha _ hb heq.symm)
  all_goals
    try simp only [rzIl v z] at heq
    first
    | exact Or.inl ⟨rfl, hi _ hb _ he heq⟩
    | exact Or.inl ⟨hi _ ha _ hc heq, rfl⟩
    | exact Or.inr ⟨rfl, hi _ hb _ hc heq⟩
    | exact Or.inr ⟨hi _ ha _ he heq, rfl⟩

-- Replacement in both factors leaves a sum of squares, so some admissible point retains a nonzero moment.
private theorem rzPreserve {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {S : Finset X} {g w : X → ℝ} {k L t : ℕ}
    (hg : rzTop v k g g) (hL : S.card*S.card ≤ L)
    (hw : rzLow v w (k+S.card*L+(S.card+t))) (y : X) :
    (∑ z, w z * rzJ v S L g z * (rzExtend v S z y * rzI v y z ^ t)) =
      ∑ z, w z * rzK v S L g z * rzI v y z ^ (S.card+t) := by
  simpa only [← mul_assoc] using
    rzCmp (rzTopMul (rzTopJ hg S hL) (rzReplace v S y t)) hw

private theorem rzAdvance {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {S : Finset X} {g w : X → ℝ} {k L t : ℕ}
    (hg : rzTop v k g g) (hL : S.card*S.card ≤ L)
    (hw : rzLow v w (k+S.card*L+(S.card+t)))
    (hM : ∃ a : Fin (S.card+t) → Fin d, rzM v (fun y => w y * rzK v S L g y) a ≠ 0) :
    ∃ z, rzJ v S L g z ≠ 0 ∧
       (∑ y, w y * rzK v S L g y * (rzExtend v S z y * rzI v y z ^ t)) ≠ 0 := by
  have h := rzEnergy v _ hM
  suffices hs :
      0 < ∑ z, (w z * rzJ v S L g z) *
        (∑ y, w y * rzK v S L g y * (rzExtend v S z y * rzI v y z ^ t)) by
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs.ne'
    exact ⟨z,right_ne_zero_of_mul (left_ne_zero_of_mul hz),right_ne_zero_of_mul hz⟩
  simp_rw [Finset.mul_sum] at h ⊢
  rw [Finset.sum_comm]
  rw [Finset.sum_comm] at h
  convert h using 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have he := congrArg (fun u => w y * rzK v S L g y * u)
    (rzPreserve hg hL hw y)
  simp only [Finset.mul_sum] at he
  convert he using 1 <;> refine Finset.sum_congr rfl fun z _ => ?_ <;> ring

private theorem rzNext {X : Type} [Fintype X] {d : ℕ} [DecidableEq X] {v : X → Fin d → ℝ} {S : Finset X} {g w : X → ℝ}
    {L r : ℕ} {z : X} (hz : z ∉ S)
    (h : (∑ y, w y * rzK v S L g y * (rzExtend v S z y * rzI v y z ^ (L+r))) ≠ 0) :
    ∃ a : Fin r → Fin d, rzM v
      (fun y => w y * rzK v (insert z S) L (fun x => g x * rzExtend v S z x) y) a ≠ 0 := by
  simp_rw [← rzNewK v w g S hz L r] at h
  rw [rzMomentI] at h
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a,left_ne_zero_of_mul ha⟩

-- At each stage the available moment order drops by L plus the size of the current set.
private theorem rzSelect {X : Type} [Fintype X] {d : ℕ} {v : X → Fin d → ℝ} {w : X → ℝ} {n t : ℕ}
    (ht : n*(n+n*n) ≤ t) (hw : rzLow v w t)
    (hm : ∃ a : Fin t → Fin d, rzM v w a ≠ 0)
    (i : ℕ) (hi : i ≤ n) :
    ∃ (S : Finset X) (g : X → ℝ) (k b : ℕ),
      S.card = i ∧ k ≤ i*n ∧ t = k+S.card*(n*n)+b ∧
      rzTop v k g g ∧ rzGuard v S g ∧ rzValid v S ∧
      ∃ a : Fin b → Fin d, rzM v (fun x => w x * rzK v S (n*n) g x) a ≠ 0 := by
  classical
  induction i with
  | zero =>
    refine ⟨∅,fun _ => 1,0,t,rfl,by simp,by simp,rzTopOne v,?_,?_,?_⟩
    · simp [rzGuard]
    · simp [rzValid]
    · simpa [rzK] using hm
  | succ i ih =>
    obtain ⟨S,g,k,b,hS,hk,he,hg,hG,hV,hM⟩ := ih (by omega)
    have hL : S.card*S.card ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
    have hb : S.card + n*n ≤ b := by
      have hc := le_trans (Nat.mul_le_mul_right (n+n*n) hi) ht
      rw [Nat.succ_mul, Nat.mul_add] at hc
      rw [hS] at he
      omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hb
    rw [Nat.add_assoc] at hr
    subst b
    obtain ⟨z,hz,hz'⟩ := rzAdvance hg hL (rzDrop hw (le_of_eq he.symm)) hM
    obtain ⟨hn,hv⟩ := rzValidStep hV hG hz
    refine ⟨insert z S,fun x => g x * rzExtend v S z x,k+S.card,r,?_,?_,?_,
      rzTopMul hg (rzTopE v S z), rzGuardStep hG z, hv, rzNext hn hz'⟩
    · rw [Finset.card_insert_of_notMem hn,hS]
    · rw [Nat.succ_mul];omega
    · rw [Finset.card_insert_of_notMem hn,Nat.succ_mul];omega

private theorem rzRainbow {X : Type} [Fintype X] {d : ℕ} (v : X → Fin d → ℝ) (n : ℕ)
    (sep : ∀ x y, x ≠ y → rzI v x x ≠ rzI v x y)
    (h : (d+1)^(n*(n+n*n)) < Fintype.card X) :
    ∃ S : Finset X, S.card = n ∧ rzValid v S := by
  obtain ⟨w,t,ht,hw,hm⟩ := rzStart v _ sep h
  obtain ⟨S,_,_,_,hS,-,-,-,-,hV,-⟩ := rzSelect ht hw hm n le_rfl
  exact ⟨S,hS,hV⟩

-- Each unordered distance occurs twice among ordered pairs. On a sphere use centered coordinate products.
private def rzUnique {Y : Type} [MetricSpace Y] (S : Finset Y) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, a ≠ b → c ≠ e →
    dist a b = dist c e → (a = c ∧ b = e) ∨ (a = e ∧ b = c)

private theorem rzCount {Y : Type} [MetricSpace Y] (S : Finset Y) (h : rzUnique S) :
    distinctDistances S = S.card.choose 2 := by
  classical
  rw [← sum_distanceMultiplicity S]
  have hd (r : ℝ) (hr : r ∈ distanceSet S) : distanceMultiplicity S r = 1 := by
    obtain ⟨⟨a,b⟩,hab,ha⟩ := Finset.mem_image.mp hr
    obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_offDiag.mp hab
    change dist a b = r at ha
    have he : (S.offDiag.filter fun p => dist p.1 p.2 = r) = {(a,b),(b,a)} := by
      ext ⟨c,e⟩
      simp only [Finset.mem_filter,Finset.mem_offDiag,Finset.mem_insert,
        Finset.mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hc,he,hce⟩,hr⟩
        exact h c hc e he a h₁ b h₂ hce h₃ (hr.trans ha.symm)
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact ⟨⟨h₁,h₂,h₃⟩,ha⟩
        · exact ⟨⟨h₂,h₁,h₃.symm⟩,(dist_comm _ _).trans ha⟩
    have hne : (a,b) ≠ (b,a) := fun hh => h₃ (congrArg Prod.fst hh)
    simp [distanceMultiplicity, he, hne]
  rw [Finset.sum_congr rfl hd]
  simp [distinctDistances]

private theorem rzSphereMetric {d : ℕ} (o x y : ℝ^d) {r : ℝ}
    (hx : dist x o = r) (hy : dist y o = r) :
    dist x y ^ 2 =
      2*r^2 - 2 * ∑ i : Fin d, (x i - o i)*(y i - o i) := by
  have hxx : r^2 = ∑ i, (x i - o i)^2 := by
    rw [← hx,dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
    rfl
  have hyy : r^2 = ∑ i, (y i - o i)^2 := by
    rw [← hy,dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [two_mul (r^2)]
  conv => rhs; lhs; lhs; rw [hxx]
  conv => rhs; lhs; rhs; rw [hyy]
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x i - y i)^2 = _
  ring

private theorem rzSphere {d : ℕ} (P : Finset (ℝ^d)) (o : ℝ^d) (r : ℝ) (n : ℕ)
    (hp : ∀ x ∈ P, dist x o = r)
    (h : (d+1)^(n*(n+n*n)) < P.card) :
    HasSubsetWithDistinctDistances n P := by
  classical
  let v : P → Fin d → ℝ := fun x i => x.val i - o i
  have he (x y : P) :
      dist x.val y.val ^ 2 = 2*r^2 - 2*rzI v x y := rzSphereMetric o _ _ (hp x x.prop) (hp y y.prop)
  have hb (x y : P) (hxy : x ≠ y) : rzI v x x ≠ rzI v x y := by
    intro hij
    have h0 := he x x
    rw [dist_self,hij,← he] at h0
    exact hxy (Subtype.ext (dist_eq_zero.mp (by nlinarith [dist_nonneg (x:=x.val) (y:=y.val)])))
  obtain ⟨S,hS,hV⟩ := rzRainbow v n hb (by rwa [Fintype.card_coe])
  refine ⟨S.image Subtype.val,?_,?_,rzCount _ ?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact a.prop
  · rwa [Finset.card_image_of_injective _ Subtype.val_injective]
  intro a ha b hb c hc e he' hab hce hd
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he'
  have heq : rzI v x y = rzI v z u := by
    have h1 := he x y
    rw [hd,he] at h1
    linarith
  have hv := hV x hx y hy z hz u hu (fun h => hab (congrArg Subtype.val h))
    (fun h => hce (congrArg Subtype.val h)) heq
  rcases hv with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp

-- Count forbidden maps by swapping one image with a free point. Include repeated endpoints among the tests.
private def rzSwap {X : Type} {n : ℕ} (i : Fin n) :
    ((Fin n → X) × X) ≃ ((Fin n → X) × X) :=
  { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
    invFun := fun p => (Function.update p.1 i p.2, p.1 i)
    left_inv := by rintro ⟨f,x⟩; simp
    right_inv := by rintro ⟨f,x⟩; simp }

private theorem rzCountFiber {X : Type} [Fintype X] {n : ℕ} (i : Fin n)
    (C : (Fin n → X) → ℕ) (M : ℕ)
    (h : ∀ f, ∑ x : X, C (Function.update f i x) ≤ M) :
    (∑ f, C f) * Fintype.card X ≤ Fintype.card (Fin n → X) * M := by
  have h₁ := Fintype.sum_equiv (rzSwap (X:=X) i)
    (fun p => C (Function.update p.1 i p.2)) (fun p => C p.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h₁
  have h₂ : (∑ f, ∑ x : X, C (Function.update f i x)) ≤ ∑ _ : Fin n → X, M :=
    Finset.sum_le_sum (fun f _ => h f)
  rw [h₁] at h₂
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum, ← Finset.sum_mul,
    mul_comm (Fintype.card X)] using h₂

private def rzForbidden {X : Type} [MetricSpace X] {n : ℕ}
    (q : Fin n × Fin n × Fin n × Fin n) (f : Fin n → X) : Prop :=
  q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
    dist (f q.1) (f q.2.1) = dist (f q.2.2.1) (f q.2.2.2)

private theorem rzForbiddenBound {X : Type} [Fintype X] [MetricSpace X] {n M : ℕ}
    (h : ∀ (x : X) (r : ℝ), (Finset.univ.filter fun y : X => dist y x = r).card ≤ M)
    (q : Fin n × Fin n × Fin n × Fin n) :
    ((@Finset.filter _ (fun f : Fin n → X => rzForbidden q f) (Classical.decPred _) Finset.univ).card) * Fintype.card X ≤
       Fintype.card (Fin n → X) * M := by
  classical
  rw [Finset.card_filter]
  apply rzCountFiber q.1
  intro f
  rw [← Finset.card_filter]
  refine le_trans (Finset.card_le_card ?_)
    (h (f q.2.1) (dist (f q.2.2.1) (f q.2.2.2)))
  intro x hx
  obtain ⟨hx,h1,h2,h3,h4⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  simpa only [Function.update_self, Function.update_of_ne h1.symm,
    Function.update_of_ne h2.symm, Function.update_of_ne h3.symm] using h4

private theorem rzPick {X : Type} [Fintype X] [MetricSpace X] {n M : ℕ}
    (h : ∀ (x : X) (r : ℝ), (Finset.univ.filter fun y : X => dist y x = r).card ≤ M)
    (hc : n^4 * M < Fintype.card X) :
    ∃ f : Fin n → X, ∀ q, ¬ rzForbidden q f := by
  classical
  let T := Fin n × Fin n × Fin n × Fin n
  let U : T → Finset (Fin n → X) := fun q => Finset.univ.filter (rzForbidden q)
  have hp : 0 < Fintype.card (Fin n → X) := by
    rw [Fintype.card_fun]
    exact pow_pos (by omega) _
  have hs : (Finset.univ.biUnion U).card < Fintype.card (Fin n → X) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (Fintype.card X))
    calc
      _ ≤ (∑ q, (U q).card) * Fintype.card X :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ ≤ ∑ _ : T, Fintype.card (Fin n → X) * M := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun q _ => rzForbiddenBound h q
      _ = Fintype.card (Fin n → X) * (n^4*M) := by
        have ht : Fintype.card T = n^4 := by simp [T]; ring
        rw [Finset.sum_const,Finset.card_univ,ht,smul_eq_mul]
        ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hc hp
  by_contra! hbad
  have hu : Finset.univ ⊆ Finset.univ.biUnion U := by
    intro f hf
    obtain ⟨q,hq⟩ := hbad f
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hf,hq⟩⟩
  exact hs.not_ge (by simpa using Finset.card_le_card hu)

-- Either a sphere is large enough for the moment argument or a map avoids all forbidden configurations.
private theorem rzEndpoint {X : Type} [MetricSpace X] {n : ℕ} {f : Fin n → X}
    (hf : ∀ q, ¬ rzForbidden q f) {a b c e : Fin n} (h : a ≠ b)
    (hd : dist (f a) (f b) = dist (f c) (f e)) : a = c ∨ a = e := by
  by_contra! hne
  exact hf (a,b,c,e) ⟨h,hne.1,hne.2,hd⟩

private theorem rzSmallBalls {d n M : ℕ} (S : Finset (ℝ^d))
    (h : ∀ (x : S) (r : ℝ), (Finset.univ.filter fun y : S => dist y x = r).card ≤ M)
    (hc : n^4 * M < S.card) : HasSubsetWithDistinctDistances n S := by
  classical
  obtain ⟨f,hf⟩ := rzPick h (n:=n) (by rwa [Fintype.card_coe])
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hf (i,j,j,j) ⟨hne,hne,hne,by simpa only using congrArg (fun x => dist x (f j)) hij⟩
  let g : Fin n → ℝ^d := fun i => (f i).val
  have hg : Function.Injective g := Subtype.val_injective.comp hi
  refine ⟨Finset.univ.image g,?_,?_,rzCount _ ?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (f i).prop
  · rw [Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_fin]
  intro a ha b hb c hc e he hab _ heq
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp he
  have hij : i ≠ j := fun h => hab (congrArg g h)
  change dist (f i) (f j) = dist (f k) (f l) at heq
  have h₁ := rzEndpoint hf hij heq
  have h₂ := rzEndpoint hf hij.symm ((dist_comm _ _).trans heq)
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> first | contradiction | simp

private theorem rzAll {d n : ℕ} (S : Finset (ℝ^d))
    (hc : n^4 * (d+1)^(n*(n+n*n)) < S.card) : HasSubsetWithDistinctDistances n S := by
  classical
  by_contra hbad
  apply hbad
  refine rzSmallBalls S ?_ hc
  intro o r
  let P := Finset.univ.filter fun x : S => dist x o = r
  change P.card ≤ _
  by_contra! hp
  have hP : (d+1)^(n*(n+n*n)) < (P.image Subtype.val).card := by
    rwa [Finset.card_image_of_injective _ Subtype.val_injective]
  have hr (x : ℝ^d) (hx : x ∈ P.image Subtype.val) : dist x o.val = r := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ha).2
  obtain ⟨A,ha,hs,hu⟩ := rzSphere _ o.val r n hr hP
  apply hbad
  refine ⟨A,ha.trans ?_,hs,hu⟩
  intro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  exact a.prop

-- An explicit polynomial bound witnesses nonemptiness of the defining set of cardinalities.
private theorem rzBound (d n : ℕ) :
    n ≤ f d n ∧ f d n ≤ (n^4+1) * (d+1)^(n*(n+n*n)) := by
  let M := (d+1)^(n*(n+n*n))
  have hp : 0 < M := by unfold M; positivity
  have hu : n ≤ n^4 := Nat.le_self_pow (by decide) _
  have hc : (n^4+1)*M ∈ cardSet d n := by
    refine ⟨le_trans hu (le_trans (Nat.le_succ _)
      (Nat.le_mul_of_pos_right _ hp)),?_⟩
    intro S hS
    apply rzAll
    rw [hS,Nat.add_mul,Nat.one_mul]
    exact Nat.lt_add_of_pos_right hp
  exact ⟨(Nat.sInf_mem (show (cardSet d n).Nonempty from ⟨_,hc⟩)).1,Nat.sInf_le hc⟩

private theorem rzLog (n : ℕ) (hn : 3 ≤ n) :
    ∀ᶠ d : ℕ in atTop,
      ‖Real.logb 2 (f d n : ℝ)‖ ≤
        ‖(((2*(n*(n+n*n))+1 : ℕ) : ℝ) / Real.log 2) * Real.log (d : ℝ)‖ := by
  filter_upwards [eventually_ge_atTop (n^4+1), eventually_ge_atTop 2] with d hd hd'
  obtain ⟨hl,hu⟩ := rzBound d n
  have hp : 1 ≤ (f d n : ℝ) := by exact_mod_cast (show 1 ≤ f d n by omega)
  have hd₂ : d+1 ≤ d^2 := by nlinarith
  have hm : (f d n:ℝ) ≤ (d:ℝ)^(2*(n*(n+n*n))+1) := by
    exact_mod_cast (calc
      f d n ≤ _ := hu
      _ ≤ d * (d^2)^(n*(n+n*n)) := Nat.mul_le_mul hd (Nat.pow_le_pow_left hd₂ _)
      _ = d^(2*(n*(n+n*n))+1) := by rw [← pow_mul,pow_succ d (2*(n*(n+n*n))),Nat.mul_comm])
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.logb_nonneg (by norm_num) hp)]
  calc
    _ ≤ Real.logb 2 ((d:ℝ)^(2*(n*(n+n*n))+1)) :=
      (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr hm
    _ = (((2*(n*(n+n*n))+1 : ℕ) : ℝ) / Real.log 2) * Real.log (d : ℝ) := by
      rw [Real.logb_pow,Real.logb]; ring
    _ ≤ _ := le_abs_self _

theorem Opn.erdos_1088 :
    ∀ n ≥ 3,
      (fun d : ℕ ↦ Real.logb 2 (f d n : ℝ)) =o[atTop] (fun d : ℕ ↦ (d : ℝ)) := by
  intro n hn
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_left
    (((2*(n*(n+n*n))+1 : ℕ) : ℝ) / Real.log 2)
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [rzLog n hn,h.bound hc] with d hd he
  exact le_trans hd he
