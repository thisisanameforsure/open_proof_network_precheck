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

/-! Erdős problem 944: Let $k \ge 4$ and $r\ge 1$. — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/944.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Erdos944
open Erdos944

/- Formalization by Ranbaixin with OpenAI Codex (GPT-6).
Credit for the four-color construction and height strategy goes to Liam Kruer
and Jensen Kohlmeyer, Vertex-Critical Four-Chromatic Graphs with No Small
Critical Edge Set (author edition https://hexagonmath.org/2611.00772v1,
original manuscript linked from https://github.com/TheJustinSunPrize/awards/pull/5110).
For higher colors we use a variation of the circulant construction in
Skottová and Steiner, https://arxiv.org/abs/2508.08703, section 4.
For earlier Lean work see Left to Solve pull request 16263.
For prior solutions we consulted mathematical expositions and metadata only.

The four-color branch replaces the common factor by pairwise coprime
directions. It gives a closed upper bound via a quadratic recurrence on the
products of the moduli. For q = k-1 at least four the higher-color branch
uses balanced pairs of columns and a separate five-label propagation.
For each m at least 3(2r+1), all orders n congruent to 1 modulo 2qm and
at least 4qm(2r+1)+1 are realized, including 12q(2r+1)^2+1. -/

/- Oriented bad pairs and the bridge to the graph statement. -/
private def ecHard {V : Type u} (R : V → V → Prop) (q t : ℕ) : Prop :=
  ∀ (c : V → Fin q) (E : Finset (V × V)), E.card ≤ t →
    (∀ x y, R x y → c x = c y → (x,y) ∈ E) → False

private def ecHole {V : Type u} (R : V → V → Prop) (q : ℕ) : Prop :=
  ∀ v : V, ∃ c : V → Fin q, ∀ x y, x ≠ v → y ≠ v → R x y → c x ≠ c y

private def ecGraph {V : Type u} (R : V → V → Prop) (hl : ∀ x, ¬ R x x) : SimpleGraph V where
  Adj x y := R x y ∨ R y x
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => h.elim (hl x) (hl x)⟩

private theorem ecPairs {V : Type u} [Finite V] (W : Set (Sym2 V)) :
    ∃ E : Finset (V × V), E.card ≤ 2*W.ncard ∧ ∀ x y, s(x,y) ∈ W → (x,y) ∈ E := by
  classical
  let E := (Set.toFinite {p : V × V | s(p.1,p.2) ∈ W}).toFinset
  have h : (E : Set (V × V)).MapsTo (fun p => s(p.1,p.2)) (Set.toFinite W).toFinset := by
    intro p hp
    simpa [E] using hp
  refine ⟨E,?_,by simp [E]⟩
  rw [Finset.card_eq_sum_card_fiberwise h,Set.ncard_eq_toFinset_card W (Set.toFinite W)]
  have ht : ∀ e : Sym2 V, (E.filter (fun p => s(p.1,p.2) = e)).card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      have hd : E.filter (fun p => s(p.1,p.2) = s(x,y)) ⊆ {(x,y),(y,x)} := by
        rintro ⟨a,b⟩ h'
        have hh := Sym2.eq_iff.mp (Finset.mem_filter.mp h').2
        simpa only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] using hh
      exact (Finset.card_le_card hd).trans ((Finset.card_insert_le _ _).trans (by simp))
  exact (Finset.sum_le_sum fun e _ => ht e).trans (by simp [mul_comm])

private theorem ecBridge {V : Type u} [Finite V] [Nonempty V] {R : V → V → Prop}
    (hl : ∀ x, ¬ R x x) {q r : ℕ} (hp : ecHole R q) (hh : ecHard R q (2*r)) :
    (ecGraph R hl).IsErdos944 (q+1) r := by
  classical
  let G := ecGraph R hl
  have hd : ∀ v, ∃ c : V → Fin q, ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y := by
    intro v
    obtain ⟨c,hc⟩ := hp v
    refine ⟨c,fun x y hx hy e => ?_⟩
    rcases e with e|e
    · exact hc x y hx hy e
    exact (hc y x hy hx e).symm
  have hu : G.Colorable (q+1) := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨c,hc⟩ := hd v
    let g := fun x => if x=v then Fin.last q else (c x).castSucc
    refine ⟨SimpleGraph.Coloring.mk g (fun {x y} e => ?_)⟩
    unfold g
    split_ifs with h h' h₂
    · exact (e.ne (h.trans h'.symm)).elim
    · exact (Fin.castSucc_ne_last _).symm
    · exact Fin.castSucc_ne_last _
    exact fun h₀ => hc x y h h₂ e (Fin.castSucc_injective _ h₀)
  have hn : ¬ G.Colorable q := by
    rintro ⟨c⟩
    exact hh c ∅ (by simp) fun x y h e => (c.valid (show G.Adj x y from .inl h) e).elim
  have he : G.chromaticNumber = (↑(q+1 : ℕ) : ℕ∞) := by
    rw [Nat.cast_add_one]
    exact SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hu,hn⟩
  refine ⟨⟨he,?_⟩,?_⟩
  · intro v
    obtain ⟨c,hc⟩ := hd v
    let K := (⊤ : G.Subgraph).deleteVerts {v}
    have hk : K.coe.Colorable q := by
      refine ⟨SimpleGraph.Coloring.mk (fun x : K.verts => c x.val) (fun {x y} e => ?_)⟩
      exact hc x.val y.val x.property.2 y.property.2 (K.coe_adj_sub x y e)
    change K.coe.chromaticNumber < (⊤ : G.Subgraph).coe.chromaticNumber
    have h₁ : G.chromaticNumber ≤ (⊤ : G.Subgraph).coe.chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Subgraph.topIso (G := G)).symm.toHom
    exact lt_of_lt_of_le (hk.chromaticNumber_le.trans_lt (by rw [he]; exact_mod_cast Nat.lt_succ_self q)) h₁
  intro W hw
  by_contra! h
  obtain ⟨E,hE,h₁⟩ := ecPairs W
  have h₂ : (G.deleteEdges W).chromaticNumber < (q : ℕ∞) + 1 :=
    hw.trans_eq (he.trans (Nat.cast_add_one _))
  have h₃ : (G.deleteEdges W).chromaticNumber ≤ q := by
    exact le_of_not_gt fun h₀ => h₂.not_ge ((ENat.add_one_le_iff (ENat.natCast_ne_top q)).mpr h₀)
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp h₃
  refine hh c E (hE.trans (Nat.mul_le_mul_left _ h)) fun x y e he' => h₁ x y ?_
  exact of_not_not fun hw' => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨Or.inl e,hw'⟩) he'

/- Three-label winding bound via integer levels and a flat triple. -/
private theorem ecCross {a b : ℕ} {d : ℕ → ℤ} {z : ℤ} (h : a ≤ b)
    (ha : d a ≤ z) (hb : z ≤ d b) (hs : ∀ i < b, d (i+1) ≤ d i + 1) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ d i = z := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact ⟨0,le_rfl,le_rfl,by omega⟩
  | succ b ih =>
    by_cases h₁ : d (b+1) = z
    · exact ⟨_,h,le_rfl,h₁⟩
    have h₂ : a ≤ b := by
      by_contra! h'
      have : a = b+1 := by omega
      rw [this] at ha
      omega
    have h₃ := hs b (by omega)
    obtain ⟨i,hi,hj,hz⟩ := ih h₂ (by omega) (fun i h => hs i (by omega))
    exact ⟨i,hi,by omega,hz⟩

private theorem ecFlat {q : ℕ} {d : ℕ → ℤ} (U : Finset ℕ)
    (hs : ∀ i < q, d (i+1) ≤ d i + 1)
    (hp : ∀ i < q, d i < d (i+1) → i ∈ U)
    (ht : d 0 < d q) (hm : 3*(2*U.card+1) ≤ q) :
    ∃ a, a+2 < q ∧ ∀ i, a ≤ i → i ≤ a+2 → i ∉ U ∧ d i = d a := by
  let R := Finset.range q
  let N := R.filter (fun i => d (i+1) < d i)
  have hh : ∀ i ∈ R, d (i+1)-d i + (if i ∈ N then (1:ℤ) else 0) ≤
      (if i ∈ U then (1:ℤ) else 0) := by
    intro i h
    have ha := hs i (Finset.mem_range.mp h)
    have hb := hp i (Finset.mem_range.mp h)
    have he : i ∈ N ↔ d (i+1) < d i := by simp [N,h]
    split_ifs <;> grind
  have hc := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib, Finset.sum_boole,Finset.sum_boole] at hc
  rw [Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hc
  unfold R at hc
  rw [Finset.sum_range_sub] at hc
  have hU : (Finset.range q ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  have hn : N.card < U.card := by unfold N R;omega
  let Z := (N ∪ U).image (fun i => i/3)
  have hz : Z.card < (Finset.range (2*U.card+1)).card := by
    rw [Finset.card_range]
    exact Finset.card_image_le.trans_lt ((Finset.card_union_le _ _).trans_lt (by omega))
  obtain ⟨b,hb,hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card hz
  rw [Finset.mem_range] at hb
  have h₁ : ∀ i, 3*b ≤ i → i ≤ 3*b+2 → i ∉ U ∧ d (i+1) = d i := by
    intro i hi hj
    have h₂ : i ∉ N ∪ U := fun h => hb' (Finset.mem_image.mpr ⟨i,h,by omega⟩)
    have h₃ := not_or.mp (fun h => h₂ (Finset.mem_union.mpr h))
    have h₄ := hp i (by omega)
    have h₅ : ¬ d (i+1) < d i := fun h => h₃.1
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
    exact ⟨h₃.2, le_antisymm (le_of_not_gt fun h => h₃.2 (h₄ h)) (le_of_not_gt h₅)⟩
  refine ⟨3*b,by omega,fun i hi hj => ⟨(h₁ i hi hj).1,?_⟩⟩
  have h₆ := (h₁ (3*b) le_rfl (by omega)).2
  have h₇ := (h₁ (3*b+1) (by omega) (by omega)).2
  rcases (show i = 3*b ∨ i = 3*b+1 ∨ i = 3*b+1+1 by omega) with rfl|rfl|rfl <;> omega



private theorem ecNoRise {q : ℕ} {d c : ℕ → ℤ} (U : Finset ℕ)
    (hs : ∀ i < q, d (i+1) ≤ d i + 1)
    (hc : ∀ i ≤ q, (c i + d i - i) % 3 = (c 0 + d 0) % 3)
    (he : ∀ i j, i < j → j ≤ q → (j-i)%3 = 1 → (c j-c i)%3 = 0 →
      i ∈ U ∧ (j ∈ U ∨ j=q))
    (hm : 3*(2*U.card+1) ≤ q) : d q ≤ d 0 := by
  by_contra! ht
  have hp : ∀ i < q, d i < d (i+1) → i ∈ U := by
    intro i h hi
    have h₁ := hs i h
    have h₂ := hc i h.le
    have h₃ := hc (i+1) h
    exact (he i (i+1) (by omega) (by omega) (by omega) (by omega)).1
  obtain ⟨a,ha,hf⟩ := ecFlat U hs hp ht hm
  rcases lt_or_ge (d 0) (d a) with h|h
  · obtain ⟨z,_,hz,hz'⟩ := ecCross (d:=d) (z := d a - 1) (Nat.zero_le a)
      (by omega) (by omega) (fun i hi => hs i (by omega))
    have hz₀ : z ≠ a := by rintro rfl;omega
    have h₀ : ∃ i, a ≤ i ∧ i ≤ a+2 ∧ (i-z)%3 = 1 := by
      by_cases h₁ : (a-z)%3 = 1
      · exact ⟨a,le_rfl,by omega,h₁⟩
      by_cases h₂ : (a+1-z)%3 = 1
      · exact ⟨a+1,by omega,by omega,h₂⟩
      exact ⟨a+2,by omega,le_rfl,by omega⟩
    obtain ⟨i,hi,hj,hd⟩ := h₀
    obtain ⟨hn,hi'⟩ := hf i hi hj
    have hm₁ := hc i (by omega)
    have hm₂ := hc z (by omega)
    exact (he z i (by omega) (by omega) hd (by omega)).2.elim hn (by omega)
  have hb := (hf (a+2) (by omega) le_rfl).2
  obtain ⟨z,hz,hz',hz''⟩ := ecCross (z := d a + 1) ha.le (by omega) (by omega) hs
  have hz₀ : z ≠ a+2 := by rintro rfl;omega
  have h₀ : ∃ i, a ≤ i ∧ i ≤ a+2 ∧ (z-i)%3 = 1 := by
    by_cases h₁ : (z-a)%3 = 1
    · exact ⟨a,le_rfl,by omega,h₁⟩
    by_cases h₂ : (z-(a+1))%3 = 1
    · exact ⟨a+1,by omega,by omega,h₂⟩
    exact ⟨a+2,by omega,le_rfl,by omega⟩
  obtain ⟨i,hi,hj,hd⟩ := h₀
  obtain ⟨hn,hi'⟩ := hf i hi hj
  have hm₁ := hc i (by omega)
  have hm₂ := hc z hz'
  exact hn (he i z (by omega) hz' hd (by omega)).1

private theorem ecGapUpper {q : ℕ} {c h : ℕ → ℤ} (U : Finset ℕ)
    (hs : ∀ i < q, h i ≤ 3 ∧ h i % 2 = 1 ∧ (h i - (c (i+1)-c i))%3 = 0)
    (he : ∀ i j, i < j → j ≤ q → (j-i)%3 = 1 → (c j-c i)%3 = 0 →
      i ∈ U ∧ (j ∈ U ∨ j=q))
    (hm : 3*(2*U.card+1) ≤ q) : ∑ i ∈ Finset.range q, h i ≤ (q : ℤ) := by
  let H (i : ℕ) := ∑ p ∈ Finset.range i, h p
  let d (i : ℕ) := (H i - i) / 2
  have hd : ∀ i ≤ q, H i = 2*d i + i ∧
      (c i + d i - i) % 3 = (c 0 + d 0) % 3 := by
    intro i
    induction i with
    | zero => simp [d,H]
    | succ i ih =>
      intro hi
      obtain ⟨ha,hb⟩ := ih (by omega)
      obtain ⟨hc,he,hf⟩ := hs i hi
      have hg : H (i+1) = H i + h i := Finset.sum_range_succ _ _
      change H (i+1) = 2*((H (i+1) - ↑(i+1 : ℕ)) / 2) + ↑(i+1 : ℕ) ∧
        (c (i+1) + (H (i+1) - ↑(i+1 : ℕ)) / 2 - ↑(i+1 : ℕ))%3 = _
      omega
  have hu : ∀ i < q, d (i+1) ≤ d i + 1 := by
    intro i hi
    have ha := (hd i hi.le).1
    have hb := (hd (i+1) hi).1
    have hc := (hs i hi).1
    have he' : H (i+1) = H i + h i := Finset.sum_range_succ _ _
    omega
  have hn := ecNoRise U hu (fun i hi => (hd i hi).2) he hm
  have hz := (hd q le_rfl).1
  have h₀ : d 0 = 0 := by simp [d,H]
  change H q ≤ _
  omega

private theorem ecGap {V : Type} [DecidableEq V] {q b : ℕ} {c : V → ℤ} {x : ℕ → V}
    {h : ℕ → ℤ} (E : Finset (V × V)) (hE : E.card ≤ b)
    (hs : ∀ i < q, -3 ≤ h i ∧ h i ≤ 3 ∧ h i % 2 = 1 ∧ (h i - (c (x (i+1))-c (x i)))%3 = 0)
    (hi : Set.InjOn x (Finset.range q))
    (he : ∀ i j, i < j → j ≤ q → (j-i)%3 = 1 → (c (x j)-c (x i))%3 = 0 →
      (x i, x j) ∈ E)
    (hm : 12*b+3 ≤ q) : |∑ i ∈ Finset.range q, h i| ≤ (q : ℤ) := by
  let S := E.image Prod.fst ∪ E.image Prod.snd
  let U := (Finset.range q).filter (fun i => x i ∈ S)
  have hU : U.card ≤ 2*b := by
    have h₁ : U.card = (U.image x).card := (Finset.card_image_of_injOn
      (hi.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
    rw [h₁]
    have h₂ : U.image x ⊆ S := by
      intro y hy
      obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp h).2
    exact (Finset.card_le_card h₂).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add (Finset.card_image_le.trans hE) (Finset.card_image_le.trans hE)).trans (by omega)))
  have h₃ : ∀ i j, i < j → j ≤ q → (j-i)%3 = 1 → (c (x j)-c (x i))%3 = 0 →
      i ∈ U ∧ (j ∈ U ∨ j=q) := by
    intro i j hij hj h₄ h₅
    have h₆ := he i j hij hj h₄ h₅
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨_,h₆,rfl⟩))⟩,?_⟩
    rcases hj.eq_or_lt with h|h
    · exact .inr h
    exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,
      Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨_,h₆,rfl⟩))⟩)
  rw [abs_le]
  refine ⟨?_,ecGapUpper (c:=fun i => c (x i)) U (fun i hi => (hs i hi).2) h₃ (by omega)⟩
  have h₇ := ecGapUpper (h:=fun i => -h i) (c:=fun i => -c (x i)) U (q:=q)
    (fun i hi => by have ht := hs i hi; omega)
    (fun i j hij hj h₄ h₅ => h₃ i j hij hj h₄ (by omega)) (by omega)
  rw [Finset.sum_neg_distrib] at h₇
  omega

/- Partition a full unit walk into marked gaps. -/
private theorem ecWalkInj {n k : ℕ} [NeZero n] {a w : ZMod n} (ha : a * w = 1)
    (v : ZMod n) (h : k ≤ n) :
    Set.InjOn (fun i : ℕ => v + i*a) (Finset.range k) := by
  intro i hi j hj he
  have hi' := (Finset.mem_range.mp hi).trans_le h
  have hj' := (Finset.mem_range.mp hj).trans_le h
  have hz : (i : ZMod n) * a = j * a := add_left_cancel he
  have he' := congrArg (fun y => y*w) hz
  simp only [mul_assoc,ha,mul_one] at he'
  simpa only [ZMod.val_natCast_of_lt hi',ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val he'

private theorem ecWalkSum {n : ℕ} [NeZero n] {a w : ZMod n} (ha : a * w = 1)
    (v : ZMod n) (f : ZMod n → ℤ) :
    ∑ i ∈ Finset.range n, f (v + i*a) = ∑ x, f x := by
  let g := fun i : ℕ => v + i*a
  have hi := ecWalkInj ha v le_rfl
  have h : (Finset.range n).image g = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hi,Finset.card_range,ZMod.card]
  rw [← h,Finset.sum_image hi]

private def ecMark {n q : ℕ} (h : q ∣ n) (i : ℕ) (v : ZMod n) : Prop :=
  (ZMod.castHom h (ZMod q)) v = i

private theorem ecMarked {n q : ℕ} (h : q ∣ n) (i k : ℕ) (a : ZMod n) :
    ecMark h i (↑i + ↑(k*q)*a) := by
  unfold ecMark
  rw [map_add,map_mul,map_natCast,map_natCast,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_mul,add_zero]

private def ecLifted {n : ℕ} (c : ZMod n → ℤ) (a : ZMod n) (f : ZMod n → ℤ) : Prop :=
  ∀ v, -3 ≤ f v ∧ f v ≤ 3 ∧ f v % 2 = 1 ∧ (f v - (c (v+a)-c v))%3 = 0

private theorem ecFullGap {n q i b : ℕ} [NeZero n] (h : q ∣ n) (hqn : q ≤ n) (hb : 12*b+3 ≤ q)
    {c : ZMod n → ℤ} {a w : ZMod n} (ha : a * w = 1)
    {f : ZMod n → ℤ} (hf : ecLifted c a f) (E : Finset (ZMod n × ZMod n)) (hE : E.card ≤ b)
    (he : ∀ v, ecMark h i v → ∀ j k : ℕ, j < k → k ≤ q → (k-j)%3 = 1 →
        (c (v+k*a)-c (v+j*a))%3 = 0 → (v+j*a,v+k*a) ∈ E) :
    |∑ x, f x| ≤ (n : ℤ) := by
  let g (j : ℕ) := f (↑i + ↑j*a)
  have hs : ∀ m : ℕ, |∑ j ∈ Finset.range (m*q), g j| ≤ ↑(m*q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,Nat.cast_add]
      refine (abs_add_le _ _).trans (add_le_add ih ?_)
      let v : ZMod n := ↑i + ↑(m*q)*a
      have hg : ∀ j, g (m*q+j) = f (v+↑j*a) := fun j => by
        simp [g,v,add_mul,add_assoc]
      simp_rw [hg]
      refine ecGap (c:=c) E hE ?_ (ecWalkInj ha v hqn) (he v (ecMarked h i m a)) hb
      intro j _
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using hf (v+↑j*a)
  obtain ⟨m,hm⟩ := h
  rw [← ecWalkSum ha (↑i) f]
  change |∑ j ∈ Finset.range n, g j| ≤ _
  have h₁ := hs m
  rw [mul_comm m q,← hm] at h₁
  exact h₁

/- Proper squares and three-step lifts. -/
private def ecNice {n : ℕ} (c : ZMod n → ℤ) (a : ZMod n) : Prop :=
  ∀ v, (c (v+a) - c v)%3 ≠ 0

private def ecSign {n : ℕ} (c : ZMod n → ℤ) (a v : ZMod n) : ℤ :=
  if (c (v+a) - c v)%3 = 1 then 1 else -1

private theorem ecSignBound {n : ℕ} {c : ZMod n → ℤ} {a : ZMod n} (ha : ecNice c a)
    (v : ZMod n) :
    -1 ≤ ecSign c a v ∧ ecSign c a v ≤ 1 ∧ ecSign c a v%2 = 1 ∧
      (ecSign c a v - (c (v+a) - c v))%3 = 0 := by
  have h := ha v
  unfold ecSign
  split <;> omega

private theorem ecSquare {n : ℕ} {c : ZMod n → ℤ} {a b : ZMod n}
    (ha : ecNice c a) (hb : ecNice c b) (v : ZMod n) :
    ecSign c b (v+a) - ecSign c b v = ecSign c a (v+b) - ecSign c a v := by
  have h₁ := ecSignBound ha v
  have h₂ := ecSignBound hb v
  have h₃ := ecSignBound ha (v+b)
  have h₄ := ecSignBound hb (v+a)
  rw [add_right_comm v a b] at h₄
  omega

private theorem ecTriple {n : ℕ} {c : ZMod n → ℤ} {a z x y : ZMod n}
    (ha : ecNice c a) (hx : ecNice c x) (hy : ecNice c y) (he : z = x+x+y) :
    ∃ f : ZMod n → ℤ, ecLifted c z f ∧
      ∀ v, f (v+a) - f v = ecSign c a (v+z) - ecSign c a v := by
  subst z
  let f := fun v => ecSign c x v + ecSign c x (v+x) + ecSign c y (v+x+x)
  refine ⟨f,fun v => ?_,fun v => ?_⟩
  · have h₁ := ecSignBound hx v
    have h₂ := ecSignBound hx (v+x)
    have h₃ := ecSignBound hy (v+x+x)
    unfold f
    rw [← add_assoc v (x+x) y,← add_assoc v x x]
    omega
  have h₁ := ecSquare ha hx v
  have h₂ := ecSquare ha hx (v+x)
  have h₃ := ecSquare ha hy (v+x+x)
  unfold f
  rw [← add_assoc v (x+x) y,← add_assoc v x x,add_right_comm v a x,add_right_comm (v+x) a x]
  omega

private def ecPath {n : ℕ} (c : ZMod n → ℤ) (a : ZMod n) (p : ℕ) (v : ZMod n) : ℤ :=
  ∑ i ∈ Finset.range p, ecSign c a (v+i*a)

private theorem ecPathProperties {n : ℕ} {c : ZMod n → ℤ} {a : ZMod n}
    (ha : ecNice c a) (p : ℕ) (v : ZMod n) :
    ecPath c a p (v+a) - ecPath c a p v = ecSign c a (v+p*a) - ecSign c a v ∧
    (ecPath c a p v - p)%2 = 0 ∧
    (ecPath c a p v - (c (v+p*a)-c v))%3 = 0 := by
  induction p with
  | zero => simp [ecPath]
  | succ p ih =>
    have h₁ := ecSignBound ha (v+↑p*a)
    have hs : ∀ u, ecPath c a (p+1) u = ecPath c a p u + ecSign c a (u+p*a) :=
      fun u => Finset.sum_range_succ _ _
    rw [hs,hs,Nat.cast_succ,add_mul,one_mul,← add_assoc v (↑p*a) a,add_right_comm v a (↑p*a)]
    omega

private theorem ecPathConstant {n : ℕ} [NeZero n] {c : ZMod n → ℤ} {a w z : ZMod n}
    (ha : ecNice c a) (hw : a*w=1) (p : ℕ) (hp : z=p*a)
    {f : ZMod n → ℤ} (hf : ecLifted c z f)
    (hd : ∀ v, f (v+a)-f v = ecSign c a (v+z)-ecSign c a v) :
    ∃ k : ℤ, ∀ v, f v = ecPath c a p v + (3*(1-p) + 6*k) := by
  subst z
  let D := fun v => f v - ecPath c a p v
  have ht : ∀ v, D (v+a) = D v := by
    intro v
    have h₁ := (ecPathProperties ha p v).1
    have h₂ := hd v
    unfold D
    omega
  have hi : ∀ j : ℕ, D (↑j*a) = D 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,ht,ih]
  have hn : ∀ v, D v = D 0 := by
    intro v
    have h := hi (v*w).val
    rwa [ZMod.natCast_zmod_val,mul_assoc,mul_comm w a,hw,mul_one] at h
  have h₁ := hf 0
  have h₂ := (ecPathProperties ha p 0).2
  refine ⟨(D 0-3*(1-p))/6,fun v => ?_⟩
  have h₃ := hn v
  unfold D at *
  omega

private theorem ecAddSum {V : Type} [AddGroup V] [Fintype V] (a : V) (f : V → ℤ) :
    ∑ v, f (v+a) = ∑ v, f v := Equiv.sum_comp (Equiv.addRight a) f

private theorem ecPathSum {n : ℕ} [NeZero n] (c : ZMod n → ℤ) (a : ZMod n) (p : ℕ) :
    ∑ v, ecPath c a p v = ↑p * ∑ v, ecSign c a v := by
  unfold ecPath
  rw [Finset.sum_comm]
  have h : ∀ i : ℕ, ∑ v, ecSign c a (v+i*a) = ∑ v, ecSign c a v :=
    fun i => ecAddSum (i*a) (ecSign c a)
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/- Integral height character and the middle third. -/
private theorem ecBaseSum {n : ℕ} [NeZero n] {c : ZMod n → ℤ} {a w : ZMod n}
    (ha : ecNice c a) (hw : a*w=1) :
    ∃ m : ℤ, ∑ v, ecSign c a v = 3*(n:ℤ)+6*m := by
  have h := (ecPathProperties ha n 0).2
  unfold ecPath at h
  rw [ecWalkSum hw,ZMod.natCast_self,zero_mul,add_zero] at h
  refine ⟨((∑ v, ecSign c a v)-3*n)/6,by omega⟩

private theorem ecChar {n : ℕ} [NeZero n] {c : ZMod n → ℤ} {a w : ZMod n}
    (ha : ecNice c a) (hw : a*w=1) :
    ∃ K : ℤ, ∀ z : ℤ, (∃ x y : ZMod n, ecNice c x ∧ ecNice c y ∧ (z : ZMod n) = x+x+y) →
      ∃ (f : ZMod n → ℤ) (k : ℤ), ecLifted c (z : ZMod n) f ∧
        ∑ v, f v = 3*(n:ℤ)+6*K*z+6*n*k := by
  obtain ⟨m,hm⟩ := ecBaseSum ha hw
  refine ⟨m*w.val,?_⟩
  rintro z ⟨x,y,hx,hy,hz⟩
  obtain ⟨f,hf,hd⟩ := ecTriple ha hx hy hz
  let p := (w*z).val
  have hp : (p : ZMod n) = w*z := ZMod.natCast_zmod_val _
  have hp' : (z : ZMod n) = p*a := by rw [hp,mul_right_comm, mul_comm w a,hw,one_mul]
  obtain ⟨k,hk⟩ := ecPathConstant ha hw p hp' hf hd
  have ht : ((w.val * z : ℤ) : ZMod n) = (↑(p : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val,hp]
  obtain ⟨u,hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ht
  refine ⟨f,k+m*u,hf,?_⟩
  simp_rw [hk]
  rw [Finset.sum_add_distrib,ecPathSum,hm,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  linear_combination 6*m*hu

private theorem ecCost {n b : ℕ} [NeZero n] {c : ZMod n → ℤ} {a : ZMod n}
    {f : ZMod n → ℤ} (hf : ecLifted c a f)
    (E : Finset (ZMod n × ZMod n)) (hE : E.card ≤ b)
    (he : ∀ v, (c (v+a)-c v)%3 = 0 → (v,v+a) ∈ E) :
    |∑ x, f x| ≤ (n : ℤ) + 2*b := by
  let U := E.image Prod.fst
  have h : ∀ x, |f x| ≤ 1 + 2*(if x ∈ U then (1:ℤ) else 0) := by
    intro x
    have h₁ := hf x
    rw [abs_le]
    split_ifs with h
    · omega
    have h₂ : (c (x+a)-c x)%3 ≠ 0 := fun hh => h (Finset.mem_image.mpr ⟨_,he x hh,rfl⟩)
    omega
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  have hU := (Finset.card_le_card (show (Finset.univ.filter fun i => i ∈ U) ⊆ U
    from fun _ h => (Finset.mem_filter.mp h).2)).trans (Finset.card_image_le.trans hE)
  omega

private theorem ecMiddle {n b x k S : ℤ} (h : 0 ≤ b) (hb : b < n)
    (he : S = 3*n + 6*x + 6*n*k)
    (hs : |S| ≤ n + 2*b) :
    n-b ≤ 3*(x%n) ∧ 3*(x%n) ≤ 2*n+b := by
  have h₁ := Int.emod_nonneg x (show n ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos x (show 0 < n by omega)
  have h₃ := Int.emod_add_mul_ediv x n
  let z := x/n + k
  have hh : S = 3*n + 6*(x%n) + 6*n*z := by
    unfold z
    linear_combination he - 6*h₃
  rw [mul_assoc 6 n z] at hh
  rw [abs_le] at hs
  have h₄ : z = -1 := by
    by_contra! ht
    rcases lt_or_gt_of_ne ht with h'|h'
    · have hm := mul_le_mul_of_nonneg_left (show z ≤ -2 by omega) (show 0 ≤ n by omega)
      rw [mul_neg] at hm
      omega
    have hm := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ z by omega)
    omega
  rw [h₄,mul_neg_one] at hh
  omega

/- A finite grid of simultaneous congruences. -/
private theorem ecBezout {c m : ℤ} (h : IsCoprime c m) (d : ℤ) :
    ∃ x, c*x ≡ d [ZMOD m] := by
  obtain ⟨u,v,hu⟩ := h
  refine ⟨u*d,Int.modEq_iff_dvd.mpr ⟨v*d,?_⟩⟩
  linear_combination -d*hu

private theorem ecCrt {a b : ℤ} (h : IsCoprime a b) (x y : ℤ) :
    ∃ z, z ≡ x [ZMOD a] ∧ z ≡ y [ZMOD b] := by
  obtain ⟨t,ht⟩ := ecBezout h (y-x)
  refine ⟨x+a*t,Int.modEq_iff_dvd.mpr ⟨-t,by ring⟩,?_⟩
  simpa only [add_sub_cancel] using ht.add_left x

private theorem ecGrid {T : Finset ℤ} {m : ℤ} {s c : ℤ → ℤ}
    (h₀ : ∀ i ∈ T, IsCoprime m (s i)) (h₁ : ∀ i ∈ T, IsCoprime (c i) (s i))
    (h₂ : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → IsCoprime (s i) (s j))
    (a : ℤ) (d : ℤ → ℤ) :
    ∃ x, x ≡ a [ZMOD m] ∧ ∀ i ∈ T, c i*x ≡ d i [ZMOD s i] := by
  induction T using Finset.induction_on with
  | empty => exact ⟨a,.rfl,by simp⟩
  | @insert i T hi ih =>
    have h : ∀ j ∈ T, j ∈ insert i T := fun _ => Finset.mem_insert_of_mem
    obtain ⟨x,hx,hx'⟩ := ih (fun j hj => h₀ j (h j hj))
      (fun j hj => h₁ j (h j hj)) (fun j hj k hk => h₂ j (h j hj) k (h k hk))
    have h₃ : IsCoprime (m*∏ j ∈ T, s j) (s i) :=
      (h₀ i (by simp)).mul_left (IsCoprime.prod_left fun j hj =>
        h₂ j (h j hj) i (by simp) (fun he => hi (he ▸ hj)))
    obtain ⟨y,hy⟩ := ecBezout (h₁ i (by simp)) (d i)
    obtain ⟨z,hz,hz'⟩ := ecCrt h₃ x y
    refine ⟨z,(hz.of_dvd (dvd_mul_right _ _)).trans hx,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (hz'.mul_left _).trans hy
    have hd : s j ∣ m*∏ t ∈ T, s t :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem s hj) _
    exact ((hz.of_dvd hd).mul_left _).trans (hx' j hj)

private theorem ecShift {m : ℤ} (hm : 0 < m) (a b : ℤ) :
    ∃ x, b ≤ x ∧ x < b+m ∧ x ≡ a [ZMOD m] := by
  refine ⟨b+(a-b)%m,?_,?_,?_⟩
  · exact le_add_of_nonneg_right (Int.emod_nonneg _ hm.ne')
  · exact add_lt_add_right (Int.emod_lt_of_pos _ hm) _
  simpa only [add_sub_cancel] using (Int.mod_modEq (a-b) m).add_left b

private theorem ecCoprimeShift {m a b : ℤ} (h : IsCoprime a m) (ha : a ≡ b [ZMOD m]) :
    IsCoprime b m := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp ha
  rw [hu]
  exact h.add_mul_left_left u

/- Construct pairwise coprime directions and bound their product. -/
private def ecA (D j : ℤ) : ℤ := D*(j-1)+2

private def ecSeed (D j : ℤ) : Prop := 200 ≤ j ∧ j%6=0 ∧ j ≡ 1 [ZMOD D-2]

private def ecFamily (D : ℤ) (T : Finset ℤ) : Prop :=
  (∀ j ∈ T, ecSeed D j) ∧
  (∀ i ∈ T, ∀ j ∈ T, i < j → ecA D i < j ∧ i * ecA D j ≡ 2 [ZMOD ecA D i])

private def ecL (D : ℤ) (T : Finset ℤ) : ℤ := 3*∏ j ∈ T, ecA D j

private def ecStep (D : ℤ) (T : Finset ℤ) : Finset ℤ := insert 1 (T.image (ecA D))

private def ecReg (D : ℤ) : Prop := 33 ≤ D ∧ D%6=3

private theorem ecLargeA {D j : ℤ} (hD : ecReg D) (hj : ecSeed D j) : 30*j ≤ ecA D j := by
  have h := mul_le_mul_of_nonneg_right hD.1 (show 0 ≤ j-1 by have h := hj.1;omega)
  have h' := hj.1
  unfold ecA
  omega

private theorem ecModA {D j : ℤ} (hD : ecReg D) (hj : ecSeed D j) : ecA D j%6=5 := by
  have h : D ≡ 3 [ZMOD 6] := hD.2
  have h' : j ≡ 0 [ZMOD 6] := hj.2.1
  exact ((h.mul (h'.sub_right 1)).add_right 2).eq.trans (by decide)

private theorem ecCoprimeA {D j : ℤ} (hD : ecReg D) (hj : ecSeed D j) :
    IsCoprime 6 (ecA D j) ∧ IsCoprime D (ecA D j) ∧
    IsCoprime (D-2) (ecA D j) ∧ IsCoprime j (ecA D j) := by
  have h₁ : IsCoprime 6 (ecA D j) := by
    have hh := ecModA hD hj
    exact ⟨ecA D j/6+1,-1,by omega⟩
  have h₂ : IsCoprime 2 D := by
    have hh := hD.2
    exact ⟨-(D/2),1,by omega⟩
  have h₃ : IsCoprime 2 (D-2) := by
    have hh := hD.2
    exact ⟨-((D-2)/2),1,by omega⟩
  have h₄ : IsCoprime j (D-2) :=
    ecCoprimeShift (show IsCoprime 1 (D-2) from ⟨1,0,by ring⟩) hj.2.2.symm
  have h₅ : ecA D j = D*j-(D-2) := by unfold ecA;ring
  refine ⟨h₁,(h₂.mul_add_left_left (j-1)).symm,?_,?_⟩
  · rw [h₅]
    have h₆ : IsCoprime D (D-2) := by
      exact ecCoprimeShift h₃ (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
    exact ecCoprimeShift (h₆.mul_left h₄)
      (Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩) |>.symm
  rw [h₅]
  obtain ⟨u,v,hv⟩ := h₄
  exact ⟨u+v*D,-v,by linear_combination hv⟩

private theorem ecTwoCoprime {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    {i j : ℤ} (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    IsCoprime (ecA D i) (ecA D j) := by
  have h : ∀ i ∈ T, ∀ j ∈ T, i < j → IsCoprime (ecA D i) (ecA D j) := by
    intro i hi j hj hij
    have h₂ : IsCoprime 2 (ecA D i) := (ecCoprimeA hD (hT.1 i hi)).1.of_isCoprime_of_dvd_left
      (by decide : (2:ℤ) ∣ 6)
    exact ((ecCoprimeShift h₂ (hT.2 i hi j hj hij).2.symm).of_mul_left_right).symm
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact h i hi j hj h'
  exact (h j hj i hi h').symm

private theorem ecProdPos {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T) :
    0 < ∏ j ∈ T, ecA D j := by
  apply Finset.prod_pos
  intro j hj
  have h := hT.1 j hj
  have h' := ecLargeA hD h
  have h₁ := h.1
  omega

private theorem ecSmall {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    {j : ℤ} (hj : j ∈ T) :
    200 ≤ j ∧ 30*j ≤ ecA D j ∧ ecA D j ≤ ∏ k ∈ T, ecA D k := by
  exact ⟨(hT.1 j hj).1,ecLargeA hD (hT.1 j hj),Int.le_of_dvd
    (ecProdPos hD hT) (Finset.dvd_prod_of_mem _ hj)⟩

private def ecB (D : ℤ) : ℤ := D*(6*D+201)

private theorem ecExtend {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T) :
    ∃ k : ℤ, k ∉ T ∧ ecFamily D (insert k T) ∧
      (∏ j ∈ insert k T, ecA D j) ≤ ecB D*(∏ j ∈ T, ecA D j)^2 := by
  let P := ∏ j ∈ T, ecA D j
  let M := 6*(D-2)
  have hP : 0 < P := ecProdPos hD hT
  have hd := hD.1
  have hM : 0 < M := by unfold M;omega
  have h₁ : IsCoprime 6 (D-2) := by
    have h := hD.2
    exact ⟨-((D-2)/6),1,by omega⟩
  obtain ⟨u,hu,hu'⟩ := ecCrt h₁ 0 1
  have ht := fun j hj => ecCoprimeA hD (hT.1 j hj)
  obtain ⟨x,hx,hx'⟩ := ecGrid (s:=ecA D) (m:=M) (c:=fun j => j*D)
    (fun j hj => (ht j hj).1.mul_left (ht j hj).2.2.1)
    (fun j hj => (ht j hj).2.2.2.mul_left (ht j hj).2.1)
    (fun _ hi _ hj hij => ecTwoCoprime hD hT hi hj hij) u (fun j => 2+j*(D-2))
  obtain ⟨k,hk,hk',h₃⟩ := ecShift (mul_pos hM hP) x (P+200)
  have h₄ := (h₃.of_dvd (dvd_mul_right M P)).trans hx
  have h₅ : ecSeed D k := ⟨by omega,((h₄.of_dvd (dvd_mul_right 6 (D-2))).trans hu).eq,
    (h₄.of_dvd (dvd_mul_left (D-2) 6)).trans hu'⟩
  have h₆ : ∀ j ∈ T, j < k ∧ ecA D j < k := by
    intro j hj
    obtain ⟨h,h',h''⟩ := ecSmall hD hT hj
    change ecA D j ≤ P at h''
    omega
  have h₇ : k ∉ T := fun h => lt_irrefl _ (h₆ k h).1
  refine ⟨k,h₇,⟨?_,?_⟩,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h₅
    exact hT.1 j hj
  · intro i hi j hj hij
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · have hi' : i ∈ T := (Finset.mem_insert.mp hi).resolve_left hij.ne
      have he := ((h₃.of_dvd (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (ecA D) hi') M)).mul_left _).trans (hx' i hi')
      refine ⟨(h₆ i hi').2,?_⟩
      rw [show i*ecA D j = i*D*j-i*(D-2) by unfold ecA; ring]
      simpa only [add_sub_cancel_right] using he.sub_right (i*(D-2))
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (hij.not_gt (h₆ j hj').1).elim
    exact hT.2 i hi j hj' hij
  rw [Finset.prod_insert h₇]
  have h₈ : k ≤ (6*D+201)*P := by
    unfold M at hk'
    rw [show 6*(D-2)*P = 6*(D*P)-12*P by ring] at hk'
    rw [show (6*D+201)*P = 6*(D*P)+201*P by ring]
    omega
  have h₉ : ecA D k ≤ ecB D*P := by
    have h := mul_le_mul_of_nonneg_left h₈ (show 0 ≤ D by omega)
    unfold ecA ecB
    rw [mul_sub,mul_one,mul_assoc D (6*D+201)]
    omega
  change ecA D k*P ≤ ecB D*P^2
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₉ hP.le

private theorem ecFamilyExists {D : ℤ} (hD : ecReg D) (p : ℕ) :
    ∃ T : Finset ℤ, T.card = p ∧ ecFamily D T ∧
      ecB D*(∏ j ∈ T, ecA D j) ≤ ecB D^(2^p) := by
  induction p with
  | zero => exact ⟨∅,rfl,by simp [ecFamily],by simp⟩
  | succ p ih =>
    obtain ⟨T,hc,hT,hP⟩ := ih
    obtain ⟨k,hk,he,hm⟩ := ecExtend hD hT
    refine ⟨insert k T,by rw [Finset.card_insert_of_notMem hk,hc],he,?_⟩
    have hd : 0 < D := by have h := hD.1;omega
    have hb : 0 < ecB D := by unfold ecB; positivity
    rw [pow_succ 2,pow_mul]
    refine (mul_le_mul_of_nonneg_left hm hb.le).trans ?_
    rw [← mul_assoc,← sq,← mul_pow]
    exact pow_le_pow_left₀ (mul_pos hb (ecProdPos hD hT)).le hP _

private def ecData (D n q b : ℤ) (T : Finset ℤ) : Prop :=
  ecReg D ∧ ecFamily D T ∧
  1 ≤ q ∧ D = 33*q ∧ 0 ≤ b ∧
  1000*(b+1)*q*ecL D T^2 ≤ n ∧
  n%3=1 ∧ q ∣ n ∧ ∀ j ∈ T, j*n ≡ -1 [ZMOD ecA D j]

private theorem ecParams {D q b : ℤ} {T : Finset ℤ}
    (hD : ecReg D) (hT : ecFamily D T) (hq : 1 ≤ q) (h : D=33*q)
    (hb : 0 ≤ b) (hq' : q%3=1) :
    ∃ n : ℕ, ecData D n q b T ∧
      (n : ℤ) < 1000*(b+1)*q*ecL D T^2 + q*ecL D T := by
  let P := ∏ j ∈ T, ecA D j
  let L := ecL D T
  have hP : 0 < P := ecProdPos hD hT
  have hL : 0 < L := by unfold L ecL;exact mul_pos (by decide) hP
  have ht := fun j hj => ecCoprimeA hD (hT.1 j hj)
  have hd : 3*q ∣ D := ⟨11,by rw [h];ring⟩
  obtain ⟨x,hx,hx'⟩ := ecGrid (s:=ecA D) (m:=3*q) (c:=fun j => j)
    (fun j hj => (ht j hj).2.1.of_isCoprime_of_dvd_left hd)
    (fun j hj => (ht j hj).2.2.2)
    (fun _ hi _ hj hij => ecTwoCoprime hD hT hi hj hij) q (fun _ => -1)
  obtain ⟨n,hn,hn',he⟩ := ecShift (mul_pos (show 0 < q by omega) hL)
    x (1000*(b+1)*q*L^2)
  have hc : (n.toNat:ℤ) = n := Int.toNat_of_nonneg (by
    have h' : 0 ≤ 1000*(b+1)*q*L^2 := by positivity
    omega)
  have he' : n ≡ x [ZMOD 3*q*P] := by
    rw [show 3*q*P=q*L by unfold L ecL P;ring]
    exact he
  have h₁ := (he'.of_dvd (dvd_mul_right _ _)).trans hx
  refine ⟨n.toNat,?_⟩
  rw [hc]
  refine ⟨⟨hD,hT,hq,h,hb,hn,?_,?_,?_⟩,hn'⟩
  · exact ((h₁.of_dvd (dvd_mul_right 3 q)).eq).trans hq'
  · exact Int.modEq_zero_iff_dvd.mp ((h₁.of_dvd (dvd_mul_left q 3)).trans
      (dvd_refl q).modEq_zero_int)
  intro j hj
  exact ((he'.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (ecA D) hj)
    (3*q))).mul_left _).trans (hx' j hj)

private theorem ecSize {D n q b : ℤ} {T : Finset ℤ} (h : ecData D n q b T) :
    3 ≤ ecL D T ∧ 1000*q*ecL D T ≤ n ∧ 1000*(b+1)*ecL D T^2 ≤ n ∧ 1000*(b+1) ≤ n := by
  obtain ⟨hD,hT,hq,_,hb,hn,_⟩ := h
  have hL : 3 ≤ ecL D T := by unfold ecL; have h := ecProdPos hD hT;omega
  have h₁ := mul_le_mul_of_nonneg_right hq (show 0 ≤ 1000*(b+1)*ecL D T^2 by positivity)
  have h₂ : 1000*(b+1)*ecL D T^2 ≤ n := by
    rw [one_mul] at h₁
    rw [mul_right_comm,mul_comm] at hn
    exact h₁.trans hn
  have h₃ : 1000*q*ecL D T ≤ n := by
    refine le_trans ?_ hn
    rw [mul_assoc 1000 (b+1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by omega)
      (by omega)) (by decide)) (le_self_pow₀ (by omega) (by decide)) (by omega) (by positivity)
  have h₄ : 1000*(b+1) ≤ n := (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (show 1 ≤ ecL D T by omega))).trans h₂
  exact ⟨hL,h₃,h₂,h₄⟩

private theorem ecStepCard {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T) :
    (ecStep D T).card = T.card+1 := by
  have h₁ : 1 ∉ T.image (ecA D) := by
    intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have h := ecSmall hD hT hj
    omega
  have h₂ : Function.Injective (ecA D) := by
    intro i j he
    unfold ecA at he
    have h := mul_left_cancel₀ (show D ≠ 0 by have h := hD.1;omega)
      (add_right_cancel he)
    omega
  unfold ecStep
  rw [Finset.card_insert_of_notMem h₁,Finset.card_image_of_injective _ h₂]

private theorem ecStepSmall {D n q b s : ℤ} {T : Finset ℤ} (h : ecData D n q b T)
    (hs : s ∈ ecStep D T) : 0 < s ∧ q*s < n ∧ s < n := by
  have h₁ := ecSize h
  obtain ⟨hD,hT,hq,_,_⟩ := h
  have h₂ : 0 < s ∧ s ≤ ecL D T := by
    rcases Finset.mem_insert.mp hs with rfl|h'
    · exact ⟨by decide,by omega⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h'
    have ht := ecSmall hD hT hj
    unfold ecL
    omega
  have h₃ := mul_le_mul_of_nonneg_left h₂.2 (show 0 ≤ q by omega)
  have h₄ := le_mul_of_one_le_left h₂.1.le hq
  have h₅ : 1000*(q*ecL D T) ≤ n := by rw [← mul_assoc];exact h₁.2.1
  omega

/- Ratios of steps and the punctured colorings. -/
private def ecGeneric (D : ℤ) (T : Finset ℤ) (s : ℤ) : Prop :=
  s%3=2 ∧ ∀ j ∈ T, (j*s % ecA D j)%3=2

private def ecCore (D n : ℤ) (T : Finset ℤ) (s : ℤ) : Prop :=
  s ∈ ecStep D T ∨ (0<s ∧ s<n ∧ ecGeneric D T s)

private def ecSlope (n a s t : ℤ) : Prop :=
  ∃ u : ℤ, 0 < u ∧ t*u < n ∧ u%3=2 ∧ a*u ≡ s [ZMOD n]

private theorem ecSmallResidue {D n q b i j : ℤ} {T : Finset ℤ} (h : ecData D n q b T)
    (hi : i ∈ T) (hj : j ∈ T) (he : i ≠ j) :
    ∃ e : ℤ, 0 < e ∧ e ≤ 3*j ∧ e%3=2 ∧ e ≡ j * ecA D i [ZMOD ecA D j] := by
  obtain ⟨hD,hT,hq,hd,_⟩ := h
  have h₁ := (hT.1 j hj).1
  have h₂ := (hT.1 i hi).1
  rcases lt_or_gt_of_ne he with h'|h'
  · let e := 2*j + (D-2)*(i-1)
    have ht := (hT.2 i hi j hj h').1
    have hv : e = 2*j + ecA D i - 2*i := by unfold e ecA;ring
    have hw := ecLargeA hD (hT.1 i hi)
    have h₃ := (hT.1 i hi).2.1
    have h₄ := (hT.1 j hj).2.1
    have h₅ := ecModA hD (hT.1 i hi)
    exact ⟨e,by omega,by omega,by omega,
      Int.modEq_iff_dvd.mpr ⟨i-1,by unfold e ecA;ring⟩⟩
  exact ⟨2,by decide,by omega,by decide,(hT.2 j hj i hi h').2.symm⟩

private theorem ecDivLift {s a j n e : ℤ} (hn : j*n ≡ -1 [ZMOD a])
    (he : e ≡ j*s [ZMOD a]) :
    ∃ u : ℤ, a*u = s + e*n := by
  have h₁ : e*n ≡ -s [ZMOD a] := by
    rw [← mul_neg_one s]
    exact (he.mul_right n).trans (by rw [mul_comm j s,mul_assoc];exact hn.mul_left s)
  have h₂ : a ∣ s+e*n := Int.modEq_zero_iff_dvd.mp (by
    simpa only [add_neg_cancel] using h₁.add_left s)
  obtain ⟨u,hu⟩ := h₂
  exact ⟨u,hu.symm⟩

private theorem ecRatio {s a j n e t : ℤ} (hn : j*n ≡ -1 [ZMOD a])
    (ha : 0<a) (hn' : 0<n) (ha₃ : a%3=2) (hn₃ : n%3=1)
    (hs : 0<s) (hs' : t*s<n)
    (he : e ≡ j*s [ZMOD a]) (he₀ : 0≤e) (he' : t*e<a) (hm : (s+e)%3=1) :
    ecSlope n a s t := by
  obtain ⟨u,hu⟩ := ecDivLift hn he
  refine ⟨u,?_,?_,?_,Int.modEq_iff_dvd.mpr ⟨-e,by rw [hu];ring⟩⟩
  · apply pos_of_mul_pos_right _ ha.le
    rw [hu]
    exact add_pos_of_pos_of_nonneg hs (mul_nonneg he₀ hn'.le)
  · apply lt_of_mul_lt_mul_left _ ha.le
    rw [mul_left_comm,hu,mul_add,← mul_assoc t e]
    have h := mul_le_mul_of_nonneg_right (show t*e+1≤a by omega) hn'.le
    rw [add_mul,one_mul] at h
    omega
  have h₁ : a ≡ 2 [ZMOD 3] := ha₃
  have h₂ : n ≡ 1 [ZMOD 3] := hn₃
  have h₃ := (h₁.mul_right u).eq
  have h₄ := ((h₂.mul_left e).add_left s).eq
  rw [mul_one] at h₄
  omega

private theorem ecMargin {D n q b j : ℤ} {T : Finset ℤ} (h : ecData D n q b T)
    (hj : j ∈ T) : q*(3*j) < ecA D j := by
  obtain ⟨hD,hT,hq,hd,_⟩ := h
  have h₁ := (hT.1 j hj).1
  have h₂ : 3*j < 33*(j-1) := by omega
  have h₃ := mul_lt_mul_of_pos_left h₂ (show 0<q by omega)
  unfold ecA
  rw [hd,mul_comm 33 q,mul_assoc q 33]
  omega

private theorem ecStepSlope {D n q b a s : ℤ} {T : Finset ℤ} (h : ecData D n q b T)
    (ha : a ∈ ecStep D T) (hs : s ∈ ecStep D T) (hne : a ≠ s) :
    ecSlope n a s q := by
  obtain ⟨hs₀,hs₁,hs₂⟩ := ecStepSmall h hs
  have hn' := hs₀.trans hs₂
  have h₁ := fun j hj => ecMargin h (j:=j) hj
  obtain ⟨hD,hT,hq,_,_,_,hn,_,hz⟩ := id h
  rcases Finset.mem_insert.mp ha with rfl|ha'
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hs).resolve_left hne.symm)
    have h₂ := ecModA hD (hT.1 i hi)
    exact ⟨_,hs₀,hs₁,by omega,by rw [one_mul]⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha'
  have h₂ := ecModA hD (hT.1 j hj)
  have h₃ := ecSmall hD hT hj
  rcases Finset.mem_insert.mp hs with rfl|hs'
  · have h₄ := (hT.1 j hj).2.1
    have h₅ := mul_le_mul_of_nonneg_left (show j ≤ 3*j by omega) (show 0 ≤ q by omega)
    exact ecRatio (hz j hj) (by omega) hn' (by omega) hn hs₀ hs₁
      (show j ≡ j*1 [ZMOD ecA D j] by rw [mul_one]) (by omega) (h₅.trans_lt (h₁ j hj)) (by omega)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs'
  obtain ⟨e,he₀,he₁,he₂,he₃⟩ := ecSmallResidue h hi hj (fun h' => hne (congrArg (ecA D) h'.symm))
  have h₄ := ecModA hD (hT.1 i hi)
  exact ecRatio (hz j hj) (by omega) hn' (by omega) hn hs₀ hs₁ he₃ he₀.le
    ((mul_le_mul_of_nonneg_left he₁ (by omega : 0 ≤ q)).trans_lt (h₁ j hj)) (by omega)

private theorem ecGenericSlope {D n q b a s : ℤ} {T : Finset ℤ} (h : ecData D n q b T)
    (ha : a ∈ ecStep D T) (hs : 0 < s) (hs' : s < n) (hg : ecGeneric D T s) :
    ecSlope n a s 1 := by
  obtain ⟨hD,hT,_,_,_,_,hn,_,hz⟩ := h
  rcases Finset.mem_insert.mp ha with rfl|ha'
  · exact ⟨_,hs,by rwa [one_mul],hg.1,by rw [one_mul]⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha'
  have h₂ := ecModA hD (hT.1 j hj)
  have h₃ := ecSmall hD hT hj
  have h₄ := hg.1
  have h₅ := hg.2 j hj
  have h₆ : 0 < ecA D j := by omega
  exact ecRatio (hz j hj) h₆ (hs.trans hs') (by omega) hn hs (by rwa [one_mul])
    (Int.mod_modEq _ _) (Int.emod_nonneg _ h₆.ne') (by rw [one_mul];exact Int.emod_lt_of_pos _ h₆)
    (by omega)

private theorem ecUnit {D q b a : ℤ} {n : ℕ} {T : Finset ℤ} (h : ecData D n q b T)
    (ha : a ∈ ecStep D T) : ∃ w : ZMod n, a*w=1 := by
  obtain ⟨_,_,_,_,_,_,_,_,hn⟩ := h
  rcases Finset.mem_insert.mp ha with rfl|ha'
  · exact ⟨1,by simp⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨u,hu⟩ := ecDivLift (hn j hj) (show j ≡ j*1 [ZMOD ecA D j] by rw [mul_one])
  refine ⟨u,?_⟩
  rw [← Int.cast_mul,hu]
  simp

private def ecCoord {n : ℕ} (v w x : ZMod n) : ℤ := ↑((x-v)*w).val

private theorem ecCoordBounds {n : ℕ} [NeZero n] {v w x a : ZMod n} (hw : a*w=1)
    (hx : x ≠ v) : 0 < ecCoord v w x ∧ ecCoord v w x < n := by
  have h : (x-v)*w ≠ 0 := by
    intro h
    have h' := congrArg (fun t => t*a) h
    simp only [mul_assoc,mul_comm w a,hw,mul_one,zero_mul] at h'
    exact hx (sub_eq_zero.mp h')
  unfold ecCoord
  have h₁ := ((ZMod.val_eq_zero _).not.mpr h)
  have h₂ := ZMod.val_lt ((x-v)*w)
  omega

private theorem ecCoordId {n : ℕ} [NeZero n] {v w x a : ZMod n} (hw : a*w=1) :
    x = v+(ecCoord v w x : ZMod n)*a := by
  unfold ecCoord
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,mul_assoc,mul_comm w a,hw,mul_one,add_sub_cancel]

private theorem ecCoordMove {n : ℕ} [NeZero n] {v w x y a : ZMod n} (hw : a*w=1)
    {u : ℤ} (he : y=x+u*a) :
    ecCoord v w y - ecCoord v w x ≡ u [ZMOD n] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  unfold ecCoord
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    ← sub_mul,sub_sub_sub_cancel_right,he,add_sub_cancel_left,mul_assoc,hw,mul_one]

private theorem ecMonoCase {n x y z : ℤ} (hn : n%3=1)
    (hx : 0 < x ∧ x < n) (hy : 0 < y ∧ y < n)
    (he : y-x ≡ z [ZMOD n]) (hz : 0 < z ∧ z < n) (hz' : z%3 ≠ 0)
    (hm : x%3 = y%3) : z%3=1 ∧ 0<n-x ∧ n-x < z := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp he
  have h : t=1 := by
    by_contra! h'
    rcases lt_or_gt_of_ne h' with h|h
    · by_cases h' : t=0
      · rw [h',mul_zero] at ht
        omega
      have h₁ := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (show 0 ≤ n by omega)
      rw [mul_neg_one] at h₁
      omega
    have h₁ := mul_le_mul_of_nonneg_left (show 2 ≤ t by omega) (show 0 ≤ n by omega)
    omega
  rw [h,mul_one] at ht
  omega

private def ecFour {n q : ℕ} (h : q ∣ n) (D : ℤ) (T : Finset ℤ) (I : ℕ → ℤ)
    (x y : ZMod n) : Prop :=
  (∃ s : ℤ, ecCore D n T s ∧ y=x+s) ∨
  (∃ i < q, ∃ v, ecMark h i v ∧ ∃ j k : ℕ, j<k ∧ k≤q ∧ (k-j)%3=1 ∧
    x=v+j*(I i : ZMod n) ∧ y=v+k*(I i : ZMod n))

private theorem ecCoreSize {D n q b s : ℤ} {T : Finset ℤ} (h : ecData D n q b T)
    (hs : ecCore D n T s) : 0<s ∧ s<n := by
  rcases hs with hs|hs
  · exact ⟨(ecStepSmall h hs).1,(ecStepSmall h hs).2.2⟩
  exact ⟨hs.1,hs.2.1⟩

private theorem ecSegment {n : ℕ} {a v x y : ZMod n} {j k : ℕ}
    (hx : x=v+↑j*a) (hy : y=v+↑k*a) : y=x+((k:ℤ)-j : ℤ)*a := by
  rw [hx,hy]
  push_cast
  ring

private theorem ecNoLoop {n q : ℕ} [NeZero n] {D b : ℤ} {T : Finset ℤ} {I : ℕ → ℤ}
    {h : q∣n} (hd : ecData D n q b T) (hi : ∀ i < q, I i ∈ ecStep D T)
    (x : ZMod n) : ¬ ecFour h D T I x x := by
  rintro (⟨s,hs,hs'⟩|⟨i,hi',v,_,j,k,hj,hk,_,hx,hy⟩)
  · have he : (s : ZMod n) = 0 := add_left_cancel (hs'.symm.trans (add_zero x).symm)
    have h₁ := ecCoreSize hd hs
    have h₂ := Int.le_of_dvd h₁.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
    omega
  obtain ⟨w,hw⟩ := ecUnit hd (hi i hi')
  have h₁ := (ecStepSmall hd (show 1 ∈ ecStep D T by simp [ecStep])).2.1
  rw [mul_one] at h₁
  have h₂ := ecWalkInj hw v (show q+1 ≤ n by omega)
    (show j ∈ (Finset.range (q+1) : Finset ℕ) from Finset.mem_range.mpr (by omega))
    (show k ∈ (Finset.range (q+1) : Finset ℕ) from Finset.mem_range.mpr (by omega))
    (hx.symm.trans hy)
  exact hj.ne h₂

private theorem ecForbidden {n q i : ℕ} [NeZero q] {h : q ∣ n} {v x a w : ZMod n}
    (hw : a*w=1) (hv : ecMark h i v) (hx : ecMark h i x)
    {t : ℤ} (ht : 0 < t ∧ t < q) (he : v = x + (t : ZMod n)*a) : False := by
  let f := ZMod.castHom h (ZMod q)
  have h₁ : f v = f x := hv.trans hx.symm
  rw [he,map_add,map_mul,map_intCast] at h₁
  have h₂ : (t : ZMod q) * f a = 0 := add_left_cancel (h₁.trans (add_zero _).symm)
  have h₃ := congrArg (fun u => u*f w) h₂
  simp only [mul_assoc,← map_mul,hw,map_one,mul_one,zero_mul] at h₃
  have h₄ := Int.le_of_dvd ht.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₃)
  omega

private theorem ecBadSlope {n : ℕ} [NeZero n] {v w x y : ZMod n} {a s t : ℤ}
    (hw : (a : ZMod n)*w=1) (hn : (n:ℤ)%3=1)
    (hx : x ≠ v) (hy : y ≠ v)
    (hm : ecCoord v w x%3 = ecCoord v w y%3)
    (hs : ecSlope n a s t) {k : ℤ} (hk : 0<k ∧ k≤t) (hk' : k%3=1)
    (he : y=x+(k : ZMod n)*s) : False := by
  obtain ⟨u,hu,hu',hu₃,he'⟩ := hs
  have h₁ : (s : ZMod n) = ↑u*a := by
    rw [mul_comm,← Int.cast_mul]
    exact ((ZMod.intCast_eq_intCast_iff _ _ _).mpr he').symm
  have h₂ : y=x+↑(k*u)*a := by rw [he,h₁,Int.cast_mul,mul_assoc]
  have h₃ : 0<k*u ∧ k*u<n :=
    ⟨mul_pos hk.1 hu,(mul_le_mul_of_nonneg_right hk.2 hu.le).trans_lt hu'⟩
  have h₄ : (k*u)%3=2 := ((show k ≡ 1 [ZMOD 3] from hk').mul
    (show u ≡ 2 [ZMOD 3] from hu₃)).eq
  have h₅ := ecMonoCase hn (ecCoordBounds hw hx) (ecCoordBounds hw hy)
    (ecCoordMove hw h₂) h₃ (by omega) hm
  omega

private theorem ecBadSame {n q i j k : ℕ} [NeZero q] [NeZero n]
    {v u x y w a : ZMod n} {h : q ∣ n}
    (hw : a*w=1) (hn : (n:ℤ)%3=1) (hqn : q < n)
    (hx : x ≠ v) (hy : y ≠ v)
    (hm : ecCoord v w x%3 = ecCoord v w y%3)
    (hv : ecMark h i v) (hu : ecMark h i u)
    (hj : j<k) (hk : k≤q) (he : (k-j)%3=1)
    (hx' : x=u+↑j*a) (hy' : y=u+↑k*a) : False := by
  have h₁ := ecMonoCase hn (ecCoordBounds hw hx) (ecCoordBounds hw hy)
    (ecCoordMove hw (ecSegment hx' hy')) (by omega) (by omega) hm
  refine ecForbidden hw hv hu (t:=(n:ℤ)-ecCoord v w x+j) (by omega) ?_
  have h₂ := hx'.symm.trans (ecCoordId (v:=v) (x:=x) hw)
  rw [Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self]
  linear_combination -h₂

private theorem ecPuncture {n q : ℕ} [NeZero q] [NeZero n] {D b : ℤ}
    {T : Finset ℤ} {I : ℕ → ℤ} {h : q∣n}
    (hd : ecData D n q b T) (hi : ∀ i < q, I i ∈ ecStep D T)
    (hj : Set.InjOn I (Finset.range q)) : ecHole (ecFour h D T I) 3 := by
  intro v
  let i := ((ZMod.castHom h (ZMod q)) v).val
  have hv : ecMark h i v := (ZMod.natCast_zmod_val _).symm
  have hi' : i < q := ZMod.val_lt _
  obtain ⟨w,hw⟩ := ecUnit hd (hi i hi')
  let c : ZMod n → Fin 3 := fun x => ⟨(ecCoord v w x%3).toNat,by omega⟩
  refine ⟨c,?_⟩
  intro x y hx hy he hm'
  have hm : ecCoord v w x%3 = ecCoord v w y%3 := by
    have hm := congrArg Fin.val hm'
    change (ecCoord v w x%3).toNat = (ecCoord v w y%3).toNat at hm
    omega
  have hq := hd.2.2.1
  have hn := hd.2.2.2.2.2.2.1
  have h₁ := (ecStepSmall hd (show 1 ∈ ecStep D T by simp [ecStep])).2.1
  rw [mul_one] at h₁
  rcases he with ⟨s,hs,he⟩|⟨l,hl,u,hu,j,k,hj',hk,hh,hx',hy'⟩
  · rcases hs with hs|⟨hs,hs',hg⟩
    · by_cases h' : I i = s
      · subst s
        have he' : y=x+(↑(1:ℤ):ZMod n)*I i := by simpa
        have h₂ := ecMonoCase hn (ecCoordBounds hw hx) (ecCoordBounds hw hy)
          (ecCoordMove hw he') (by omega) (by decide) hm
        omega
      exact ecBadSlope hw hn hx hy hm (ecStepSlope hd (hi i hi') hs h')
        (k:=1) (by omega) (by decide) (by simpa)
    exact ecBadSlope hw hn hx hy hm (ecGenericSlope hd (hi i hi') hs hs' hg)
      (k:=1) (by decide) (by decide) (by simpa)
  by_cases h' : i=l
  · subst l
    exact ecBadSame hw hn (by omega) hx hy hm hv hu hj' hk hh hx' hy'
  have hn' : I i ≠ I l := fun h₀ => h' (hj (Finset.mem_range.mpr hi') (Finset.mem_range.mpr hl) h₀)
  exact ecBadSlope hw hn hx hy hm (ecStepSlope hd (hi i hi') (hi l hl) hn')
    (k:=(k:ℤ)-j) (by omega) (by omega) (ecSegment hx' hy')

/- Represent every core direction by three proper generic steps. -/
private theorem ecPeriod {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    {x y : ℤ} :
    x ≡ y [ZMOD ecL D T] ↔ x%3=y%3 ∧
      ∀ j ∈ T, j*x % ecA D j = j*y % ecA D j := by
  unfold ecL
  constructor
  · intro h
    exact ⟨(h.of_dvd (dvd_mul_right _ _)).eq,fun j hj =>
      ((h.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _)).mul_left j).eq⟩
  rintro ⟨h₀,h⟩
  apply Int.modEq_iff_dvd.mpr
  have h₁ : IsCoprime 3 (∏ j ∈ T, ecA D j) := IsCoprime.prod_right fun j hj =>
    (ecCoprimeA hD (hT.1 j hj)).1.of_isCoprime_of_dvd_left (by decide : (3:ℤ) ∣ 6)
  refine h₁.mul_dvd (Int.modEq_iff_dvd.mp h₀) (Finset.prod_dvd_of_coprime ?_ ?_)
  · exact fun _ hi _ hj hij => ecTwoCoprime hD hT hi hj hij
  intro j hj
  apply (ecCoprimeA hD (hT.1 j hj)).2.2.2.symm.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact Int.modEq_iff_dvd.mp (h j hj)

private theorem ecMesh {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    (E : ℤ → ℤ) :
    ∃ x : ℤ, x%3=2 ∧ ∀ j ∈ T, j*x ≡ E j [ZMOD ecA D j] := by
  have ht := fun j hj => ecCoprimeA hD (hT.1 j hj)
  obtain ⟨x,hx,hx'⟩ := ecGrid (s:=ecA D) (m:=3) (c:=fun j => j)
    (fun j hj => (ht j hj).1.of_isCoprime_of_dvd_left (by decide : (3:ℤ)∣6))
    (fun j hj => (ht j hj).2.2.2)
    (fun _ hi _ hj hij => ecTwoCoprime hD hT hi hj hij) 2 E
  exact ⟨x,hx.eq,hx'⟩

private theorem ecGridPoint {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    {E : ℤ → ℤ}
    (he : ∀ j ∈ T, 0 ≤ E j ∧ E j < ecA D j ∧ E j%3=2) :
    ∃ x : ℤ, ecGeneric D T x ∧ ∀ j ∈ T, j*x % ecA D j = E j := by
  obtain ⟨x,hx,hx'⟩ := ecMesh hD hT E
  have h : ∀ j ∈ T, j*x % ecA D j = E j := fun j hj =>
    (hx' j hj).eq.trans (Int.emod_eq_of_lt (he j hj).1 (he j hj).2.1)
  exact ⟨x,⟨hx,fun j hj => by rw [h j hj];exact (he j hj).2.2⟩,h⟩

private theorem ecGenericPeriod {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    {x y : ℤ} (h : x ≡ y [ZMOD ecL D T]) (hx : ecGeneric D T x) :
    ecGeneric D T y := by
  obtain ⟨h₁,h₂⟩ := (ecPeriod hD hT).mp h
  exact ⟨h₁.symm.trans hx.1,fun j hj => by rw [← h₂ j hj];exact hx.2 j hj⟩

private theorem ecGenericExists {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T) :
    ∃ x : ℤ, ecGeneric D T x := by
  have h : ∀ j ∈ T, 0 ≤ (2:ℤ) ∧ 2 < ecA D j ∧ (2:ℤ)%3=2 := by
    intro j hj
    have h := ecSmall hD hT hj
    omega
  obtain ⟨x,hx,_⟩ := ecGridPoint (E:=fun _ => 2) hD hT h
  exact ⟨x,hx⟩

private theorem ecCoreResidues {D n q b s : ℤ} {T : Finset ℤ} (h : ecData D n q b T)
    (hs : ecCore D n T s) (h₁ : s ≠ 1) :
    s%3=2 ∧ ∀ j ∈ T, j*s%ecA D j = 0 ∨ (j*s%ecA D j)%3=2 := by
  rcases hs with hs|hs
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hs).resolve_left h₁)
    have h₂ := ecModA h.1 (h.2.1.1 i hi)
    refine ⟨by omega,?_⟩
    intro j hj
    by_cases h' : i=j
    · subst i
      exact .inl (Int.emod_eq_zero_of_dvd (dvd_mul_left _ _))
    obtain ⟨e,he,he₁,he₂,he₃⟩ := ecSmallResidue h hi hj h'
    have h₃ := ecSmall h.1 h.2.1 hj
    rw [← he₃.eq,Int.emod_eq_of_lt he.le (by omega)]
    exact .inr he₂
  exact ⟨hs.2.2.1,fun j hj => .inr (hs.2.2.2 j hj)⟩

private theorem ecWeight {D n q b s : ℤ} {T : Finset ℤ} (h : ecData D n q b T)
    (hs : ecCore D n T s) :
    ∃ W : ℤ, n<W ∧ W≤2*n+1 ∧ W%3=0 ∧ W ≡ s [ZMOD n] ∧
      ∀ j ∈ T, (j*W%ecA D j)%3=1 := by
  have h₀ := ecCoreSize h hs
  have hn := h.2.2.2.2.2.2.1
  have hz := h.2.2.2.2.2.2.2.2
  by_cases h₁ : s=1
  · subst s
    refine ⟨2*n+1,by omega,le_rfl,by omega,Int.modEq_iff_dvd.mpr ⟨-2,by ring⟩,?_⟩
    intro j hj
    have h₂ : j*(2*n+1) ≡ j-2 [ZMOD ecA D j] := by
      rw [show j*(2*n+1)=2*(j*n)+j by ring]
      convert ((hz j hj).mul_left 2).add_right j using 1
      ring
    have h₃ := ecSmall h.1 h.2.1 hj
    have h₄ := (h.2.1.1 j hj).2.1
    rw [h₂.eq,Int.emod_eq_of_lt (show 0 ≤ j-2 by omega) (by omega)]
    omega
  obtain ⟨h₂,h₃⟩ := ecCoreResidues h hs h₁
  refine ⟨s+n,by omega,by omega,by omega,Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩,?_⟩
  intro j hj
  let A := ecA D j
  let e := j*s%A
  have h₄ : j*(s+n) ≡ e-1 [ZMOD A] := by
    rw [mul_add,sub_eq_add_neg]
    exact (Int.mod_modEq _ _).symm.add (hz j hj)
  have h₅ := ecSmall h.1 h.2.1 hj
  have ha : 2 < A := by unfold A;omega
  have ha' : A%6=5 := ecModA h.1 (h.2.1.1 j hj)
  have he₀ : 0 ≤ e := Int.emod_nonneg _ (by omega : A ≠ 0)
  have he₁ : e < A := Int.emod_lt_of_pos _ (by omega : 0 < A)
  change (j*(s+n)%A)%3=1
  rcases (show e=0 ∨ e%3=2 from h₃ j hj) with h'|h'
  · have h₆ : e-1 ≡ A-1 [ZMOD A] := Int.modEq_iff_dvd.mpr ⟨1,by omega⟩
    rw [(h₄.trans h₆).eq,Int.emod_eq_of_lt (show 0 ≤ A-1 by omega) (by omega)]
    omega
  rw [h₄.eq,Int.emod_eq_of_lt (show 0 ≤ e-1 by omega) (by omega)]
  omega

private theorem ecSplitResidue {A m : ℤ} (ha : 100 ≤ A) (ha' : A%3=2)
    (hm : (m%A)%3=1) :
    ∃ e : ℤ, 0≤e ∧ e<A ∧ e%3=2 ∧ ((m-2*e)%A)%3=2 := by
  let M := A+m%A
  let e := 3*(M/9)+2
  have h₁ := Int.emod_nonneg m (show A ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos m (show 0<A by omega)
  have h₃ : A ≤ M ∧ M < 2*A ∧ M%3=0 := by unfold M;omega
  have h₄ : 0 ≤ e ∧ e < A ∧ e%3=2 ∧ 0 ≤ M-2*e ∧ M-2*e<A := by unfold e;omega
  have h₅ : M ≡ m [ZMOD A] := by
    unfold M
    rw [Int.modulus_add_modEq_iff]
    exact Int.mod_modEq _ _
  refine ⟨e,h₄.1,h₄.2.1,h₄.2.2.1,?_⟩
  rw [← (h₅.sub_right (2*e)).eq,Int.emod_eq_of_lt h₄.2.2.2.1 h₄.2.2.2.2]
  omega

private theorem ecOffset {D W : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    (hw : W%3=0) (hw' : ∀ j ∈ T, (j*W%ecA D j)%3=1) :
    ∃ x : ℤ, ecGeneric D T x ∧ ecGeneric D T (W-2*x) := by
  have h₁ : ∀ j ∈ T, ∃ e : ℤ, 0 ≤ e ∧ e<ecA D j ∧ e%3=2 ∧
      ((j*W-2*e)%ecA D j)%3=2 := by
    intro j hj
    have h := ecSmall hD hT hj
    have h' := ecModA hD (hT.1 j hj)
    exact ecSplitResidue (by omega) (by omega) (hw' j hj)
  choose! E hE using h₁
  obtain ⟨x,hx,hx'⟩ := ecGridPoint (E:=E) hD hT
    (fun j hj => ⟨(hE j hj).1,(hE j hj).2.1,(hE j hj).2.2.1⟩)
  refine ⟨x,hx,by have h := hx.1;omega,?_⟩
  intro j hj
  have h₂ : j*x ≡ E j [ZMOD ecA D j] :=
    (Int.mod_modEq _ _).symm.trans (by rw [hx' j hj])
  rw [mul_sub,mul_left_comm j 2,((h₂.mul_left 2).sub_left (j*W)).eq]
  exact (hE j hj).2.2.2

private theorem ecAvoid {V : Type} [DecidableEq V] {b : ℕ} (E : Finset V) (hE : E.card ≤ b)
    (x y : ℕ → V) (hx : Set.InjOn x (Finset.range (2*b+1)))
    (hy : Set.InjOn y (Finset.range (2*b+1))) :
    ∃ i < 2*b+1, x i ∉ E ∧ y i ∉ E := by
  let R := Finset.range (2*b+1)
  let F := fun f : ℕ → V => R.filter (fun i => f i ∈ E)
  have h : ∀ f, Set.InjOn f (R:Set ℕ) → (F f).card ≤ b := by
    intro f hf
    have hi := hf.mono (Finset.coe_subset.mpr (show F f ⊆ R from Finset.filter_subset _ _))
    rw [← Finset.card_image_of_injOn hi]
    have hs : (F f).image f ⊆ E := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hs).trans hE
  have h' : (F x ∪ F y).card < R.card := by
    unfold R
    rw [Finset.card_range]
    refine (Finset.card_union_le _ _).trans_lt ?_
    have h₁ := h x hx
    have h₂ := h y hy
    omega
  obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card h'
  exact ⟨i,Finset.mem_range.mp hi,
    fun h => hi' (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hi,h⟩))),
    fun h => hi' (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hi,h⟩)))⟩

private theorem ecCastInjective {n : ℕ} [NeZero n] {x y : ℤ}
    (hx : 0<x ∧ x<n) (hy : 0<y ∧ y<n) (he : (x : ZMod n) = y) :
    x = y := by
  have h := (ZMod.intCast_eq_intCast_iff' _ _ _).mp he
  rwa [Int.emod_eq_of_lt hx.1.le hx.2,Int.emod_eq_of_lt hy.1.le hy.2] at h

private theorem ecMany {n b : ℕ} [NeZero n] {L W : ℤ}
    (hL : 3 ≤ L) (hn : 1000*((b:ℤ)+1)*L^2 ≤ n)
    (hw : (n:ℤ)<W ∧ W≤2*n+1)
    (E : Finset (ZMod n)) (hE : E.card ≤ b) (u : ℤ) :
    ∃ x : ℤ, x ≡ u [ZMOD L] ∧ 0<x ∧ x<n ∧ 0<W-2*x ∧ W-2*x<n ∧
      (x : ZMod n) ∉ E ∧ (↑(W-2*x) : ZMod n) ∉ E := by
  have h₀ : 0 < L := by omega
  obtain ⟨t,ht,ht',hu⟩ := ecShift h₀ u (W/3)
  let f := fun i : ℕ => t + (i:ℤ)*L
  let g := fun i : ℕ => W-2*f i
  have h₁ : 1000*((b:ℤ)+1)*L ≤ n := (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (show 1 ≤ L by omega) (show 2 ≠ 0 by decide)) (by positivity)).trans hn
  rw [show 1000*((b:ℤ)+1)*L = 1000*(↑b*L) + 1000*L by ring] at h₁
  have h₂ : ∀ i ∈ Finset.range (2*b+1), (0<f i ∧ f i<n) ∧ (0<g i ∧ g i<n) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have h' := mul_le_mul_of_nonneg_right (show (i:ℤ)≤2*b by omega) h₀.le
    rw [mul_assoc] at h'
    have h'' : 0 ≤ (i:ℤ)*L := by positivity
    unfold g f
    omega
  have h₃ : Function.Injective f := by
    intro i j h
    unfold f at h
    have he := mul_right_cancel₀ h₀.ne' (add_left_cancel h)
    omega
  obtain ⟨i,hi,hx,hy⟩ := ecAvoid E hE (fun i => (f i : ZMod n)) (fun i => (g i : ZMod n))
    (fun i hi j hj he => h₃ (ecCastInjective (h₂ i hi).1 (h₂ j hj).1 he))
    (fun i hi j hj he => h₃ (by
      have hh := ecCastInjective (h₂ i hi).2 (h₂ j hj).2 he
      unfold g at hh
      omega))
  obtain ⟨⟨h₄,h₅⟩,h₆,h₇⟩ := h₂ i (Finset.mem_range.mpr hi)
  refine ⟨f i,?_,h₄,h₅,h₆,h₇,hx,hy⟩
  exact (show f i ≡ t [ZMOD L] from Int.modEq_iff_dvd.mpr ⟨-(i:ℤ),by unfold f;ring⟩).trans hu

private theorem ecReach {n b : ℕ} [NeZero n] {D q s : ℤ} {T : Finset ℤ}
    (h : ecData D n q b T) (hs : ecCore D n T s)
    (E : Finset (ZMod n)) (hE : E.card ≤ b)
    {c : ZMod n → ℤ}
    (hg : ∀ x : ℤ, ecCore D n T x → (x : ZMod n) ∉ E → ecNice c x) :
    ∃ x y : ZMod n, ecNice c x ∧ ecNice c y ∧ (s : ZMod n) = x+x+y := by
  obtain ⟨W,hw,hw',hw₃,he,ha⟩ := ecWeight h hs
  obtain ⟨u,hu,hu'⟩ := ecOffset h.1 h.2.1 hw₃ ha
  have h₁ := ecSize h
  obtain ⟨x,hx,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    ecMany h₁.1 h₁.2.2.1 ⟨hw,hw'⟩ E hE u
  refine ⟨x,(↑(W-2*x):ZMod n),hg x (.inr ⟨h₂,h₃,ecGenericPeriod h.1 h.2.1 hx.symm hu⟩) h₆,
    hg (W-2*x) (.inr ⟨h₄,h₅,ecGenericPeriod h.1 h.2.1 ((hx.symm.mul_left 2).sub_left W) hu'⟩)
      h₇,?_⟩
  rw [← (ZMod.intCast_eq_intCast_iff _ _ _).mpr he]
  push_cast
  ring

private theorem ecBaseNice {n b q : ℕ} [NeZero n] {D : ℤ} {T : Finset ℤ} {I : ℕ → ℤ}
    (h : ecData D n q b T) (hqb : 12*b+3 ≤ q)
    (hi : ∀ i < q, I i ∈ ecStep D T)
    (hj : Set.InjOn I (Finset.range q))
    (E : Finset (ZMod n)) (hE : E.card ≤ b)
    {c : ZMod n → ℤ}
    (hg : ∀ x : ℤ, ecCore D n T x → (x : ZMod n) ∉ E → ecNice c x) :
    ∃ (a w : ZMod n), ecNice c a ∧ a*w=1 := by
  have hinj : Set.InjOn (fun i => (I i : ZMod n)) (Finset.range (2*b+1)) := by
    intro i hi' j hj' he
    have h₁ : i<q := by have h := Finset.mem_range.mp hi';omega
    have h₂ : j<q := by have h := Finset.mem_range.mp hj';omega
    exact hj (Finset.mem_range.mpr h₁) (Finset.mem_range.mpr h₂)
      (ecCastInjective (ecCoreSize h (.inl (hi i h₁))) (ecCoreSize h (.inl (hi j h₂))) he)
  obtain ⟨i,hi',hx,_⟩ := ecAvoid E hE _ _ hinj hinj
  have h₁ := hi i (by omega)
  obtain ⟨w,hw⟩ := ecUnit h h₁
  exact ⟨_,w,hg (I i) (.inl h₁) hx,hw⟩

/- Necessary phase inequalities for a coloring with few bad arcs. -/
private def ecForce (D n b K : ℤ) (T : Finset ℤ) : Prop :=
  (∀ s : ℤ, 0<s → s<n → ecGeneric D T s →
      n-b ≤ 3*(K*s%n) ∧ 3*(K*s%n) ≤ 2*n+b) ∧
  (∀ s ∈ ecStep D T, n ≤ 3*(K*s%n) ∧ 3*(K*s%n) ≤ 2*n)

private theorem ecColorPhase {n b q : ℕ} [NeZero n] {D : ℤ} {T : Finset ℤ} {I : ℕ → ℤ} {h : q∣n}
    (hd : ecData D n q b T) (hqb : 12*b+3 ≤ q)
    (hi : ∀ i < q, I i ∈ ecStep D T)
    (hj : Set.InjOn I (Finset.range q))
    (hk : ∀ s ∈ ecStep D T, ∃ i < q, I i=s)
    (c : ZMod n → ℤ) (E : Finset (ZMod n × ZMod n)) (hE : E.card ≤ b)
    (he : ∀ x y, ecFour h D T I x y → (c y-c x)%3=0 → (x,y) ∈ E) :
    ∃ K : ℤ, ecForce D n b K T := by
  let F := E.image (fun p => p.2-p.1)
  have hF : F.card ≤ b := Finset.card_image_le.trans hE
  have hg : ∀ s : ℤ, ecCore D n T s → (s : ZMod n) ∉ F → ecNice c s := by
    intro s hs hf v hm
    exact hf (Finset.mem_image.mpr ⟨_,he v _ (.inl ⟨s,hs,rfl⟩) hm,by simp⟩)
  obtain ⟨a,w,ha,hw⟩ := ecBaseNice hd hqb hi hj F hF hg
  obtain ⟨K,hK⟩ := ecChar ha hw
  have hm := ecSize hd
  refine ⟨K,?_,?_⟩
  · intro s hs hs' hg'
    have hs₀ : ecCore D n T s := .inr ⟨hs,hs',hg'⟩
    obtain ⟨f,k,hf,hf'⟩ := hK s (ecReach hd hs₀ F hF hg)
    have ht := ecCost hf E hE (fun v => he v _ (.inl ⟨s,hs₀,rfl⟩))
    rw [mul_assoc 6 K s] at hf'
    exact ecMiddle (Int.natCast_nonneg b) (by omega) hf' ht
  intro s hs
  obtain ⟨i,hi',rfl⟩ := hk s hs
  obtain ⟨u,hu⟩ := ecUnit hd hs
  obtain ⟨f,k,hf,hf'⟩ := hK (I i) (ecReach hd (.inl hs) F hF hg)
  have h₁ := (ecStepSmall hd (show 1 ∈ ecStep D T by simp [ecStep])).2.1
  rw [mul_one] at h₁
  have ht := ecFullGap (i:=i) h (by omega) hqb hu hf E hE
    (fun v hv j k hj hk he' => he _ _ (.inr ⟨i,hi',v,hv,j,k,hj,hk,he',rfl,rfl⟩))
  rw [mul_assoc 6 K (I i)] at hf'
  have h₂ := ecMiddle (b:=0) (by decide) (by omega) hf' (by simpa using ht)
  simpa only [sub_zero,mul_zero,add_zero] using h₂

private theorem ecReject {n b q : ℕ} [NeZero n] {D : ℤ} {T : Finset ℤ} {I : ℕ → ℤ} {h : q∣n}
    (hd : ecData D n q b T) (hqb : 12*b+3 ≤ q)
    (hi : ∀ i < q, I i ∈ ecStep D T)
    (hj : Set.InjOn I (Finset.range q))
    (hk : ∀ s ∈ ecStep D T, ∃ i < q, I i=s)
    (hn : ∀ K, ¬ ecForce D n b K T) :
    ecHard (ecFour h D T I) 3 b := by
  intro c E hE he
  obtain ⟨K,hK⟩ := ecColorPhase (h:=h) hd hqb hi hj hk (fun x => (c x).val) E hE
    (fun x y hxy h' => he x y hxy (Fin.ext (by omega)))
  exact hn K hK

/- Compress long progressions to one finite residue grid. -/
private theorem ecShortEqual {n x y : ℤ}
    (h : x ≡ y [ZMOD n]) (h₁ : x-y < n) (h₂ : y-x < n) : x=y := by
  rcases lt_trichotomy x y with h'|h'|h'
  · exact (h₂.not_ge (Int.le_of_dvd (sub_pos.mpr h') (Int.modEq_iff_dvd.mp h))).elim
  · exact h'
  exact (h₁.not_ge (Int.le_of_dvd (sub_pos.mpr h') (Int.modEq_iff_dvd.mp h.symm))).elim

private theorem ecLine {n b m d : ℤ} (g : ℤ → ℤ)
    (h : 4*b<n) (hm : 1 ≤ m)
    (hb : ∀ i, 0 ≤ i → i ≤ m → n-b ≤ 3*g i ∧ 3*g i ≤ 2*n+b)
    (hd : ∀ i, g (i+1)-g i ≡ d [ZMOD n]) :
    ∃ δ : ℤ, δ ≡ d [ZMOD n] ∧ 3*m*|δ| ≤ n+2*b := by
  let δ := g 1-g 0
  have hz : δ ≡ d [ZMOD n] := by simpa [δ] using hd 0
  have h₀ := hb 0 (by decide) (by omega)
  have h₁ := hb 1 (by decide) hm
  have hs : ∀ i : ℕ, (i:ℤ) ≤ m → g i = g 0 + i*δ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h₂ := hb i (by omega) (by omega)
      have h₃ := hb (i+1) (by omega) (by omega)
      have h₄ := ecShortEqual ((hd i).trans hz.symm) (by unfold δ;omega) (by unfold δ;omega)
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,←ih (by omega)]
      omega
  have hv : g m = g 0 + m*δ := by simpa [Int.toNat_of_nonneg (show 0 ≤ m by omega)] using hs m.toNat (by omega)
  have hw := hb m (by omega) le_rfl
  refine ⟨δ,hz,?_⟩
  rw [mul_assoc]
  rcases le_total 0 δ with h'|h'
  · rw [abs_of_nonneg h']
    omega
  rw [abs_of_nonpos h',mul_neg]
  omega

private theorem ecPhaseLine {n b m p x u : ℤ}
    (h : 4*b<n) (hm : 1 ≤ m)
    (hb : ∀ i, 0 ≤ i → i ≤ m →
      n-b ≤ 3*(p*(x+i*u)%n) ∧ 3*(p*(x+i*u)%n) ≤ 2*n+b) :
    ∃ δ : ℤ, δ ≡ p*u [ZMOD n] ∧ 3*m*|δ| ≤ n+2*b := by
  refine ecLine (fun i => p*(x+i*u)%n) h hm hb (fun i => ?_)
  have h₁ := Int.mod_modEq (p*(x+(i+1)*u)) n
  have h₂ := Int.mod_modEq (p*(x+i*u)) n
  exact (h₁.sub h₂).trans (by rw [show p*(x+(i+1)*u)-p*(x+i*u)=p*u by ring])

private theorem ecRoom {n b L : ℤ} (hb : 0 ≤ b) (hL : 3 ≤ L) (hs : 1000*(b+1)*L^2 ≤ n) :
    10*L+10*b < n ∧ 3*L^2+b*L < n := by
  have h₁ : L ≤ L^2 := le_self_pow₀ (by omega) (by decide)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hb
  have h₃ := le_mul_of_one_le_right hb (show 1 ≤ L by omega)
  rw [show 1000*(b+1)*L^2=1000*(b*L^2)+1000*L^2 by ring] at hs
  omega

private theorem ecWidth {n b L : ℤ} (hb : 0 ≤ b) (hL : 3 ≤ L) (hs : 10*L+10*b < n)
    {K x : ℤ} (hx : 0 < x ∧ x ≤ L)
    (hi : ∀ i : ℤ, 0 < i → i < n → i ≡ x [ZMOD L] →
      n-b ≤ 3*(K*i%n) ∧ 3*(K*i%n) ≤ 2*n+b) :
    ∃ B p : ℤ, K*L=p*n+B ∧ 2*|B| < L := by
  let m := (n-L-1)/L
  have hl : 0 < L := by omega
  have h₁ := Int.emod_nonneg (n-L-1) hl.ne'
  have h₂ := Int.emod_lt_of_pos (n-L-1) hl
  have h₃ : (n-L-1)%L + L*m = n-L-1 := Int.emod_add_mul_ediv _ _
  have h₄ : 1 ≤ m := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos hl.le (show m ≤ 0 by omega)
    omega
  have h₅ : ∀ j : ℤ, 0 ≤ j → j ≤ m → 0 < x+j*L ∧ x+j*L < n := by
    intro j hj hk
    have h := mul_le_mul_of_nonneg_right hk hl.le
    rw [mul_comm m L] at h
    have h' := mul_nonneg hj hl.le
    omega
  obtain ⟨B,hB,hB'⟩ := ecPhaseLine (p:=K) (x:=x) (u:=L) (n:=n) (b:=b) (m:=m)
    (by omega) h₄ (fun j hj hk => hi _ (h₅ j hj hk).1 (h₅ j hj hk).2
      (Int.modEq_iff_dvd.mpr ⟨-j,by ring⟩))
  obtain ⟨p,hp⟩ := Int.modEq_iff_add_fac.mp hB
  refine ⟨B,p,by rw [hp,mul_comm p n,add_comm],?_⟩
  by_contra! h
  have h₆ := mul_le_mul_of_nonneg_left h (show 0 ≤ m by omega)
  rw [mul_comm m L,mul_left_comm] at h₆
  rw [mul_assoc] at hB'
  omega

private theorem ecRound {n b L K p B s : ℤ}
    (hn : 0 < n) (hL : 3 ≤ L) (hs : 3*L^2+b*L < n)
    (he : K*L=p*n+B) (hB : 2*|B| < L)
    (hs' : 0 < s ∧ s ≤ L) (h : n-b ≤ 3*(K*s%n) ∧ 3*(K*s%n) ≤ 2*n+b) :
    L ≤ 3*(p*s%L) ∧ 3*(p*s%L) ≤ 2*L := by
  let t := p*s-L*(K*s/n)
  have ht : L*(K*s%n) = n*t+B*s := by
    unfold t
    linear_combination L*(Int.emod_add_mul_ediv (K*s) n) + s*he
  have h₁ : |B*s| ≤ L^2 := by
    rw [abs_mul,abs_of_pos hs'.1,sq]
    exact mul_le_mul (by have h' := abs_nonneg B;omega) hs'.2 hs'.1.le (by omega)
  rw [abs_le] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h.1 (show 0 ≤ L by omega)
  have h₃ := mul_le_mul_of_nonneg_right h.2 (show 0 ≤ L by omega)
  rw [sub_mul,mul_assoc 3,mul_comm (K*s%n) L,ht,mul_add] at h₂
  rw [add_mul,mul_assoc 2,mul_assoc 3,mul_comm (K*s%n) L,ht,mul_add] at h₃
  have h₄ : L ≤ 3*t := by
    by_contra! h'
    have hh := mul_le_mul_of_nonneg_left (show 3*t ≤ L-1 by omega) hn.le
    rw [mul_sub n L 1,mul_one,mul_left_comm n 3] at hh
    omega
  have h₅ : 3*t ≤ 2*L := by
    by_contra! h'
    have hh := mul_le_mul_of_nonneg_left (show 2*L+1 ≤ 3*t by omega) hn.le
    rw [mul_add,mul_one,mul_left_comm n 2,mul_left_comm n 3] at hh
    omega
  have h₆ : p*s ≡ t [ZMOD L] := Int.modEq_iff_dvd.mpr ⟨-(K*s/n),by unfold t;ring⟩
  rw [h₆.eq,Int.emod_eq_of_lt (show 0 ≤ t by omega) (by omega)]
  exact ⟨h₄,h₅⟩

private def ecBox (D p : ℤ) (T : Finset ℤ) : Prop :=
  ∀ s, ecGeneric D T s →
    ecL D T ≤ 3*(p*s%ecL D T) ∧ 3*(p*s%ecL D T) ≤ 2*ecL D T

private theorem ecReduce {D n q b K : ℤ} {T : Finset ℤ}
    (h : ecData D n q b T) (hf : ecForce D n b K T) :
    ∃ B p : ℤ, K*ecL D T=p*n+B ∧ 2*|B| < ecL D T ∧ ecBox D p T := by
  have h₁ := ecSize h
  obtain ⟨hD,hT,_,_,hb,_⟩ := h
  obtain ⟨h₂,h₃⟩ := ecRoom hb h₁.1 h₁.2.2.1
  obtain ⟨u,hu⟩ := ecGenericExists hD hT
  have hL := h₁.1
  have h₄ : 0 < ecL D T := by omega
  obtain ⟨x,hx,hx',he⟩ := ecShift h₄ u 1
  obtain ⟨B,p,hp,hB⟩ := ecWidth hb hL h₂ (K:=K) (x:=x) (by omega)
    (fun i hi hi' hh => hf.1 i hi hi' (ecGenericPeriod hD hT (hh.trans he).symm hu))
  refine ⟨B,p,hp,hB,?_⟩
  intro s hs
  obtain ⟨y,hy,hy',hy₀⟩ := ecShift h₄ s 1
  rw [← (hy₀.mul_left p).eq]
  exact ecRound (by omega) hL h₃ hp hB (by omega)
    (hf.1 y (by omega) (by omega) (ecGenericPeriod hD hT hy₀.symm hs))

/- Only one residue coordinate can have nonzero phase increment. -/
private def ecAxis (D : ℤ) (T : Finset ℤ) (j u : ℤ) : Prop :=
  u%3=0 ∧ ∀ k ∈ T, k*u ≡ (if k=j then 3 else 0) [ZMOD ecA D k]

private def ecBase (D : ℤ) (T : Finset ℤ) (x : ℤ) : Prop :=
  ecGeneric D T x ∧ ∀ j ∈ T, j*x % ecA D j = 2

private theorem ecAxes {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    (j : ℤ) : ∃ u, ecAxis D T j u := by
  have ht := fun j hj => ecCoprimeA hD (hT.1 j hj)
  obtain ⟨x,hx,hx'⟩ := ecGrid (s:=ecA D) (m:=3) (c:=fun j => j)
    (fun j hj => (ht j hj).1.of_isCoprime_of_dvd_left (by decide : (3:ℤ)∣6))
    (fun j hj => (ht j hj).2.2.2)
    (fun _ hi _ hj hij => ecTwoCoprime hD hT hi hj hij) 0 (fun k => if k=j then 3 else 0)
  exact ⟨x,hx.eq,hx'⟩

private theorem ecOrigin {D : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T) :
    ∃ x, ecBase D T x := by
  have h : ∀ j ∈ T, 0 ≤ (2:ℤ) ∧ 2 < ecA D j ∧ (2:ℤ)%3=2 := by
    intro j hj
    have h := ecSmall hD hT hj
    omega
  exact ecGridPoint (E:=fun _ => 2) hD hT h

private theorem ecTravel {D x u j t : ℤ} {T : Finset ℤ}
    (hx : ecGeneric D T x) (hx' : j*x % ecA D j = 2)
    (hu : ecAxis D T j u) (ht : 0 ≤ t) (ht' : t ≤ (ecA D j-5)/3) :
    ecGeneric D T (x+t*u) ∧
      ∀ k ∈ T, k ≠ j → k*(x+t*u)%ecA D k = k*x%ecA D k := by
  have h₁ : (x+t*u)%3=2 := by
    rw [((Int.ModEq.mul_left t (show u ≡ 0 [ZMOD 3] from hu.1)).add_left x).eq,
      mul_zero,add_zero]
    exact hx.1
  have h₂ : ∀ k ∈ T, k ≠ j → k*(x+t*u)%ecA D k = k*x%ecA D k := by
    intro k hk h'
    have h := hu.2 k hk
    rw [if_neg h'] at h
    rw [mul_add,mul_left_comm k t,((h.mul_left t).add_left _).eq,mul_zero,add_zero]
  refine ⟨⟨h₁,?_⟩,h₂⟩
  intro k hk
  by_cases h' : k=j
  · subst k
    have h₃ := hu.2 j hk
    rw [if_pos rfl] at h₃
    have h₄ : j*x ≡ 2 [ZMOD ecA D j] := (Int.mod_modEq _ _).symm.trans (by rw [hx'])
    rw [mul_add,mul_left_comm j t,(h₄.add (h₃.mul_left t)).eq,
      Int.emod_eq_of_lt (show 0 ≤ 2+t*3 by omega) (by omega)]
    omega
  rw [h₂ k hk h']
  exact hx.2 k hk

private def ecU (D : ℤ) (T : Finset ℤ) (j : ℤ) : ℤ := ∏ k ∈ T.erase j, ecA D k

private theorem ecSpan {D j : ℤ} {T : Finset ℤ} (hj : j ∈ T) :
    ecL D T = 3*ecU D T j*ecA D j := by
  unfold ecL ecU
  rw [← Finset.prod_erase_mul T (ecA D) hj,← mul_assoc]

private theorem ecDel {D j : ℤ} {T : Finset ℤ} (hT : ecFamily D T) : ecFamily D (T.erase j) := by
  exact ⟨fun i hi => hT.1 i (Finset.mem_erase.mp hi).2,
    fun i hi k hk => hT.2 i (Finset.mem_erase.mp hi).2 k (Finset.mem_erase.mp hk).2⟩

private theorem ecAxisDvd {D j u : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    (hu : ecAxis D T j u) : 3*ecU D T j ∣ u := by
  change ecL D (T.erase j) ∣ u
  refine Int.modEq_zero_iff_dvd.mp ((ecPeriod hD (ecDel hT)).mpr ⟨hu.1,?_⟩)
  intro k hk
  obtain ⟨hne,hk'⟩ := Finset.mem_erase.mp hk
  have h := hu.2 k hk'
  rw [if_neg hne] at h
  rw [mul_zero,h.eq]

private theorem ecAxisActive {D p j u δ : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    (hj : j ∈ T) (hn : ¬ ecA D j ∣ p) (hu : ecAxis D T j u)
    (he : δ ≡ p*u [ZMOD ecL D T]) : δ ≠ 0 := by
  intro h
  subst δ
  have h₁ : ecA D j ∣ ecL D T := by rw [ecSpan hj];exact dvd_mul_left _ _
  have h₂ := (he.of_dvd h₁).mul_left j
  rw [mul_zero,mul_left_comm] at h₂
  have h₃ := hu.2 j hj
  rw [if_pos rfl] at h₃
  have h₄ : IsCoprime (ecA D j) 3 := (ecCoprimeA hD (hT.1 j hj)).1.symm.of_isCoprime_of_dvd_right
    (by decide : (3:ℤ)∣6)
  exact hn (h₄.dvd_of_dvd_mul_right (Int.modEq_zero_iff_dvd.mp
    (h₂.trans (h₃.mul_left p)).symm))

private theorem ecTight {A M δ : ℤ} (hA : 100 ≤ A) (ha : A%3=2) (hM : 0<M)
    (hd : M ∣ δ) (hne : δ ≠ 0) (hb : 3*((A-5)/3)*|δ| ≤ M*A+2*0) :
    δ = M ∨ δ = -M := by
  have h₁ : M ∣ |δ| := by
    rcases le_total 0 δ with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact dvd_neg.mpr hd
  have h₂ : M ≤ |δ| := Int.le_of_dvd (abs_pos.mpr hne) h₁
  obtain ⟨k,hk⟩ := h₁
  have h₃ : |δ| < 2*M := by
    by_contra! h
    rw [show 3*((A-5)/3)=A-5 by omega,mul_zero,add_zero] at hb
    have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ A-5 by omega)
    have h₄ := mul_lt_mul_of_pos_right (show A < (A-5)*2 by omega) hM
    rw [mul_assoc,mul_comm A M] at h₄
    exact h₄.not_ge (h₃.trans hb)
  have h₄ : k=1 := by
    rcases lt_trichotomy k 1 with h|h|h
    · have hh := mul_nonpos_of_nonneg_of_nonpos hM.le (show k ≤ 0 by omega)
      omega
    · exact h
    have hh := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hM.le
    omega
  rw [h₄,mul_one] at hk
  rcases le_total 0 δ with h|h
  · rw [abs_of_nonneg h] at hk
    exact .inl hk
  rw [abs_of_nonpos h] at hk
  omega

private theorem ecTightAxis {D p j u : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    (hj : j ∈ T) (hn : ¬ ecA D j ∣ p) (hu : ecAxis D T j u)
    (hb : ecBox D p T) :
    ∃ δ : ℤ, δ ≡ p*u [ZMOD ecL D T] ∧ (δ = 3*ecU D T j ∨ δ = -(3*ecU D T j)) := by
  obtain ⟨x,hx⟩ := ecOrigin hD hT
  have h₀ : 0 < ecL D T := mul_pos (by decide) (ecProdPos hD hT)
  have h₁ := ecSmall hD hT hj
  have h₂ := ecModA hD (hT.1 j hj)
  obtain ⟨δ,he,hσ⟩ := ecPhaseLine (b:=0) (n:=ecL D T) (m:=(ecA D j-5)/3)
    (p:=p) (x:=x) (u:=u) (by omega) (by omega)
    (fun t ht ht' => by
      simpa using hb _ (ecTravel hx.1 (hx.2 j hj) hu ht ht').1)
  have h₃ : 0 < ecU D T j := ecProdPos hD (ecDel hT)
  have h₄ : 3*ecU D T j ∣ ecL D T := by rw [ecSpan hj];exact dvd_mul_right _ _
  have h₅ := (he.of_dvd h₄).trans ((dvd_mul_of_dvd_right (ecAxisDvd hD hT hu) p).modEq_zero_int)
  rw [ecSpan hj] at hσ
  exact ⟨δ,he,ecTight (by omega) (by omega) (by omega)
    (Int.modEq_zero_iff_dvd.mp h₅) (ecAxisActive hD hT hj hn hu he) hσ⟩

private theorem ecJumpMagnitude {A U δ : ℤ}
    (hA : 100 ≤ A) (ha : A%3=2) (hU : 0<U)
    (hd : δ = 3*U ∨ δ = -(3*U)) :
    3*U*A < 6*|((A-5)/3)*δ| ∧ 3*|((A-5)/3)*δ| ≤ 3*U*A := by
  have h₁ : |δ| = 3*U := by
    rcases hd with h|h
    · rw [h,abs_of_nonneg (by omega)]
    rw [h,abs_neg,abs_of_nonneg (by omega)]
  have h₂ := mul_lt_mul_of_pos_right (show 10 < A by omega) hU
  have h₃ : |((A-5)/3)*δ| = A*U-5*U := by
    rw [abs_mul,abs_of_pos (show 0 < (A-5)/3 by omega),h₁,← mul_assoc,
      show (A-5)/3*3=A-5 by omega,sub_mul]
  rw [h₃,mul_assoc,mul_comm U A]
  omega

private theorem ecJump {D p j : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    (hj : j ∈ T) (hn : ¬ ecA D j ∣ p) (hb : ecBox D p T) :
    ∃ v d : ℤ, ecL D T < 6*|d| ∧
      ∀ x, ecGeneric D T x → j*x%ecA D j = 2 →
        ecGeneric D T (x+v) ∧
        (∀ k ∈ T, k ≠ j → k*(x+v)%ecA D k = k*x%ecA D k) ∧
        p*(x+v)%ecL D T = p*x%ecL D T+d := by
  obtain ⟨u,hu⟩ := ecAxes hD hT j
  obtain ⟨δ,he,hδ⟩ := ecTightAxis hD hT hj hn hu hb
  let m := (ecA D j-5)/3
  have h₁ := ecSmall hD hT hj
  have h₂ := ecModA hD (hT.1 j hj)
  have h₃ : 0 < ecU D T j := ecProdPos hD (ecDel hT)
  have h₄ : ecL D T < 6*|m*δ| ∧ 3*|m*δ| ≤ ecL D T := by
    rw [ecSpan hj]
    exact ecJumpMagnitude (by omega) (by omega) h₃ hδ
  refine ⟨m*u,m*δ,h₄.1,?_⟩
  intro x hx hx'
  have ht := ecTravel hx hx' hu (t:=m) (by unfold m;omega) le_rfl
  refine ⟨ht.1,ht.2,?_⟩
  have h₅ := hb _ ht.1
  have h₆ := hb x hx
  have h₇ : 0 < ecL D T := mul_pos (by decide) (ecProdPos hD hT)
  have h₈ : p*(x+m*u)%ecL D T ≡ p*x%ecL D T + m*δ [ZMOD ecL D T] := by
    refine (Int.mod_modEq _ _).trans ?_
    rw [mul_add,mul_left_comm p m]
    exact ((Int.mod_modEq _ _).add (he.mul_left _)).symm
  have hh := le_abs_self (m*δ)
  have hh' := neg_le_abs (m*δ)
  exact ecShortEqual h₈ (by omega) (by omega)

private theorem ecUnique {D p i j : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j)
    (hn : ¬ ecA D j ∣ p) (hb : ecBox D p T) : ecA D i ∣ p := by
  by_contra h
  obtain ⟨x,hx⟩ := ecOrigin hD hT
  obtain ⟨u,d,hd,hu⟩ := ecJump hD hT hi h hb
  obtain ⟨v,e,he,hv⟩ := ecJump hD hT hj hn hb
  obtain ⟨h₁,h₂,h₃⟩ := hu x hx.1 (hx.2 i hi)
  obtain ⟨h₄,_,h₅⟩ := hv x hx.1 (hx.2 j hj)
  obtain ⟨h₆,_,h₇⟩ := hv (x+u) h₁ ((h₂ j hj hne.symm).trans (hx.2 j hj))
  have h₈ := hb _ h₁
  have h₉ := hb _ h₄
  have h₁₀ := hb _ h₆
  have h₁₁ := hb _ hx.1
  rcases abs_choice d with hd'|hd' <;> rcases abs_choice e with he'|he' <;> omega

/- Identify the remaining character and contradict its marked step. -/
private theorem ecShapeAux {A j U u v δ e : ℤ}
    (hA : IsCoprime A 3) (hU : 0 < U) (hu : j*u ≡ 3 [ZMOD A])
    (h : δ ≡ U*v*u [ZMOD 3*U*A]) (hd : δ = 3*U*e) :
    ∃ t : ℤ, v = j*e + A*t := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_add_fac.mp h
  rw [hd] at hc
  have h₁ : v*u = 3*e + A*(3*c) := by
    apply mul_left_cancel₀ hU.ne'
    linear_combination hc
  have h₂ : 3*e ≡ v*u [ZMOD A] := Int.modEq_iff_add_fac.mpr ⟨_,h₁⟩
  have h₃ := h₂.mul_left j
  rw [mul_left_comm j v,mul_left_comm j 3] at h₃
  have h₄ := h₃.trans (hu.mul_left v)
  rw [mul_comm v 3] at h₄
  have h₅ := Int.modEq_iff_dvd.mp h₄
  rw [← mul_sub] at h₅
  exact Int.modEq_iff_add_fac.mp (Int.modEq_iff_dvd.mpr (hA.dvd_of_dvd_mul_left h₅))

private theorem ecShape {D p j : ℤ} {T : Finset ℤ} (hD : ecReg D) (hT : ecFamily D T)
    (hj : j ∈ T) (hn : ¬ ecA D j ∣ p) (hb : ecBox D p T) :
    ∃ e t : ℤ, (e=1 ∨ e= -1) ∧ p = ecU D T j*(j*e+ecA D j*t) := by
  have h₁ : ecU D T j ∣ p := by
    unfold ecU
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · exact fun _ hi _ hk h => ecTwoCoprime hD (ecDel hT) hi hk h
    intro i hi
    obtain ⟨hij,hi'⟩ := Finset.mem_erase.mp hi
    exact ecUnique hD hT hi' hj hij hn hb
  obtain ⟨v,hv⟩ := h₁
  obtain ⟨u,hu⟩ := ecAxes hD hT j
  obtain ⟨δ,he,hδ⟩ := ecTightAxis hD hT hj hn hu hb
  rw [hv,ecSpan hj] at he
  have h₂ := hu.2 j hj
  rw [if_pos rfl] at h₂
  have h₃ : IsCoprime (ecA D j) 3 := (ecCoprimeA hD (hT.1 j hj)).1.symm.of_isCoprime_of_dvd_right
    (by decide : (3:ℤ)∣6)
  have h₄ : 0 < ecU D T j := ecProdPos hD (ecDel hT)
  have h₅ : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ δ=3*ecU D T j*e := by
    rcases hδ with h|h
    · exact ⟨1,.inl rfl,by rw [mul_one,h]⟩
    exact ⟨-1,.inr rfl,by rw [mul_neg_one,h]⟩
  obtain ⟨e,h₆,h₇⟩ := h₅
  obtain ⟨t,ht⟩ := ecShapeAux h₃ h₄ h₂ he h₇
  exact ⟨e,t,h₆,by rw [hv,ht]⟩

private theorem ecSignChoice {e t U P f k : ℤ}
    (he : e=1 ∨ e= -1) (hU : 0<U) (hP : 2*U<P)
    (hf : P≤f ∧ f≤2*P) (h : f=2*U*e+P*k)
    (hk : k ≡ 2*e+2*t [ZMOD 3]) : t ≡ e [ZMOD 3] := by
  have hp : 0<P := by omega
  have hl : -2*U ≤ 2*U*e ∧ 2*U*e ≤ 2*U := by
    rcases he with rfl|rfl
    · rw [mul_one];omega
    rw [mul_neg_one];omega
  have h₁ : 1≤k := by
    by_contra! h'
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hp.le (show k≤0 by omega)
    omega
  have h₂ : k≤2 := by
    by_contra! h'
    have h₂ := mul_le_mul_of_nonneg_left (show 3≤k by omega) hp.le
    omega
  unfold Int.ModEq at *
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;>
    rcases he with rfl|rfl <;> simp only [mul_one,mul_neg_one] at h <;> omega

private theorem ecSignPhase {p j A U e t x : ℤ}
    (hp : p=U*(j*e+A*t)) (he : e=1 ∨ e= -1)
    (hU : 0<U) (hA : 100≤A) (ha : A%3=2)
    (hj : j%3=0) (hx : x%3=2) (hm : j*x ≡ 2 [ZMOD A])
    (hf : 3*U*A ≤ 3*(p*x%(3*U*A)) ∧ 3*(p*x%(3*U*A)) ≤ 2*(3*U*A)) :
    t ≡ e [ZMOD 3] := by
  obtain ⟨l,hl⟩ := Int.modEq_iff_add_fac.mp hm.symm
  have h₁ : l ≡ 2 [ZMOD 3] := by
    have h := ((show j ≡ 0 [ZMOD 3] from hj).mul_right x).eq
    rw [hl,zero_mul] at h
    have h' := (((show A ≡ 2 [ZMOD 3] from ha).mul_right l).add_left 2).eq
    unfold Int.ModEq
    omega
  let z := p*x/(3*U*A)
  let k := l*e+t*x-3*z
  have h₂ : k ≡ 2*e+2*t [ZMOD 3] := by
    have h := (h₁.mul_right e).add ((show x ≡ 2 [ZMOD 3] from hx).mul_left t)
    rw [mul_comm t 2] at h
    unfold k
    rw [Int.sub_modulus_mul_modEq_iff]
    exact h
  have h₃ : 2*U < U*A := by rw [mul_comm 2];exact mul_lt_mul_of_pos_left (by omega) hU
  rw [mul_assoc 3 U A] at hf
  have h₄ : U*A ≤ p*x%(3*U*A) ∧ p*x%(3*U*A) ≤ 2*(U*A) := by
    rw [mul_assoc 3 U A]
    omega
  refine ecSignChoice he hU h₃ h₄ ?_ h₂
  have h₅ : p*x%(3*U*A) + 3*U*A*z = p*x := Int.emod_add_mul_ediv _ _
  unfold k
  linear_combination h₅ + x*hp + U*e*hl

private theorem ecSignResidue {p j A U e t n : ℤ}
    (hp : p=U*(j*e+A*t)) (ht : t ≡ e [ZMOD 3])
    (ha : A%3=2) (hj : j%3=0) (hn : n%3=1) (hm : j*n ≡ -1 [ZMOD A]) :
    p*n ≡ -(U*e) [ZMOD 3*U*A] := by
  obtain ⟨l,hl⟩ := Int.modEq_iff_add_fac.mp hm.symm
  have h₁ : l ≡ 2 [ZMOD 3] := by
    have h := ((show j ≡ 0 [ZMOD 3] from hj).mul_right n).eq
    rw [hl,zero_mul] at h
    have h' := (((show A ≡ 2 [ZMOD 3] from ha).mul_right l).add_left (-1)).eq
    unfold Int.ModEq
    omega
  have h₂ : 3 ∣ l*e+t*n := by
    have h := ((h₁.mul_right e).add (ht.mul (show n ≡ 1 [ZMOD 3] from hn))).eq
    rw [mul_one] at h
    exact Int.modEq_zero_iff_dvd.mp (by unfold Int.ModEq;omega)
  obtain ⟨k,hk⟩ := h₂
  exact Int.modEq_iff_dvd.mpr ⟨-k,by linear_combination -n*hp-U*e*hl-U*A*hk⟩

private theorem ecMatch {p j A U K B e t n : ℤ}
    (hp : p=U*(j*e+A*t)) (he : e=1 ∨ e= -1)
    (hU : 0<U) (hA : 100≤A)
    (hk : K*(3*U*A)=p*n+B) (hb : 2*|B|<3*U*A)
    (hm : p*n ≡ -(U*e) [ZMOD 3*U*A]) :
    3*(K*A) ≡ e [ZMOD n] := by
  have h₁ : p*n+B ≡ 0 [ZMOD 3*U*A] := by
    rw [← hk]
    exact (dvd_mul_left _ _).modEq_zero_int
  have h₂ : B ≡ U*e [ZMOD 3*U*A] := by
    have h := h₁.sub hm
    rwa [add_sub_cancel_left,zero_sub,neg_neg] at h
  have h₃ := mul_le_mul_of_nonneg_left hA hU.le
  have h₄ : -U ≤ U*e ∧ U*e ≤ U := by
    rcases he with rfl|rfl <;> simp only [mul_one,mul_neg_one] <;> omega
  have h₅ := le_abs_self B
  have h₆ := neg_le_abs B
  rw [mul_assoc] at hb
  have h₇ := ecShortEqual h₂ (by rw [mul_assoc];omega) (by rw [mul_assoc];omega)
  have h₈ : 3*(K*A)=(j*e+A*t)*n+e := by
    apply mul_left_cancel₀ hU.ne'
    linear_combination hk + n*hp + h₇
  rw [h₈]
  exact Int.modEq_iff_dvd.mpr ⟨-(j*e+A*t),by ring⟩

private theorem ecImpossible {n x e : ℤ} (hn : n%3=1) (he : -1 ≤ e ∧ e ≤ 1)
    (hm : 3*x ≡ e [ZMOD n]) (hf : n ≤ 3*(x%n) ∧ 3*(x%n) ≤ 2*n) : False := by
  have h₀ := ((Int.mod_modEq x n).mul_left 3).trans hm
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp h₀.symm
  have h₁ : 0<n := by omega
  have h₂ : 1 ≤ t := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos h₁.le (show t≤0 by omega)
    omega
  have h₃ : t≤2 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left (show 3≤t by omega) h₁.le
    omega
  rcases (show t=1 ∨ t=2 by omega) with rfl|rfl <;> omega

private theorem ecQuiet {P K n B p : ℤ} (hP : 0 < P)
    (hp : P ∣ p) (hk : K*(3*P)=p*n+B) (hb : 2*|B| < 3*P) :
    ∃ e : ℤ, (-1 ≤ e ∧ e ≤ 1) ∧ 3*K ≡ e [ZMOD n] := by
  obtain ⟨u,hu⟩ := hp
  let e := 3*K-u*n
  have h : B=P*e := by unfold e;linear_combination -hk-n*hu
  rw [h,abs_mul,abs_of_pos hP,mul_left_comm,mul_comm 3 P] at hb
  have h' := lt_of_mul_lt_mul_left hb hP.le
  have h₁ := le_abs_self e
  have h₂ := neg_le_abs e
  exact ⟨e,by omega,Int.modEq_iff_dvd.mpr ⟨-u,by unfold e;ring⟩⟩

private theorem ecRigid {D n q b K : ℤ} {T : Finset ℤ}
    (h : ecData D n q b T) : ¬ ecForce D n b K T := by
  intro hf
  obtain ⟨B,p,hp,hB,hb⟩ := ecReduce h hf
  obtain ⟨hD,hT,_,_,_,_,hn,_,hz⟩ := h
  by_cases ht : ∀ i ∈ T, ecA D i ∣ p
  · have h₁ : (∏ i ∈ T, ecA D i) ∣ p := Finset.prod_dvd_of_coprime
      (fun _ hi _ hj he => ecTwoCoprime hD hT hi hj he) ht
    obtain ⟨e,he,hm⟩ := ecQuiet (ecProdPos hD hT) h₁ hp hB
    exact ecImpossible hn he hm (by simpa using hf.2 1 (by simp [ecStep]))
  push Not at ht
  obtain ⟨j,hj,hj'⟩ := ht
  obtain ⟨e,t,he,ht⟩ := ecShape hD hT hj hj' hb
  obtain ⟨x,hx⟩ := ecOrigin hD hT
  have h₁ := ecSmall hD hT hj
  have h₂ := ecModA hD (hT.1 j hj)
  have h₃ : 0 < ecU D T j := ecProdPos hD (ecDel hT)
  have h₄ : j%3=0 := by have h := (hT.1 j hj).2.1;omega
  have h₅ : j*x ≡ 2 [ZMOD ecA D j] := (Int.mod_modEq _ _).symm.trans (by rw [hx.2 j hj])
  have h₆ := hb x hx.1
  rw [ecSpan hj] at hp hB h₆
  have h₇ := ecSignPhase ht he h₃ (by omega) (by omega) h₄ hx.1.1 h₅ h₆
  have h₈ := ecSignResidue ht h₇ (by omega) h₄ hn (hz j hj)
  have h₉ := ecMatch ht he h₃ (by omega) hp hB h₈
  exact ecImpossible hn (by omega) h₉ (hf.2 _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨j,hj,rfl⟩)))

/- Universe lift and explicit order bound for four colors. -/
private theorem ecLiftG {V : Type} [Finite V] [Nonempty V] {R : V → V → Prop}
    (hl : ∀ x, ¬ R x x) {q r : ℕ} (hp : ecHole R q) (hh : ecHard R q (2*r)) :
    ∃ (G : SimpleGraph (ULift.{u} V)), G.IsErdos944 (q+1) r := by
  classical
  let S : ULift.{u} V → ULift.{u} V → Prop := fun x y => R x.down y.down
  have hS : ∀ x, ¬ S x x := fun x => hl _
  refine ⟨ecGraph S hS,ecBridge hS ?_ ?_⟩
  · intro v
    obtain ⟨c,hc⟩ := hp v.down
    exact ⟨fun x => c x.down,fun x y hx hy e =>
      hc _ _ (fun h => hx (congrArg ULift.up h)) (fun h => hy (congrArg ULift.up h)) e⟩
  intro c E hE h
  let f := fun p : ULift.{u} V × ULift.{u} V => (p.1.down,p.2.down)
  exact hh (fun v => c ⟨v⟩) (E.image f) (Finset.card_image_le.trans hE)
    fun x y a e => Finset.mem_image.mpr ⟨_,h ⟨x⟩ ⟨y⟩ a e,rfl⟩


private theorem ecIndexed {q : ℕ} {S : Finset ℤ} (h : S.card=q) :
    ∃ I : ℕ → ℤ, (∀ i < q, I i ∈ S) ∧ Set.InjOn I (Finset.range q) ∧
      ∀ s ∈ S, ∃ i < q, I i=s := by
  let f := (Finset.equivFinOfCardEq h).symm
  let I := fun i : ℕ => if hi : i < q then (f ⟨i,hi⟩).val else 0
  refine ⟨I,?_,?_,?_⟩
  · intro i hi
    unfold I
    rw [dif_pos hi]
    exact Subtype.property _
  · intro i hi j hj he
    unfold I at he
    rw [dif_pos (Finset.mem_range.mp hi),dif_pos (Finset.mem_range.mp hj)] at he
    exact congrArg Fin.val (f.injective (Subtype.ext he))
  intro s hs
  obtain ⟨i,hi⟩ := f.surjective ⟨s,hs⟩
  refine ⟨i.val,i.isLt,?_⟩
  unfold I
  rw [dif_pos i.isLt]
  exact congrArg Subtype.val hi

private theorem ecFourG {n q r : ℕ} {D : ℤ} {T : Finset ℤ}
    (h : ecData D n q (↑(2*r:ℕ)) T) (hT : T.card+1=q) (hq : 12*(2*r)+3 ≤ q) :
    ∃ G : SimpleGraph (ULift.{u} (ZMod n)), G.IsErdos944 4 r := by
  obtain ⟨I,hi,hj,hk⟩ := ecIndexed ((ecStepCard h.1 h.2.1).trans hT)
  have hn := (ecSize h).2.2.2
  have : NeZero n := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hd : q ∣ n := by exact_mod_cast h.2.2.2.2.2.2.2.1
  exact ecLiftG (ecNoLoop (h:=hd) h hi) (ecPuncture h hi hj)
    (ecReject h hq hi hj hk (fun _ => ecRigid h))

private def ecOrder (q b : ℕ) : ℤ :=
  let M := 3*ecB (33*q)^(2^(q-1))
  1000*((b:ℤ)+1)*q*M^2 + q*M

private theorem ecOrderBound {D : ℤ} {T : Finset ℤ} {q b : ℕ}
    (hD : ecReg D) (hT : ecFamily D T) (hd : D=33*q)
    (hp : ecB D*(∏ j ∈ T, ecA D j) ≤ ecB D^(2^(q-1))) :
    1000*((b:ℤ)+1)*q*ecL D T^2 + q*ecL D T ≤ ecOrder q b := by
  have h : 0 < D := by have h := hD.1;omega
  have h₁ : 0 < ecB D := by unfold ecB; positivity
  have h₂ := ecProdPos hD hT
  have h₃ : 0 < ecL D T := mul_pos (by decide) h₂
  have h₄ : ecL D T ≤ 3*ecB D^(2^(q-1)) := by
    exact mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left h₂.le (by omega)).trans hp) (by decide)
  unfold ecOrder
  rw [← hd]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₃.le h₄ 2) (by positivity))
    (mul_le_mul_of_nonneg_left h₄ (by positivity))

private theorem ecFourBounded (r : ℕ) :
    ∃ n : ℕ, (n : ℤ) < ecOrder (24*r+7) (2*r) ∧
      ∃ G : SimpleGraph (ULift.{u} (ZMod n)), G.IsErdos944 4 r := by
  let q : ℕ := 24*r+7
  let D : ℤ := 33*q
  have hq : 1≤(q:ℤ) := by unfold q;omega
  have hq' : (q:ℤ)%3=1 := by unfold q;omega
  have hD : ecReg D := by unfold ecReg D q;omega
  obtain ⟨T,hc,hT,hp⟩ := ecFamilyExists hD (q-1)
  obtain ⟨n,h,hn⟩ := ecParams hD hT hq rfl (Int.natCast_nonneg (2*r:ℕ)) hq'
  exact ⟨n,hn.trans_le (ecOrderBound hD hT rfl hp),
    ecFourG h (by omega) (by unfold q;omega)⟩

/- Higher colors. A period of q rows, each of even length T. -/
private def ehGood (q : ℕ) (T : ℤ) := 4 ≤ q ∧ 6 ≤ T ∧ T%2=0

private def ehP (q : ℕ) (T : ℤ) : ℤ := q*T

private def ehC (q : ℕ) (T : ℤ) : ℤ := ((q:ℤ)/2-1)*T+1+(q:ℤ)%2

private def ehSmall (T d : ℤ) : Prop := 0 < d ∧ d < T ∧ d%2=1

private def ehBand (q : ℕ) (T d : ℤ) : Prop :=
  ehSmall T d ∨ T ≤ d ∧ d ≤ ehC q T

private def ehLong (q : ℕ) (T d : ℤ) : Prop :=
  ∃ s, T ≤ s ∧ s ≤ ehC q T ∧ d ≡ s [ZMOD ehP q T]

private def ehWord (T x : ℤ) : ℤ := 2*(x/T)+x%2

private theorem ehFacts {q : ℕ} {T : ℤ} (h : ehGood q T) :
    4*T ≤ ehP q T ∧ T ≤ ehC q T ∧ ehC q T < ehP q T ∧ 0 < ehP q T := by
  obtain ⟨hq,ht,_⟩ := h
  have h₀ := mul_le_mul_of_nonneg_right (show (4:ℤ) ≤ q by omega) (show 0 ≤ T by omega)
  have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ (q:ℤ)/2-1 by omega) (show 0 ≤ T by omega)
  have h₂ := mul_le_mul_of_nonneg_right (show (q:ℤ)/2-1 ≤ (q:ℤ)-1 by omega) (show 0 ≤ T by omega)
  rw [sub_mul (q:ℤ),one_mul] at h₂
  rw [one_mul] at h₁
  unfold ehP ehC
  omega

private theorem ehParity {T x : ℤ} (ht : T%2=0) : (x%T)%2=x%2 :=
  ((Int.mod_modEq x T).of_dvd (Int.dvd_of_emod_eq_zero ht)).eq

private theorem ehWordMod {q : ℕ} {T x y : ℤ} (h : ehGood q T)
    (he : x ≡ y [ZMOD ehP q T]) : ehWord T x ≡ ehWord T y [ZMOD q] := by
  have h₁ := he.of_dvd (dvd_mul_left T (q:ℤ))
  have h₂ := h₁.of_dvd (Int.dvd_of_emod_eq_zero h.2.2)
  obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp he
  have h₃ : y/T=x/T+q*u := by
    apply mul_left_cancel₀ (show T ≠ 0 by have hh := h.2.1;omega)
    unfold ehP at hu
    have he' := h₁.eq
    linear_combination (Int.emod_add_mul_ediv y T) - (Int.emod_add_mul_ediv x T) + hu + he'
  exact Int.modEq_iff_dvd.mpr ⟨2*u,by unfold ehWord;rw [h₂.eq,h₃];ring⟩

private theorem ehNarrow {q z : ℤ} (hq : 4 ≤ q) (h : q ∣ z) (h₁ : -1 ≤ z) (h₂ : z ≤ q+1) :
    z=0 ∨ z=q := by
  obtain ⟨u,rfl⟩ := h
  have h₃ : 0 ≤ u := by
    by_contra! h'
    have h := mul_le_mul_of_nonneg_left (show u≤-1 by omega) (show 0 ≤ q by omega)
    rw [mul_neg_one] at h
    omega
  have h₄ : u ≤ 1 := by
    by_contra! h'
    have h := mul_le_mul_of_nonneg_left (show 2 ≤ u by omega) (show 0 ≤ q by omega)
    omega
  rcases (show u=0 ∨ u=1 by omega) with rfl|rfl <;> simp

private theorem ehWords {q : ℕ} {T x y : ℤ} (h : ehGood q T)
    (hd : 0 < y-x) (hc : y-x ≤ ehC q T) (ho : T-1 ≤ y-x ∨ (y-x)%2=1) :
    ¬ ehWord T x ≡ ehWord T y [ZMOD q] := by
  intro he
  obtain ⟨hq,ht,ht'⟩ := h
  let j := y/T-x/T
  have hp : 0 < T := by omega
  have h₀ : 0 ≤ x%T ∧ x%T < T := ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  have h₁ : 0 ≤ y%T ∧ y%T < T := ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  have h₂ : y-x=j*T+(y%T-x%T) := by
    unfold j
    linear_combination (Int.emod_add_mul_ediv x T)-(Int.emod_add_mul_ediv y T)
  unfold ehC at hc
  rw [sub_mul,one_mul] at hc
  have h₃ : 0 ≤ j := by
    by_contra! h'
    have h := mul_le_mul_of_nonneg_right (show j≤-1 by omega) hp.le
    rw [neg_one_mul] at h
    omega
  have h₄ : j ≤ (q:ℤ)/2 := by
    by_contra! h'
    have h := mul_le_mul_of_nonneg_right (show (q:ℤ)/2+1 ≤ j by omega) hp.le
    rw [add_mul,one_mul] at h
    omega
  have h₅ : ehWord T y-ehWord T x=2*j+y%2-x%2 := by unfold ehWord j;ring
  have h₆ := ehNarrow (by omega) (Int.modEq_iff_dvd.mp he) (by omega) (by omega)
  have h₇ := ehParity (x:=x) ht'
  have h₈ := ehParity (x:=y) ht'
  rcases h₆ with h'|h'
  · have h : j=0 := by omega
    rw [h,zero_mul] at h₂
    omega
  have h : j=(q:ℤ)/2 := by omega
  rw [h] at h₂
  omega

private theorem ehAcross {q : ℕ} {T x y : ℤ} (h : ehGood q T)
    (hx : -T < x ∧ x < 0) (hy : 0 ≤ y ∧ y < T) :
    ¬ ehWord T x ≡ ehWord T y [ZMOD q] := by
  intro he
  obtain ⟨hq,ht,_⟩ := h
  have h₁ : x/T= -1 := by
    have h' := Int.emod_add_mul_ediv x T
    have h₀ := Int.emod_nonneg x (show T ≠ 0 by omega)
    have h₁ := Int.emod_lt_of_pos x (show 0 < T by omega)
    by_contra! h'
    rcases lt_or_gt_of_ne h' with h|h
    · have hh := mul_le_mul_of_nonneg_left (show x/T≤-2 by omega) (show 0 ≤ T by omega)
      rw [mul_neg] at hh
      omega
    have hh := mul_nonneg (show 0 ≤ T by omega) (show 0 ≤ x/T by omega)
    omega
  have h₂ := Int.ediv_eq_zero_of_lt hy.1 hy.2
  have hh := Int.modEq_iff_dvd.mp he
  unfold ehWord at hh
  rw [h₁,h₂] at hh
  have hu := Int.le_of_dvd (by omega) hh
  omega

private def ehArc (q : ℕ) (T : ℤ) {n : ℕ} (x y : ZMod n) : Prop :=
  ∃ d : ℤ, 0 < d ∧ d < n ∧ (ehSmall T d ∨ ehLong q T d) ∧ y=x+d

private def ehRing (q : ℕ) (T : ℤ) {n : ℕ} (x y : ZMod n) : Prop :=
  ehArc q T x y ∨ ehArc q T y x

private theorem ehNoLoop {q n : ℕ} {T : ℤ} (x : ZMod n) : ¬ ehRing q T x x := by
  intro h
  obtain ⟨d,hd,hd',_,he⟩ := or_self_iff.mp h
  have h₁ : (d : ZMod n) = 0 := add_left_cancel (he.symm.trans (add_zero x).symm)
  exact hd'.not_ge (Int.le_of_dvd hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁))

private theorem ehWordBand {q : ℕ} {T x y d : ℤ} (h : ehGood q T)
    (hd : T-1 ≤ d ∧ d ≤ ehC q T) (he : y-x ≡ d [ZMOD ehP q T]) :
    ¬ ehWord T x ≡ ehWord T y [ZMOD q] := by
  have h₁ := ehWordMod h (show y ≡ x+d [ZMOD ehP q T] by
    simpa only [add_sub_cancel] using he.add_left x)
  exact fun h' => ehWords h (x:=x) (y:=x+d) (by have ht := h.2.1;omega) (by omega)
    (.inl (by omega)) (h'.trans h₁)

private theorem ehWordArc {q n : ℕ} {T : ℤ} [NeZero n] (h : ehGood q T)
    (hn : (n:ℤ) ≡ 1 [ZMOD ehP q T]) {v x y : ZMod n}
    (hx : x ≠ v) (hy : y ≠ v) (he : ehArc q T x y) :
    ¬ ehWord T (ecCoord v 1 x-1) ≡ ehWord T (ecCoord v 1 y-1) [ZMOD q] := by
  obtain ⟨d,hd,hd',hs,hxy⟩ := he
  have hw : (1:ZMod n)*1=1 := one_mul _
  have h₀ := ecCoordBounds hw hx
  have h₁ := ecCoordBounds hw hy
  let a := ecCoord v 1 x-1
  let b := ecCoord v 1 y-1
  have h₂ : b-a ≡ d [ZMOD n] := by
    unfold a b
    rw [sub_sub_sub_cancel_right]
    exact ecCoordMove hw (by rw [mul_one,hxy])
  have h₃ : 0 ≤ a ∧ a < n-1 ∧ 0 ≤ b ∧ b < n-1 := by unfold a b;omega
  have h₄ : b-a=d ∨ b-a=d-n := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp h₂
    rcases lt_trichotomy k 0 with h'|h'|h'
    · have h₅ := mul_le_mul_of_nonneg_left (show k≤-1 by omega) (Int.natCast_nonneg n)
      rw [mul_neg_one] at h₅
      omega
    · rw [h',mul_zero] at hk
      omega
    by_cases h' : k=1
    · rw [h',mul_one] at hk
      omega
    have h₅ := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (Int.natCast_nonneg n)
    omega
  change ¬ ehWord T a ≡ ehWord T b [ZMOD q]
  rcases hs with ⟨ht,hT,ho⟩|⟨s,hs,hs',hh⟩
  · rcases h₄ with h'|h'
    · have h₅ := ehFacts h
      exact ehWords h (by omega) (by omega) (.inr (by omega))
    have h₅ : a ≡ a-(n-1) [ZMOD ehP q T] := by
      simpa only [sub_zero,sub_self] using ((hn.sub_right 1).sub_left a).symm
    exact fun hh => ehAcross h (x:=a-(n-1)) (y:=b) (by omega) (by omega)
      ((ehWordMod h h₅).symm.trans hh)
  rcases h₄ with h'|h'
  · exact ehWordBand h (d:=s) (by omega) (by rw [h'];exact hh)
  exact ehWordBand h (d:=s-1) (by omega) (by rw [h'];exact hh.sub hn)

private theorem ehPuncture {q n : ℕ} {T : ℤ} [NeZero n] (h : ehGood q T)
    (hn : (n:ℤ) ≡ 1 [ZMOD ehP q T]) :
    ecHole (ehRing q T (n:=n)) q := by
  intro v
  have hq : (0:ℤ) < q := by have hh := h.1;omega
  let c : ZMod n → Fin q := fun x =>
    ⟨(ehWord T (ecCoord v 1 x-1)%q).toNat,by
      have h := Int.emod_lt_of_pos (ehWord T (ecCoord v 1 x-1)) hq
      omega⟩
  refine ⟨c,?_⟩
  intro x y hx hy he hm
  have h₀ := congrArg Fin.val hm
  change (ehWord T (ecCoord v 1 x-1)%q).toNat = (ehWord T (ecCoord v 1 y-1)%q).toNat at h₀
  have h₁ := Int.emod_nonneg (ehWord T (ecCoord v 1 x-1)) hq.ne'
  have h₂ := Int.emod_nonneg (ehWord T (ecCoord v 1 y-1)) hq.ne'
  exact he.elim (fun h' => ehWordArc h hn hx hy h' (by unfold Int.ModEq;omega))
    (fun h' => ehWordArc h hn hy hx h' (by unfold Int.ModEq;omega))

/- Panel counts. Each label occurs exactly twice in q pairs. -/
private def ehValid {q : ℕ} (F : Fin q × Fin 2 → Fin q) : Prop :=
  ∀ x y, x ≠ y → F x=F y →
    (x.1.val+q/2 ≤ y.1.val ∨ y.1.val+q/2 ≤ x.1.val) ∧
    (q%2=0 ∨ (x.1.val+2 ≤ y.1.val+q ∧ y.1.val+2 ≤ x.1.val+q))

private theorem ehMaxTwo {q : ℕ} (_hq : 4 ≤ q) {F : Fin q × Fin 2 → Fin q}
    (h : ehValid F) (z : Fin q) :
    (Finset.univ.filter (fun x => F x=z)).card ≤ 2 := by
  by_contra! h'
  obtain ⟨u,v,w,hu,hv,hw,h₁,h₂,h₃⟩ := Finset.two_lt_card_iff.mp h'
  simp only [Finset.mem_filter] at hu hv hw
  have h₄ := h u v h₁ (hu.2.trans hv.2.symm)
  have h₅ := h u w h₂ (hu.2.trans hw.2.symm)
  have h₆ := h v w h₃ (hv.2.trans hw.2.symm)
  omega

private theorem ehTwo {q : ℕ} (hq : 4 ≤ q) {F : Fin q × Fin 2 → Fin q}
    (h : ehValid F) (z : Fin q) :
    ∑ x, (if F x=z then (1:ℤ) else 0) = 2 := by
  have hh : ∀ y, ∑ x, (if F x=y then (1:ℤ) else 0) ≤ 2 := by
    intro y
    rw [Finset.sum_boole]
    exact_mod_cast ehMaxTwo hq h y
  apply (hh z).antisymm
  by_contra! h'
  have h₁ := Finset.sum_lt_sum (s:=Finset.univ) (fun y _ => hh y) ⟨z,Finset.mem_univ _,h'⟩
  rw [Finset.sum_comm] at h₁
  simp [Fintype.card_prod] at h₁

private theorem ehPair {q : ℕ} (hq : 4 ≤ q) {F : Fin q × Fin 2 → Fin q}
    (h : ehValid F) (z : Fin q) :
    ∃ u v, u ≠ v ∧ F u=z ∧ F v=z := by
  have h₀ := ehTwo hq h z
  rw [Finset.sum_boole] at h₀
  have h₁ : (Finset.univ.filter fun x => F x=z).card=2 := by exact_mod_cast h₀
  obtain ⟨x,y,hx,hy⟩ := Finset.card_eq_two.mp h₁
  have h₂ : ∀ u ∈ ({x,y} : Finset (Fin q × Fin 2)), F u=z := by
    rw [← hy]
    exact fun u hu => (Finset.mem_filter.mp hu).2
  exact ⟨x,y,hx,h₂ x (by simp),h₂ y (by simp)⟩

private theorem ehPartner {q : ℕ} (hq : 4 ≤ q) {F : Fin q × Fin 2 → Fin q}
    (h : ehValid F) (u : Fin q × Fin 2) :
    ∃ v, u ≠ v ∧ F u=F v := by
  obtain ⟨x,y,hxy,hx,hy⟩ := ehPair hq h (F u)
  by_cases h' : u=x
  · exact ⟨y,h' ▸ hxy,hy.symm⟩
  exact ⟨x,h',hx.symm⟩

private def ehSpot {q : ℕ} (T t : ℤ) (u : Fin q × Fin 2) : ℤ :=
  t+u.1.val*T+u.2.val

private def ehPanel {q : ℕ} (T : ℤ) (c : ℤ → Fin q) (t : ℤ) (u : Fin q × Fin 2) : Fin q :=
  c (ehSpot T t u)

private def ehColumn {q : ℕ} (T : ℤ) (c : ℤ → Fin q) (z : Fin q) (t : ℤ) : ℤ :=
  ∑ i ∈ Finset.range q, if c (t+i*T)=z then 1 else 0

private theorem ehBalance {q : ℕ} {c : ℤ → Fin q} {T t : ℤ}
    (hq : 4 ≤ q) (h : ehValid (ehPanel T c t)) (z : Fin q) :
    ehColumn T c z t + ehColumn T c z (t+1) = 2 := by
  have h₁ := ehTwo hq h z
  rw [Fintype.sum_prod_type] at h₁
  simp only [Fin.sum_univ_two,ehPanel,ehSpot,Fin.val_zero,Fin.val_one,
    Nat.cast_zero,Nat.cast_one,add_zero,add_right_comm t _ 1] at h₁
  unfold ehColumn
  rw [← Finset.sum_add_distrib,← Fin.sum_univ_eq_sum_range]
  exact h₁

private theorem ehSlide {q : ℕ} {c : ℤ → Fin q} {T t : ℤ}
    (h : ehGood q T) (hp : ∀ u, t ≤ u → u < t+T → ehValid (ehPanel T c u)) :
    c (t+ehP q T) = c t := by
  let z := c t
  let X := ehColumn T c z
  have h₀ : ∀ i : ℕ, 2*(i:ℤ) ≤ T → X (t+2*i)=X t := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h₁ := ehBalance h.1 (hp (t+2*i) (by omega) (by omega)) z
      have h₂ := ehBalance h.1 (hp (t+2*i+1) (by omega) (by omega)) z
      specialize ih (by omega)
      rw [show t+2*↑(i+1:ℕ)=t+2*i+1+1 by omega]
      unfold X at *
      omega
  have h₁ : 2*↑(T/2).toNat=T := by have hh := h.2;omega
  have h₂ := h₀ (T/2).toNat h₁.le
  rw [h₁] at h₂
  unfold X ehColumn at h₂
  let Y (i : ℕ) : ℤ := if c (t+i*T)=z then 1 else 0
  have hy : ∀ i : ℕ, (if c (t+T+i*T)=z then (1:ℤ) else 0) = Y (i+1) := by
    intro i
    unfold Y
    rw [Nat.cast_succ,add_mul,one_mul,add_right_comm t T,add_assoc]
  simp_rw [hy] at h₂
  change ∑ i ∈ Finset.range q, Y (i+1) = ∑ i ∈ Finset.range q, Y i at h₂
  have h₃ := Finset.sum_range_sub Y q
  rw [Finset.sum_sub_distrib,h₂,sub_self] at h₃
  have h₄ : Y 0=1 := by simp [Y,z]
  have h₅ : Y q=1 := by omega
  unfold Y at h₅
  unfold ehP
  exact of_not_not (fun h => by rw [if_neg h] at h₅;omega)

private theorem ehRowGap {q : ℕ} {T d j : ℤ} (h : ehGood q T)
    (hj : 1 ≤ j ∧ j < (q:ℤ)/2) (hd : j*T-1 ≤ d ∧ d ≤ j*T+1) : ehBand q T d := by
  obtain ⟨_,ht,ht'⟩ := h
  have h₁ := mul_le_mul_of_nonneg_right hj.1 (show 0 ≤ T by omega)
  rw [one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (show j ≤ (q:ℤ)/2-1 by omega) (show 0 ≤ T by omega)
  by_cases h' : T ≤ d
  · exact .inr ⟨h',by unfold ehC;omega⟩
  exact .inl ⟨by omega,by omega,by omega⟩

private theorem ehSpotBound {q : ℕ} {T : ℤ} (h : ehGood q T) (u : Fin q × Fin 2) (t : ℤ) :
    t ≤ ehSpot T t u ∧ ehSpot T t u ≤ t+ehP q T-T+1 := by
  have ht := h.2.1
  have h₁ := mul_nonneg (Int.natCast_nonneg u.1.val) (show 0 ≤ T by omega)
  have h₂ := mul_le_mul_of_nonneg_right (show (u.1.val:ℤ) ≤ (q:ℤ)-1 by omega)
    (show 0 ≤ T by omega)
  rw [sub_mul,one_mul] at h₂
  unfold ehSpot ehP
  omega

private def ehClose (q : ℕ) (T d : ℤ) : Prop :=
  ehBand q T d ∨ (q%2=1 ∧ ehP q T-T-1 ≤ d ∧ d ≤ ehP q T-T+1)

private theorem ehScan {q : ℕ} {T t : ℤ} {c : ℤ → Fin q}
    (h : ehGood q T) (hh : ∀ x y : Fin q × Fin 2, ehClose q T (ehSpot T t y-ehSpot T t x) →
      ehPanel T c t x ≠ ehPanel T c t y) :
    ehValid (ehPanel T c t) := by
  have ht := h.2.1
  have hc := h.1
  have hs : ∀ x y : Fin q × Fin 2, x.1.val < y.1.val → ehPanel T c t x=ehPanel T c t y →
      x.1.val+q/2 ≤ y.1.val ∧ (q%2=0 ∨ y.1.val+2 ≤ x.1.val+q) := by
    intro x y h₀ h₁
    let j : ℤ := ↑y.1.val-x.1.val
    have hd : j*T-1 ≤ ehSpot T t y-ehSpot T t x ∧ ehSpot T t y-ehSpot T t x ≤ j*T+1 := by
      unfold j ehSpot
      rw [sub_mul]
      omega
    constructor
    · by_contra! h'
      exact hh x y (.inl (ehRowGap h (by unfold j;omega) hd)) h₁
    by_contra! h'
    have hj : j=(q:ℤ)-1 := by unfold j;omega
    rw [hj,sub_mul,one_mul] at hd
    exact hh x y (.inr ⟨by omega,by unfold ehP;omega⟩) h₁
  intro x y hne h'
  rcases lt_trichotomy x.1.val y.1.val with h₀|h₀|h₀
  · have h₁ := hs x y h₀ h'
    omega
  · have he : x.2.val ≠ y.2.val := fun e => hne (Prod.ext (Fin.ext h₀) (Fin.ext e))
    rcases lt_or_gt_of_ne he with e|e
    · apply (hh x y _ h').elim
      have h₁ : ehSpot T t y-ehSpot T t x=1 := by unfold ehSpot;rw [h₀];omega
      exact .inl (.inl ⟨by omega,by omega,by omega⟩)
    apply (hh y x _ h'.symm).elim
    have h₁ : ehSpot T t x-ehSpot T t y=1 := by unfold ehSpot;rw [h₀];omega
    exact .inl (.inl ⟨by omega,by omega,by omega⟩)
  have h₁ := hs y x h₀ h'.symm
  omega

private theorem ehPanelClean {q : ℕ} {T t : ℤ} {c : ℤ → Fin q}
    (h : ehGood q T) (ht : 0 ≤ t ∧ t ≤ ehP q T+T-2)
    (hh : ∀ x y : ℤ, 0 ≤ x → y < 2*ehP q T → ehClose q T (y-x) → c x ≠ c y) :
    ehValid (ehPanel T c t) := by
  apply ehScan h
  intro x y hd
  have hx := ehSpotBound h x t
  have hy := ehSpotBound h y t
  exact hh _ _ (by omega) (by omega) hd

/- Construct a periodic reference word from a clean segment. -/
private def ehModel {q : ℕ} (T : ℤ) (g : ℤ → Fin q) : Prop :=
  (∀ x y, x ≡ y [ZMOD ehP q T] → g x=g y) ∧
  (∀ x y, ehBand q T (y-x) → g x ≠ g y)

private theorem ehForward {q : ℕ} {T x y : ℤ} {g : ℤ → Fin q}
    (hg : ehModel T g) (h : ehBand q T (x+ehP q T-y)) :
    g x ≠ g y := by
  have h₁ := hg.1 x (x+ehP q T) (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
  exact fun h₀ => hg.2 _ _ h (h₀.symm.trans h₁)

private theorem ehValidModel {q : ℕ} {T : ℤ} {g : ℤ → Fin q}
    (h : ehGood q T) (hg : ehModel T g) (t : ℤ) :
    ehValid (ehPanel T g t) := by
  apply ehScan h
  intro x y hd
  rcases hd with hd|⟨_,h₁,h₂⟩
  · exact hg.2 _ _ hd
  have hq := h.1
  apply ehForward hg
  exact ehRowGap (j:=1) h (by omega) (by rw [one_mul];omega)

private theorem ehModelExists {q : ℕ} {T : ℤ} {c : ℤ → Fin q} (h : ehGood q T)
    (hh : ∀ x y : ℤ, 0 ≤ x → y < 2*ehP q T → ehClose q T (y-x) → c x ≠ c y) :
    ∃ g : ℤ → Fin q, ehModel T g ∧ ∀ x : ℤ, 0 ≤ x → x < 2*ehP q T → c x=g x := by
  let P := ehP q T
  let g := fun x => c (x%P)
  have hp : 0 < P := (ehFacts h).2.2.2
  have hs : ∀ t : ℤ, 0 ≤ t → t < P → c (t+P)=c t := by
    intro t ht ht'
    unfold P at *
    exact ehSlide h (fun u hu hu' => ehPanelClean h (by omega) hh)
  have hc : ∀ x : ℤ, 0 ≤ x → x < 2*P → c x=g x := by
    intro x hx hx'
    unfold g
    by_cases h' : x < P
    · rw [Int.emod_eq_of_lt hx h']
    have h₁ := hs (x-P) (by omega) (by omega)
    rw [sub_add_cancel] at h₁
    rw [← Int.sub_emod_right x P, Int.emod_eq_of_lt (show 0 ≤ x-P by omega) (by omega)]
    exact h₁
  have hm : ∀ x y : ℤ, x ≡ y [ZMOD P] → g x=g y :=
    fun _ _ he => congrArg c he.eq
  refine ⟨g,⟨hm,?_⟩,hc⟩
  intro x y he
  have h₁ := Int.emod_nonneg x hp.ne'
  have h₂ := Int.emod_lt_of_pos x hp
  have h₃ : 0 < y-x ∧ y-x < P := by
    have h₃ := ehFacts h
    have h₄ := h.2.1
    unfold P
    rcases he with h₅|h₅
    · unfold ehSmall at h₅;omega
    omega
  let z := x%P+(y-x)
  have h₄ : z ≡ y [ZMOD P] := by
    simpa only [add_sub_cancel] using (Int.mod_modEq x P).add_right (y-x)
  rw [← hm z y h₄,← hc z (by unfold z;omega) (by unfold z;omega)]
  change c (x%P) ≠ c z
  exact hh _ _ h₁ (by change z < 2*P;unfold z;omega)
    (.inl (by unfold z;rw [add_sub_cancel_left];exact he))

private theorem ehFullBand {q : ℕ} {T j d : ℤ} (h : ehGood q T)
    (hj : 1 ≤ j ∧ j < (q:ℤ)/2) (hd : j*T ≤ d ∧ d ≤ j*T+1) :
    T ≤ d ∧ d ≤ ehC q T := by
  have ht := h.2.1
  have h₁ := mul_le_mul_of_nonneg_right hj.1 (show 0 ≤ T by omega)
  rw [one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (show j ≤ (q:ℤ)/2-1 by omega) (show 0 ≤ T by omega)
  unfold ehC
  omega

private theorem ehCandidate {q : ℕ} {T x : ℤ} (h : ehGood q T)
    (u : Fin q × Fin 2) (a : Fin q) {g : ℤ → Fin q}
    (he : ehPanel T g (x-1) u=a)
    (hc : ∀ y, (ehLong q T (x-(y%ehP q T)) ∨ ehLong q T (1-(x-(y%ehP q T)))) →
      g y ≠ a) :
    (u.1.val=0 ∧ (a=g x ∨ a=g (x-1))) ∨
    (q/2 ≤ u.1.val ∧ u.1.val ≤ q-q/2) := by
  let y := ehSpot T (x-1) u
  let j : ℤ := u.1.val
  let e : ℤ := u.2.val
  have h₀ : 0 ≤ e ∧ e ≤ 1 := by unfold e;omega
  have he' : g y=a := he
  have hy := Int.mod_modEq y (ehP q T)
  by_cases hu : u.1.val=0
  · left
    refine ⟨hu,?_⟩
    rcases (show u.2.val=0 ∨ u.2.val=1 by omega) with h'|h'
    · exact .inr (by simpa [ehPanel,ehSpot,hu,h'] using he.symm)
    exact .inl (by simpa [ehPanel,ehSpot,hu,h'] using he.symm)
  right
  constructor
  · by_contra! h₁
    have h₂ := ehFullBand h (j:=j) (d:=j*T+e) (by unfold j;omega) (by omega)
    apply hc y _ he'
    refine .inr ⟨_,h₂.1,h₂.2,?_⟩
    exact ((hy.sub_left x).sub_left 1).trans
      (by rw [show 1-(x-y)=j*T+e by unfold y ehSpot j e;ring])
  by_contra! h₁
  have h₂ := ehFullBand h (j:=(q:ℤ)-j) (d:=((q:ℤ)-j)*T+1-e)
    (by unfold j;omega) (by omega)
  apply hc y _ he'
  refine .inl ⟨_,h₂.1,h₂.2,?_⟩
  exact (hy.sub_left x).trans (Int.modEq_iff_dvd.mpr ⟨1,by unfold y ehSpot j e ehP;ring⟩)

private theorem ehChoice {q : ℕ} {T x : ℤ} (h : ehGood q T)
    (a : Fin q) {g : ℤ → Fin q} (hg : ehModel T g)
    (hc : ∀ y, (ehLong q T (x-(y%ehP q T)) ∨ ehLong q T (1-(x-(y%ehP q T)))) →
      g y ≠ a) : a=g x ∨ a=g (x-1) := by
  have hv := ehValidModel h hg (x-1)
  obtain ⟨u,v,hne,hu,hw⟩ := ehPair h.1 hv a
  rcases ehCandidate h u a hu hc with he|he
  · exact he.2
  rcases ehCandidate h v a hw hc with he'|he'
  · exact he'.2
  have h₁ := hv u v hne (hu.trans hw.symm)
  have h₂ := h.1
  omega

/- Two nearby candidate sites for each label at each even offset. -/
private theorem ehLocal {q : ℕ} {T i t : ℤ} (h : ehGood q T)
    {g : ℤ → Fin q} (hg : ehModel T g)
    (ht : 0 ≤ t ∧ t ≤ T-2 ∧ t%2=0)
    (u : Fin q × Fin 2) (hu : ehPanel T g (i+t) u = g i) :
    (g (i+t)=g i ∨ g (i-T+t)=g i) ∨
      (q/2-1 ≤ u.1.val ∧ u.1.val ≤ q-q/2) := by
  let j : ℤ := u.1.val
  let e : ℤ := u.2.val
  let x := ehSpot T (i+t) u
  have he : 0 ≤ e ∧ e ≤ 1 := by unfold e;omega
  have hx : x=i+t+j*T+e := rfl
  have hu' : g x=g i := hu
  have ht₀ := h.2.1
  have ht₁ := h.2.2
  by_cases hj : j=0
  · rw [hj,zero_mul,add_zero] at hx
    rcases (show e=0 ∨ e=1 by omega) with he'|he'
    · exact .inl (.inl (by rw [he',add_zero] at hx; rwa [← hx]))
    exact (hg.2 i x (.inl (by unfold ehSmall;omega)) hu'.symm).elim
  by_cases hj' : j=(q:ℤ)-1
  · rw [hj',sub_mul,one_mul] at hx
    have hv : x ≡ i-T+t+e [ZMOD ehP q T] :=
      Int.modEq_iff_dvd.mpr ⟨-1,by unfold ehP;omega⟩
    have hw := (hg.1 _ _ hv).symm.trans hu'
    rcases (show e=0 ∨ e=1 by omega) with he'|he'
    · exact .inl (.inr (by rwa [he',add_zero] at hw))
    exact (hg.2 _ _ (.inl (by unfold ehSmall;omega)) hw).elim
  right
  constructor
  · by_contra! h'
    have hj₀ : 1 ≤ j ∧ j ≤ (q:ℤ)/2-2 := by unfold j at *;omega
    have h₁ := mul_le_mul_of_nonneg_right hj₀.1 (show 0 ≤ T by omega)
    have h₂ := mul_le_mul_of_nonneg_right hj₀.2 (show 0 ≤ T by omega)
    rw [one_mul] at h₁
    rw [sub_mul] at h₂
    exact hg.2 i x (.inr (by unfold ehC;rw [sub_mul,one_mul];omega)) hu'.symm
  by_contra! h'
  have hj₀ : 2 ≤ (q:ℤ)-j ∧ (q:ℤ)-j ≤ (q:ℤ)/2-1 := by unfold j at *;omega
  have h₁ := mul_le_mul_of_nonneg_right hj₀.1 (show 0 ≤ T by omega)
  have h₂ := mul_le_mul_of_nonneg_right hj₀.2 (show 0 ≤ T by omega)
  rw [sub_mul] at h₁ h₂
  exact ehForward hg (x:=i) (y:=x) (.inr (by unfold ehP ehC;omega)) hu'.symm

private theorem ehExceptFive {q : ℕ} {T i t : ℤ} (h : ehGood q T) (h₅ : q ≠ 5)
    {g : ℤ → Fin q} (hg : ehModel T g)
    (ht : 0 ≤ t ∧ t ≤ T-2 ∧ t%2=0) :
    g (i+t)=g i ∨ g (i-T+t)=g i := by
  have hv := ehValidModel h hg (i+t)
  obtain ⟨u,v,hne,hu,hw⟩ := ehPair h.1 hv (g i)
  rcases ehLocal h hg ht u hu with he|he
  · exact he
  rcases ehLocal h hg ht v hw with he'|he'
  · exact he'
  have h₁ := hv u v hne (hu.trans hw.symm)
  have h₂ := h.1
  omega

/- The exceptional five-label panel and its local transitions. -/
private def ehOpp (r s : ℤ) : Prop := r+2=s ∨ r+3=s ∨ s+2=r ∨ s+3=r

private def ehRow (f : ℤ → ℤ → Fin 5) (r t : ℤ) : Finset (Fin 5) :=
  {f r t,f r (t+1)}

private def ehFive (f : ℤ → ℤ → Fin 5) : Prop :=
  (∀ r t, 0 ≤ r → r ≤ 4 → f r t ≠ f r (t+1)) ∧
  (∀ r s t, 0 ≤ r → r ≤ 4 → 0 ≤ s → s ≤ 4 → r ≠ s → ¬ehOpp r s →
    Disjoint (ehRow f r t) (ehRow f s t)) ∧
  (∀ r t a, 0 ≤ r → r ≤ 4 → a ∈ ehRow f r t →
    ∃ s, 0 ≤ s ∧ s ≤ 4 ∧ ehOpp r s ∧ a ∈ ehRow f s t) ∧
  (∀ t, f 0 t ≠ f 1 (t+2) ∧ f 1 t ≠ f 2 (t+2) ∧ f 3 t ≠ f 4 (t+2))

private theorem ehRowMem {f : ℤ → ℤ → Fin 5} {r t : ℤ} {a : Fin 5} :
    a ∈ ehRow f r t ↔ f r t=a ∨ f r (t+1)=a := by
  simp only [ehRow,Finset.mem_insert,Finset.mem_singleton,eq_comm]

private theorem ehRowWitness {f : ℤ → ℤ → Fin 5} {r t : ℤ} {a : Fin 5} (h : a ∈ ehRow f r t) :
    ∃ e : Fin 2, f r (t+↑e.val)=a := by
  rcases ehRowMem.mp h with h|h
  · exact ⟨0,by simpa⟩
  exact ⟨1,by simpa⟩

private def ehMat (f : ℤ → ℤ → Fin 5) (t : ℤ) (u : Fin 5 × Fin 2) : Fin 5 :=
  f (↑u.1.val) (t+↑u.2.val)

private theorem ehMatBound {f : ℤ → ℤ → Fin 5} {t : ℤ} (h : ehValid (ehMat f t))
    {u v : Fin 5 × Fin 2} (hne : u ≠ v) (he : ehMat f t u = ehMat f t v) :
    ehOpp u.1.val v.1.val := by
  have hh := h u v hne he
  unfold ehOpp
  omega

private theorem ehFiveOfMat {f : ℤ → ℤ → Fin 5}
    (h : ∀ t, ehValid (ehMat f t))
    (h₀ : ∀ t, f 0 t ≠ f 1 (t+2) ∧ f 1 t ≠ f 2 (t+2) ∧ f 3 t ≠ f 4 (t+2)) : ehFive f := by
  refine ⟨?_,?_,?_,h₀⟩
  · intro r t hr hr' he
    let i : Fin 5 := ⟨r.toNat,by omega⟩
    have hi : (i.val:ℤ)=r := Int.toNat_of_nonneg hr
    have h₁ := ehMatBound (h t) (u:=(i,0)) (v:=(i,1)) (by simp)
      (by simp [ehMat,hi,he])
    simp [ehOpp] at h₁
  · intro r s t hr hr' hs hs' hne ho
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨e,he⟩ := ehRowWitness ha
    obtain ⟨d,hd⟩ := ehRowWitness hb
    let i : Fin 5 := ⟨r.toNat,by omega⟩
    let j : Fin 5 := ⟨s.toNat,by omega⟩
    have hi : (i.val:ℤ)=r := Int.toNat_of_nonneg hr
    have hj : (j.val:ℤ)=s := Int.toNat_of_nonneg hs
    have h₁ := ehMatBound (h t) (u:=(i,e)) (v:=(j,d))
      (fun h => hne (by rw [← hi,← hj, show i=j from congrArg Prod.fst h]))
      (by simp only [ehMat,hi,hj,he,hd])
    exact ho (by simpa [hi,hj] using h₁)
  intro r t a hr hr' ha
  obtain ⟨e,he⟩ := ehRowWitness ha
  let i : Fin 5 := ⟨r.toNat,by omega⟩
  have hi : (i.val:ℤ)=r := Int.toNat_of_nonneg hr
  obtain ⟨⟨j,d⟩,hne,h₁⟩ := ehPartner (by decide) (h t) (i,e)
  have h₂ := ehMatBound (h t) hne h₁
  refine ⟨j.val,by omega,by omega,by simpa [hi] using h₂,ehRowMem.mpr ?_⟩
  simp only [ehMat,hi,he] at h₁
  rcases (show d.val=0 ∨ d.val=1 by omega) with h'|h'
  · exact .inl (by simpa [h'] using h₁.symm)
  exact .inr (by simpa [h'] using h₁.symm)

private theorem ehPack {A B C : Finset (Fin 5)}
    (ha : A.card=2) (hb : B.card=2) (hc : C.card=2)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) : False := by
  have h := Finset.card_le_univ (A ∪ B ∪ C)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac,hbc⟩),
    Finset.card_union_of_disjoint hab,ha,hb,hc,Fintype.card_fin] at h
  omega

private theorem ehPairSize {f : ℤ → ℤ → Fin 5} (h : ehFive f) (t r : ℤ) (hr : 0 ≤ r) (hr' : r ≤ 4) :
    (ehRow f r t).card=2 := by
  simp [ehRow,h.1 r t hr hr']

private theorem ehNoParallel {f : ℤ → ℤ → Fin 5} (h : ehFive f) (t : ℤ) :
    ehRow f 1 t ≠ ehRow f 3 t ∧ ehRow f 0 t ≠ ehRow f 3 t := by
  have h₀ := ehPairSize h t
  have h₁ := h.2.1
  constructor
  · intro he
    exact ehPack (h₀ 1 (by decide) (by decide)) (h₀ 0 (by decide) (by decide))
      (h₀ 4 (by decide) (by decide))
      (h₁ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ehOpp;decide))
      (by rw [he];exact h₁ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ehOpp;decide))
      (h₁ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ehOpp;decide))
  intro he
  exact ehPack (h₀ 0 (by decide) (by decide)) (h₀ 1 (by decide) (by decide))
    (h₀ 2 (by decide) (by decide))
    (h₁ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ehOpp;decide))
    (by rw [he];exact h₁ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ehOpp;decide))
    (h₁ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ehOpp;decide))

private theorem ehApart {f : ℤ → ℤ → Fin 5} {r s t : ℤ} {a : Fin 5}
    (h : ehFive f) (hr : 0 ≤ r ∧ r ≤ 4) (hs : 0 ≤ s ∧ s ≤ 4)
    (h₁ : a ∈ ehRow f r t) (h₂ : a ∈ ehRow f s t) : r=s ∨ ehOpp r s := by
  by_contra! he
  exact Finset.disjoint_left.mp (h.2.1 r s t hr.1 hr.2 hs.1 hs.2 he.1 he.2) h₁ h₂

private theorem ehMate1 {f : ℤ → ℤ → Fin 5} {a : Fin 5} (h : ehFive f) (t : ℤ)
    (h₁ : f 1 t=a ∨ f 1 (t+1)=a) :
    (f 3 t=a ∨ f 3 (t+1)=a) ∨ (f 4 t=a ∨ f 4 (t+1)=a) := by
  obtain ⟨s,hs,hs',ho,ha⟩ := h.2.2.1 1 t a (by decide) (by decide) (ehRowMem.mpr h₁)
  unfold ehOpp at ho
  rcases (show s=3 ∨ s=4 by omega) with rfl|rfl
  · exact .inl (ehRowMem.mp ha)
  exact .inr (ehRowMem.mp ha)

private theorem ehMate3 {f : ℤ → ℤ → Fin 5} {a : Fin 5} (h : ehFive f) (t : ℤ)
    (h₁ : f 3 t=a ∨ f 3 (t+1)=a) :
    (f 0 t=a ∨ f 0 (t+1)=a) ∨ (f 1 t=a ∨ f 1 (t+1)=a) := by
  obtain ⟨s,hs,hs',ho,ha⟩ := h.2.2.1 3 t a (by decide) (by decide) (ehRowMem.mpr h₁)
  unfold ehOpp at ho
  rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
  · exact .inl (ehRowMem.mp ha)
  exact .inr (ehRowMem.mp ha)

private theorem ehStable {f : ℤ → ℤ → Fin 5} {a : Fin 5}
    (h : ehFive f) {t : ℤ}
    (h₁ : f 1 t=a) (h₃ : f 3 t=a)
    (h₄ : f 0 (t+2)=a) (h₅ : f 3 (t+2)=a) : False := by
  have he : f 1 (t+1) ≠ f 3 (t+1) := by
    intro he
    exact (ehNoParallel h t).1 (by unfold ehRow;rw [h₁,h₃,he])
  have he' : f 0 (t+1) ≠ f 3 (t+1) := by
    intro he
    exact (ehNoParallel h (t+1)).2 (by
      unfold ehRow
      rw [show t+1+1=t+2 by omega,h₄,h₅,he])
  have hv := (h.1 3 t (by decide) (by decide)).symm
  have hv' : f 3 (t+1) ≠ a := by rwa [h₃] at hv
  have h₆ : f 0 t=f 3 (t+1) := by
    rcases ehMate3 h t (.inr rfl) with h'|h'
    · exact h'.resolve_right he'
    exact (hv' ((h'.resolve_right he).symm.trans h₁)).elim
  have h₇ : f 1 (t+2)=f 3 (t+1) := by
    have hm := ehMate3 h (t+1) (.inl rfl)
    rw [show t+1+1=t+2 by omega] at hm
    rcases hm with hm|hm
    · exact (hv' ((hm.resolve_left he').symm.trans h₄)).elim
    exact hm.resolve_left he
  exact (h.2.2.2 t).1 (h₆.trans h₇.symm)

private theorem ehDouble {f : ℤ → ℤ → Fin 5} {a : Fin 5}
    (h : ehFive f) (hm : ∀ t, ehValid (ehMat f t)) {t : ℤ}
    (h₁ : f 1 t=a) (h₃ : f 3 t=a) : f 1 (t+2)=a ∧ f 3 (t+2)=a := by
  have hn : ∀ r, 0 ≤ r → r ≤ 4 → f r (t+1) ≠ a := by
    intro r hr hr' he
    by_cases he' : r=1
    · subst r
      exact h.1 1 t (by decide) (by decide) (h₁.trans he.symm)
    by_cases he'' : r=3
    · subst r
      exact h.1 3 t (by decide) (by decide) (h₃.trans he.symm)
    have hr₁ := ehApart h (r:=r) (s:=1) (t:=t) ⟨hr,hr'⟩ (by decide)
      (ehRowMem.mpr (.inr he)) (ehRowMem.mpr (.inl h₁))
    have hr₃ := ehApart h (r:=r) (s:=3) (t:=t) ⟨hr,hr'⟩ (by decide)
      (ehRowMem.mpr (.inr he)) (ehRowMem.mpr (.inl h₃))
    unfold ehOpp at hr₁ hr₃
    omega
  have hw : ∀ u, ehMat f (t+1) u=a →
      f ↑u.1.val (t+2)=a ∧ ((u.1.val:ℤ)=0 ∨ (u.1.val:ℤ)=1 ∨ (u.1.val:ℤ)=3) := by
    intro u hu
    have he : f ↑u.1.val (t+2)=a := by
      unfold ehMat at hu
      rcases (show u.2.val=0 ∨ u.2.val=1 by omega) with hh|hh
      · exact (hn (u.1.val:ℤ) (by omega) (by omega) (by simpa [hh] using hu)).elim
      rwa [hh,Nat.cast_one,show t+1+1=t+2 by omega] at hu
    have h₂ : (u.1.val:ℤ) ≠ 2 := by
      intro he'
      rw [he'] at he
      exact (h.2.2.2 t).2.1 (h₁.trans he.symm)
    have h₄ : (u.1.val:ℤ) ≠ 4 := by
      intro he'
      rw [he'] at he
      exact (h.2.2.2 t).2.2 (h₃.trans he.symm)
    exact ⟨he,by omega⟩
  obtain ⟨u,v,hne,hu,hv⟩ := ehPair (by decide) (hm (t+1)) a
  have he := ehMatBound (hm (t+1)) hne (hu.trans hv.symm)
  obtain ⟨hu',hu''⟩ := hw u hu
  obtain ⟨hv',hv''⟩ := hw v hv
  unfold ehOpp at he
  have h₅ : f 3 (t+2)=a := by
    rcases (show (u.1.val:ℤ)=3 ∨ (v.1.val:ℤ)=3 by omega) with h'|h'
    · rwa [h'] at hu'
    rwa [h'] at hv'
  refine ⟨?_,h₅⟩
  have h₀ : f 0 (t+2) ≠ a := fun h' => ehStable h h₁ h₃ h' h₅
  rcases (show (u.1.val:ℤ)=0 ∨ (v.1.val:ℤ)=0 ∨ (u.1.val:ℤ)=1 ∨ (v.1.val:ℤ)=1 by omega)
    with h'|h'|h'|h'
  · exact (h₀ (by rwa [h'] at hu')).elim
  · exact (h₀ (by rwa [h'] at hv')).elim
  · rwa [h'] at hu'
  rwa [h'] at hv'

private def ehEnds (T : ℤ) (f : ℤ → ℤ → Fin 5) (a : Fin 5) : Prop :=
  f 0 0=a ∧ f 4 T=a ∧ ∀ t, 0 < t → t < T → t%2=1 → f 0 t ≠ a ∧ f 4 t ≠ a

private theorem ehAround {f : ℤ → ℤ → Fin 5} (h : ehFive f) (t : ℤ) (a : Fin 5) :
    ((f 0 t=a ∨ f 0 (t+1)=a) → (f 1 t=a ∨ f 1 (t+1)=a) → False) ∧
    ((f 3 t=a ∨ f 3 (t+1)=a) → (f 4 t=a ∨ f 4 (t+1)=a) → False) := by
  constructor
  · intro h₀ h₁
    exact Finset.disjoint_left.mp
      (h.2.1 0 1 t (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold ehOpp;decide)) (ehRowMem.mpr h₀) (ehRowMem.mpr h₁)
  intro h₀ h₁
  exact Finset.disjoint_left.mp
    (h.2.1 3 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold ehOpp;decide)) (ehRowMem.mpr h₀) (ehRowMem.mpr h₁)

private theorem ehNoDouble {f : ℤ → ℤ → Fin 5} (h : ehFive f) (hm : ∀ t, ehValid (ehMat f t))
    {T t : ℤ} {a : Fin 5} (ha : ehEnds T f a) (ht : t ≤ T)
    (h₁ : f 1 t=a) (h₃ : f 3 t=a) : False := by
  have hi : ∀ k : ℕ, f 1 (t+2*k)=a ∧ f 3 (t+2*k)=a := by
    intro k
    induction k with
    | zero => simpa using And.intro h₁ h₃
    | succ k ih =>
      rw [show t+2*↑(k+1:ℕ)=t+2*k+2 by omega]
      exact ehDouble h hm ih.1 ih.2
  have he := (hi ((T-t)/2).toNat).2
  rcases (show t+2*↑((T-t)/2).toNat=T ∨ t+2*↑((T-t)/2).toNat=T-1 by omega) with h'|h'
  · rw [h'] at he
    exact (ehAround h T a).2 (.inl he) (.inl ha.2.1)
  rw [h'] at he
  exact (ehAround h (T-1) a).2 (.inl he) (.inr (by simpa using ha.2.1))

private theorem ehCrossForward {f : ℤ → ℤ → Fin 5} (h : ehFive f)
    {T t : ℤ} {a : Fin 5} (ha : ehEnds T f a)
    (ht : 0 ≤ t ∧ t ≤ T-2 ∧ t%2=0)
    (h₁ : f 3 t=a) (h₂ : f 1 (t+1)=a) :
    t+2 ≠ T ∧ f 3 (t+2)=a ∧ (t+3 < T → f 1 (t+3)=a) := by
  have h₃ : f 3 (t+2)=a := by
    have hm := ehMate1 h (t+1) (.inl h₂)
    rw [show t+1+1=t+2 by omega] at hm
    rcases hm with h'|h'
    · exact h'.resolve_left (fun he => h.1 3 t (by decide) (by decide) (h₁.trans he.symm))
    have hv := (ha.2.2 (t+1) (by omega) (by omega) (by omega)).2
    exact ((h.2.2.2 t).2.2 (h₁.trans (h'.resolve_left hv).symm)).elim
  refine ⟨fun h' => (ehAround h (t+2) a).2 (.inl h₃) (.inl (by rw [h'];exact ha.2.1)),
    h₃,?_⟩
  intro ht'
  have hm := ehMate3 h (t+2) (.inl h₃)
  rw [show t+2+1=t+3 by omega] at hm
  rcases hm with h'|h'
  · have hv := (ha.2.2 (t+3) (by omega) ht' (by omega)).1
    exact ((ehAround h (t+1) a).1 (.inr (by rw [show t+1+1=t+2 by omega];exact h'.resolve_right hv)) (.inl h₂)).elim
  exact h'.resolve_left (fun he => h.1 1 (t+1) (by decide) (by decide)
    (by rw [show t+1+1=t+2 by omega,h₂,he]))

private theorem ehCrossBack {f : ℤ → ℤ → Fin 5} (h : ehFive f)
    {T t : ℤ} {a : Fin 5} (ha : ehEnds T f a)
    (ht : 0 ≤ t ∧ t ≤ T-2 ∧ t%2=0)
    (h₁ : f 1 t=a) (h₂ : f 3 (t+1)=a) :
    t ≠ 0 ∧ f 1 (t-2)=a ∧ f 3 (t-1)=a := by
  have h₀ : t ≠ 0 := fun h' => (ehAround h t a).1
    (.inl (by rw [h'];exact ha.1)) (.inl h₁)
  have hv := ha.2.2 (t-1) (by omega) (by omega) (by omega)
  have h₃ : f 3 (t-1)=a := by
    have hm := ehMate1 h (t-1) (a:=a) (.inr (by simpa using h₁))
    rw [sub_add_cancel] at hm
    rcases hm with hm|hm
    · exact hm.resolve_right (fun he => h.1 3 t (by decide) (by decide) (he.trans h₂.symm))
    exact ((ehAround h t a).2 (.inr h₂) (.inl (hm.resolve_left hv.2))).elim
  refine ⟨h₀,?_,h₃⟩
  have hm := ehMate3 h (t-2) (a:=a) (.inr (by rw [show t-2+1=t-1 by omega];exact h₃))
  rw [show t-2+1=t-1 by omega] at hm
  rcases hm with hm|hm
  · exact ((h.2.2.2 (t-2)).1 (by rw [sub_add_cancel,h₁,hm.resolve_right hv.1])).elim
  exact hm.resolve_right (fun he => h.1 1 (t-1) (by decide) (by decide)
    (by rw [sub_add_cancel,h₁,he]))

private theorem ehObstruction {f : ℤ → ℤ → Fin 5} (h : ehFive f)
    (hm : ∀ t, ehValid (ehMat f t)) {T t : ℤ} {a : Fin 5}
    (ha : ehEnds T f a) (hT : T%2=0) (ht : 0 ≤ t ∧ t ≤ T-2 ∧ t%2=0)
    (h₁ : f 1 t=a ∨ f 1 (t+1)=a) (h₃ : f 3 t=a ∨ f 3 (t+1)=a) : False := by
  rcases h₁ with h₁|h₁ <;> rcases h₃ with h₃|h₃
  · exact ehNoDouble h hm ha (by omega) h₁ h₃
  · have hb : ∀ k : ℕ, 2*(k:ℤ) ≤ t → f 1 (t-2*k)=a ∧ f 3 (t-2*k+1)=a := by
      intro k
      induction k with
      | zero => intro _;simpa using And.intro h₁ h₃
      | succ k ih =>
        intro hk
        specialize ih (by omega)
        have h' := ehCrossBack h ha (by omega) ih.1 ih.2
        rw [show t-2*↑(k+1:ℕ)=t-2*k-2 by omega,show t-2*k-2+1=t-2*k-1 by omega]
        exact h'.2
    have h' := hb (t/2).toNat (by omega)
    exact (ehCrossBack h ha (by omega) h'.1 h'.2).1 (by omega)
  · have hf : ∀ k : ℕ, t+2*(k:ℤ) ≤ T-2 → f 3 (t+2*k)=a ∧ f 1 (t+2*k+1)=a := by
      intro k
      induction k with
      | zero => intro _;simpa using And.intro h₃ h₁
      | succ k ih =>
        intro hk
        specialize ih (by omega)
        have h' := ehCrossForward h ha (by omega) ih.1 ih.2
        rw [show t+2*↑(k+1:ℕ)=t+2*k+2 by omega,show t+2*k+2+1=t+2*k+3 by omega]
        exact ⟨h'.2.1,h'.2.2 (by omega)⟩
    have h' := hf ((T-2-t)/2).toNat (by omega)
    exact (ehCrossForward h ha (by omega) h'.1 h'.2).1 (by omega)
  exact ehNoDouble h hm ha (by omega) h₁ h₃

private def ehGridAt (T i : ℤ) (g : ℤ → Fin 5) (r t : ℤ) : Fin 5 := g (i+t+r*T)

private theorem ehGridPanel {T : ℤ} (g : ℤ → Fin 5) (i t : ℤ) :
    ehMat (ehGridAt T i g) t = ehPanel T g (i+t) := by
  funext x
  unfold ehMat ehGridAt ehPanel ehSpot
  congr 1
  ring

private theorem ehGridEnds {T i : ℤ} {g : ℤ → Fin 5}
    (h : ehGood 5 T) (hg : ehModel T g) :
    ehEnds T (ehGridAt T i g) (g i) := by
  refine ⟨by simp [ehGridAt],hg.1 _ _ (Int.modEq_iff_dvd.mpr ⟨-1,by unfold ehP;norm_num;ring⟩),?_⟩
  intro t ht ht' ho
  have he : ehP 5 T=5*T := by simp [ehP]
  have h' := h.2
  unfold ehGridAt
  constructor
  · exact fun h => hg.2 i _ (.inl (by unfold ehSmall;omega)) h.symm
  exact fun h => ehForward hg (x:=i) (.inl (by unfold ehSmall;rw [he];omega)) h.symm

private theorem ehGridFive {T i : ℤ} {g : ℤ → Fin 5}
    (h : ehGood 5 T) (hg : ehModel T g) : ehFive (ehGridAt T i g) := by
  refine ehFiveOfMat (fun t => by rw [ehGridPanel];exact ehValidModel h hg _) ?_
  have hc : ehC 5 T=T+2 := by unfold ehC;norm_num;ring
  intro t
  unfold ehGridAt
  exact ⟨hg.2 _ _ (.inr (by rw [hc];omega)),hg.2 _ _ (.inr (by rw [hc];omega)),
    hg.2 _ _ (.inr (by rw [hc];omega))⟩

private theorem ehNearFive {T i t : ℤ} {g : ℤ → Fin 5} (h : ehGood 5 T) (hg : ehModel T g)
    (ht : 0 ≤ t ∧ t ≤ T-2 ∧ t%2=0) :
    g (i+t)=g i ∨ g (i-T+t)=g i := by
  have hv := ehValidModel h hg (i+t)
  obtain ⟨u,v,hne,hu,hw⟩ := ehPair h.1 hv (g i)
  rcases ehLocal h hg ht u hu with he|he
  · exact he
  rcases ehLocal h hg ht v hw with he'|he'
  · exact he'
  have h₁ := hv u v hne (hu.trans hw.symm)
  let f := ehGridAt T i g
  have h₂ : ∀ w, ehPanel T g (i+t) w = g i →
      f (↑w.1.val) t = g i ∨ f (↑w.1.val) (t+1)=g i := by
    intro w h'
    rw [← ehGridPanel] at h'
    unfold ehMat at h'
    rcases (show w.2.val=0 ∨ w.2.val=1 by omega) with e|e
    · exact .inl (by simpa [e] using h')
    exact .inr (by simpa [e] using h')
  have h₃ := h₂ u hu
  have h₄ := h₂ v hw
  have h₅ := ehObstruction (ehGridFive (i:=i) h hg)
    (fun s => by rw [ehGridPanel];exact ehValidModel h hg _) (ehGridEnds h hg) h.2.2 ht
  rcases (show ((u.1.val:ℤ)=1 ∧ (v.1.val:ℤ)=3) ∨
      ((v.1.val:ℤ)=1 ∧ (u.1.val:ℤ)=3) by omega) with h'|h'
  · rw [h'.1] at h₃
    rw [h'.2] at h₄
    exact (h₅ h₃ h₄).elim
  rw [h'.1] at h₄
  rw [h'.2] at h₃
  exact (h₅ h₄ h₃).elim

private theorem ehLocalHits {q : ℕ} {T i t : ℤ} {g : ℤ → Fin q} (h : ehGood q T) (hg : ehModel T g)
    (ht : 0 ≤ t ∧ t ≤ T-2 ∧ t%2=0) :
    g (i+t)=g i ∨ g (i-T+t)=g i := by
  by_cases h' : q=5
  · subst q
    exact ehNearFive h hg ht
  exact ehExceptFive h h' hg ht

/- From the clean segment to a forced phase change. -/
private def ehDist (q : ℕ) (T d : ℤ) : Prop :=
  ehSmall T d ∨ ehLong q T d ∨ ehLong q T (1-d)

private def ehHonest {q : ℕ} (n T : ℤ) (c : ℤ → Fin q) (U : ℤ → Prop) : Prop :=
  (∀ x, c (x+n)=c x) ∧
  ∀ x y, 0 < y-x → y-x < n → ehDist q T (y-x) → c x=c y → U x ∧ U y

private theorem ehAnyRing {q n : ℕ} {T x y : ℤ} (a : ZMod n)
    (hn : (n:ℤ) ≡ 1 [ZMOD ehP q T]) (h₀ : 0 < y-x) (h₁ : y-x < n)
    (hd : ehDist q T (y-x)) : ehRing q T (a+(x:ZMod n)) (a+(y:ZMod n)) := by
  rcases hd with hd|hd|⟨s,hs,hs',he⟩
  · exact .inl ⟨_,h₀,h₁,.inl hd,by push_cast;ring⟩
  · exact .inl ⟨_,h₀,h₁,.inr hd,by push_cast;ring⟩
  refine .inr ⟨(n:ℤ)-(y-x),by omega,by omega,
    .inr ⟨s,hs,hs', (hn.sub_right (y-x)).trans he⟩,?_⟩
  push_cast
  rw [ZMod.natCast_self]
  ring

private theorem ehHonestOf {q n : ℕ} {T : ℤ} (a : ZMod n)
    (hn : (n:ℤ) ≡ 1 [ZMOD ehP q T])
    (c : ZMod n → Fin q) (E : Finset (ZMod n × ZMod n))
    (he : ∀ x y, ehRing q T x y → c x=c y → (x,y) ∈ E) :
    ehHonest n T (fun t => c (a+t)) (fun t => a+t ∈ E.image Prod.fst) := by
  constructor
  · intro x
    simp
  intro x y hx hy hd hxy
  have ha := ehAnyRing a hn hx hy hd
  exact ⟨Finset.mem_image.mpr ⟨_,he _ _ ha hxy,rfl⟩,
    Finset.mem_image.mpr ⟨_,he _ _ (Or.symm ha) hxy.symm,rfl⟩⟩

private theorem ehCloseDist {q : ℕ} {T d : ℤ} (h : ehGood q T) (hd : ehClose q T d) :
    0 < d ∧ ehDist q T d := by
  have h₀ := ehFacts h
  have ht := h.2.1
  rcases hd with (h'|h')|⟨h₁,h₂,h₃⟩
  · exact ⟨h'.1,.inl h'⟩
  · exact ⟨by omega,.inr (.inl ⟨d,h'.1,h'.2,.rfl⟩)⟩
  have hq := h.1
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ (q:ℤ)/2-1 by omega) (show 0 ≤ T by omega)
  rw [one_mul] at h₄
  exact ⟨by omega,.inr (.inr ⟨1-d+ehP q T,by omega,by unfold ehC;omega,
    Int.modEq_iff_dvd.mpr ⟨1,by ring⟩⟩)⟩

private theorem ehSwitch {q : ℕ} {c g : ℤ → Fin q} {a b : ℤ}
    (hab : a < b) (ha : c a=g a) (hb : c b=g (b-1))
    (hc : ∀ i, a ≤ i → i ≤ b → c i=g i ∨ c i=g (i-1)) :
    ∃ i, a ≤ i ∧ i < b ∧ c i=g i ∧ c (i+1)=g i := by
  by_contra! h
  have hi : ∀ k : ℕ, a+k ≤ b → c (a+k)=g (a+k) := by
    intro k
    induction k with
    | zero => intro _;simpa
    | succ k ih =>
      intro hk
      rcases hc (a+↑(k+1:ℕ)) (by omega) hk with h'|h'
      · exact h'
      exact (h (a+k) (by omega) (by omega) (ih (by omega))
        (by rw [show a+↑(k+1:ℕ)=a+k+1 by omega,add_sub_cancel_right] at h';exact h')).elim
  have hh := hi (b-1-a).toNat (by omega)
  rw [show a+↑(b-1-a).toNat=b-1 by omega] at hh
  exact h (b-1) (by omega) (by omega) hh (by rwa [sub_add_cancel])

private theorem ehGlobal {q : ℕ} {n T : ℤ} {c : ℤ → Fin q} {U : ℤ → Prop}
    (h : ehGood q T) (hn : n ≡ 1 [ZMOD ehP q T]) (hN : 2*ehP q T < n)
    (hh : ehHonest n T c U) (hu : ∀ x, 0 ≤ x → x < 2*ehP q T → ¬U x) :
    ∃ (g : ℤ → Fin q) (i : ℤ), ehModel T g ∧ 2*ehP q T -1 ≤ i ∧ i < n ∧
      c i=g i ∧ c (i+1)=g i ∧
      ∀ x, 0 ≤ x → x < n+ehP q T → c x=g x ∨ c x=g (x-1) := by
  have h₀ := ehFacts h
  have hc : ∀ x y, 0 ≤ x → y < 2*ehP q T → ehClose q T (y-x) → c x ≠ c y := by
    intro x y hx hy hd he
    obtain ⟨h₁,h₂⟩ := ehCloseDist h hd
    exact hu x hx (by omega) (hh.2 x y h₁ (by omega) h₂ he).1
  obtain ⟨g,hg,hc'⟩ := ehModelExists h hc
  have he : ∀ x, n ≤ x → x < n+ehP q T → c x=g (x-1) := by
    intro x hx hx'
    have h₁ := hh.1 (x-n)
    rw [sub_add_cancel] at h₁
    exact h₁.trans ((hc' (x-n) (by omega) (by omega)).trans (hg.1 _ _ (hn.sub_left x)))
  have hp : ∀ x, 0 ≤ x → x < n+ehP q T → c x=g x ∨ c x=g (x-1) := by
    intro x hx hx'
    by_cases h₁ : x < 2*ehP q T
    · exact .inl (hc' x hx h₁)
    by_cases h₂ : n ≤ x
    · exact .inr (he x h₂ hx')
    apply ehChoice h _ hg
    intro y hd he'
    have h₃ := Int.emod_nonneg y h₀.2.2.2.ne'
    have h₄ := Int.emod_lt_of_pos y h₀.2.2.2
    have h₅ := (hc' _ h₃ (by omega)).trans ((hg.1 _ _ (Int.mod_modEq y _)).trans he')
    exact hu _ h₃ (by omega) (hh.2 _ _ (by omega) (by omega) (.inr hd) h₅).1
  obtain ⟨i,hi,hi',ha,hb⟩ := ehSwitch (a:=2*ehP q T-1) (b:=n)
    (by omega) (hc' _ (by omega) (by omega)) (he _ le_rfl (by omega))
    (fun x hx hx' => hp x (by omega) (by omega))
  exact ⟨g,i,hg,hi,hi',ha,hb,hp⟩

/- Two clean intervals of length six at the phase change. -/
private theorem ehMissing {V : Type} {b : ℕ} (U : Finset V) (hU : U.card ≤ b)
    (f : V → ℤ) : ∃ i : ℤ, 0 ≤ i ∧ i ≤ b ∧ ∀ v ∈ U, f v ≠ i := by
  let S := U.image (fun v => (f v).toNat)
  have h : S.card < (Finset.range (b+1)).card := by
    rw [Finset.card_range]
    exact Finset.card_image_le.trans_lt (by omega)
  obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  rw [Finset.mem_range] at hi
  exact ⟨i,by omega,by omega,fun v hv h => hi' (Finset.mem_image.mpr ⟨v,hv,by simp [h]⟩)⟩

private theorem ehBlock {n b : ℕ} [NeZero n] (U : Finset (ZMod n)) (hU : U.card ≤ b)
    {L : ℤ} (hl : 0 < L) (hn : L*((b:ℤ)+1) ≤ n) :
    ∃ a : ZMod n, ∀ t : ℤ, 0 ≤ t → t < L → a+(t:ZMod n) ∉ U := by
  obtain ⟨i,hi,hi',hf⟩ := ehMissing U hU (fun v => (v.val:ℤ)/L)
  refine ⟨↑(L*i),?_⟩
  intro t ht ht' h
  have h₁ := mul_nonneg hl.le hi
  have h₂ := mul_le_mul_of_nonneg_left hi' hl.le
  rw [mul_add,mul_one] at hn
  have h₃ := hf _ h
  rw [← Int.cast_add,ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)] at h₃
  have h₄ := Int.emod_add_mul_ediv (L*i+t) L
  have h₅ : L*i+t ≡ t [ZMOD L] := Int.modEq_iff_dvd.mpr ⟨-i,by ring⟩
  rw [h₅.eq,Int.emod_eq_of_lt ht ht'] at h₄
  exact h₃ (mul_left_cancel₀ hl.ne' (by omega))

private theorem ehFree {n b : ℕ} [NeZero n] (U : Finset (ZMod n)) (hU : U.card ≤ b)
    (a : ZMod n) (i : ℤ) {T : ℤ} (ht : 6*((b:ℤ)+1) ≤ T) (hn : 2*T ≤ n) :
    ∃ u : ℤ, 0 ≤ u ∧ u ≤ T-6 ∧ u%2=0 ∧
      ∀ t, u ≤ t → t ≤ u+5 → a+(↑(i+t):ZMod n) ∉ U ∧ a+(↑(i-T+t):ZMod n) ∉ U := by
  let A := a + (↑(i-T):ZMod n)
  obtain ⟨l,hl,hl',hf⟩ := ehMissing U hU (fun v => ((↑(v-A).val:ℤ)%T)/6)
  refine ⟨6*l,by omega,by omega,by omega,?_⟩
  intro t h₀ h₁
  have hh : ∀ d : ℤ, 0 ≤ d → d < 2*T → d%T=t → A+(d:ZMod n) ∉ U := by
    intro d hd hd' he hv
    have h := hf _ hv
    rw [add_sub_cancel_left,ZMod.val_intCast,Int.emod_eq_of_lt hd (by omega),he] at h
    omega
  have h₂ : a+(↑(i+t):ZMod n) = A+(↑(T+t):ZMod n) := by unfold A;push_cast;ring
  have h₃ : a+(↑(i-T+t):ZMod n) = A+(↑t:ZMod n) := by unfold A;push_cast;ring
  have h₄ := Int.emod_eq_of_lt (show 0 ≤ t by omega) (show t < T by omega)
  rw [h₂,h₃]
  exact ⟨hh _ (by omega) (by omega) ((show T+t ≡ t [ZMOD T] from Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩).eq.trans h₄),
    hh _ (by omega) (by omega) h₄⟩

private theorem ehShortConflict {q : ℕ} {n T : ℤ} {c : ℤ → Fin q} {U : ℤ → Prop}
    (h : ehGood q T) (hN : T+1 < n) (hh : ehHonest n T c U) {x y : ℤ}
    (hd : 0 < y-x ∧ y-x ≤ T+1 ∧ (y-x)%2=1) (he : c x=c y) : U x ∧ U y := by
  apply hh.2 x y hd.1 (by omega) _ he
  by_cases h' : y-x < T
  · exact .inl ⟨hd.1,h',hd.2.2⟩
  have hq := h.1
  have h₁ := ehCloseDist h (d:=y-x) (.inl
    (ehRowGap (j:=1) h (by omega) (by rw [one_mul];omega)))
  exact h₁.2

private theorem ehForced {q : ℕ} {n T : ℤ} {c : ℤ → Fin q} {U : ℤ → Prop}
    (h : ehGood q T) (hN : T+1 < n) (hh : ehHonest n T c U) {i x : ℤ}
    (hi : c i=c (i+1)) (hx : i-T ≤ x ∧ x < i+T) (he : c x=c i) : U x := by
  have h₀ : ∀ y, c x=c y → -T-1 ≤ y-x → y-x ≤ T+1 → (y-x)%2=1 → U x := by
    intro y hy h₁ h₂ h₃
    rcases lt_or_ge x y with h'|h'
    · exact (ehShortConflict h hN hh (by omega) hy).1
    exact (ehShortConflict h hN hh (by omega) hy.symm).2
  by_cases h' : (i-x)%2=1
  · exact h₀ i he (by omega) (by omega) h'
  exact h₀ (i+1) (he.trans hi) (by omega) (by omega) (by omega)

private theorem ehTrapped {q : ℕ} {n T : ℤ} {c g : ℤ → Fin q} {U : ℤ → Prop}
    (h : ehGood q T) (hN : T+1 < n) (hh : ehHonest n T c U)
    (hp : ∀ x, 0 ≤ x → x < n+ehP q T → c x=g x ∨ c x=g (x-1))
    {i j k : ℤ} (hi : 2*ehP q T-1 ≤ i ∧ i < n)
    (ha : c i=g i) (hb : c (i+1)=g i)
    (hj : i-T ≤ j) (hk : k+1 < i+T) (hjk : j+2 ≤ k)
    (hu : ∀ x, j ≤ x → x ≤ k+1 → ¬U x)
    (he : g j=g i) (he' : g k=g i) : False := by
  have h₀ := ehFacts h
  have ht := h.2.1
  have h₁ : ∀ x, j ≤ x → x ≤ k+1 → c x ≠ g i :=
    fun x hx hx' h' => hu x hx hx'
      (ehForced h hN hh (ha.trans hb.symm) (by omega) (h'.trans ha.symm))
  have h₂ : c (j+1)=g (j+1) := by
    rcases hp (j+1) (by omega) (by omega) with h'|h'
    · exact h'
    exact (h₁ (j+1) (by omega) (by omega) (by rw [h',add_sub_cancel_right,he])).elim
  have h₃ := (hp k (by omega) (by omega)).resolve_left
    (fun h' => h₁ k (by omega) (by omega) (h'.trans he'))
  obtain ⟨x,hx,hx',h₄,h₅⟩ := ehSwitch (by omega) h₂ h₃
    (fun x hx hx' => hp x (by omega) (by omega))
  exact hu x (by omega) (by omega)
    (ehShortConflict h hN hh (by omega) (h₄.trans h₅.symm)).1

private theorem ehThree {A B : ℤ → Prop}
    (h : ∀ x, 0 ≤ x → x ≤ 4 → x%2=0 → A x ∨ B x)
    (ha : ∀ x y, 0 ≤ x → x+2 ≤ y → y ≤ 4 → A x → A y → False)
    (hb : ∀ x y, 0 ≤ x → x+2 ≤ y → y ≤ 4 → B x → B y → False) : False := by
  have h₀ := h 0 (by decide) (by decide) (by decide)
  have h₂ := h 2 (by decide) (by decide) (by decide)
  have h₄ := h 4 (by decide) (by decide) (by decide)
  rcases h₀ with h₀|h₀
  · have he := h₂.resolve_left (ha 0 2 (by decide) (by decide) (by decide) h₀)
    exact h₄.elim (ha 0 4 (by decide) (by decide) (by decide) h₀)
      (hb 2 4 (by decide) (by decide) (by decide) he)
  have he := h₂.resolve_right (hb 0 2 (by decide) (by decide) (by decide) h₀)
  exact h₄.elim (ha 2 4 (by decide) (by decide) (by decide) he)
    (hb 0 4 (by decide) (by decide) (by decide) h₀)

private theorem ehHard {q n b : ℕ} [NeZero n] {T : ℤ}
    (h : ehGood q T) (ht : 6*((b:ℤ)+1) ≤ T)
    (hn : (n:ℤ) ≡ 1 [ZMOD ehP q T]) (hN : 2*ehP q T < n)
    (hl : 2*ehP q T*((b:ℤ)+1) ≤ n) :
    ecHard (ehRing q T (n:=n)) q b := by
  intro c E hE he
  let U := E.image Prod.fst
  have hU : U.card ≤ b := Finset.card_image_le.trans hE
  have h₀ := ehFacts h
  obtain ⟨a,ha⟩ := ehBlock U hU (L:=2*ehP q T) (by omega) hl
  have hh := ehHonestOf a hn c E he
  obtain ⟨g,i,hg,hi,hi',h₁,h₂,hp⟩ := ehGlobal h hn hN hh ha
  obtain ⟨u,hu,hu',hu'',hv⟩ := ehFree U hU a i ht (by omega)
  have h₃ : T+1 < n := by omega
  apply ehThree (A:=fun x => g (i+(u+x))=g i) (B:=fun x => g (i-T+(u+x))=g i)
  · intro x hx hx' hx''
    exact ehLocalHits h hg (by omega)
  · intro x y hx hxy hy h₄ h₅
    refine ehTrapped h h₃ hh hp ⟨hi,hi'⟩ h₁ h₂ (by omega) (by omega) (by omega) ?_ h₄ h₅
    intro z hz hz'
    have hv' := (hv (z-i) (by omega) (by omega)).1
    rwa [add_sub_cancel] at hv'
  intro x y hx hxy hy h₄ h₅
  refine ehTrapped h h₃ hh hp ⟨hi,hi'⟩ h₁ h₂ (by omega) (by omega) (by omega) ?_ h₄ h₅
  intro z hz hz'
  have hv' := (hv (z-(i-T)) (by omega) (by omega)).2
  rwa [add_sub_cancel] at hv'

/- An arithmetic progression of orders for every q at least four. -/
private theorem ehOrders {q n r m : ℕ} (hq : 4 ≤ q) (hm : 3*(2*r+1) ≤ m)
    (hn : n ≡ 1 [MOD 2*q*m]) (hl : 4*q*m*(2*r+1)+1 ≤ n) :
    ∃ (V : Type u) (G : SimpleGraph V), Nat.card V=n ∧ G.IsErdos944 (q+1) r := by
  let T := 2*(m:ℤ)
  have h : ehGood q T := by unfold ehGood T;omega
  have h₀ : 6*((↑(2*r:ℕ):ℤ)+1) ≤ T := by unfold T;omega
  have h₁ : ehP q T = ↑(2*q*m:ℕ) := by unfold ehP T;push_cast;ring
  have ha : 2*ehP q T*((↑(2*r:ℕ):ℤ)+1)+1 ≤ (n:ℤ) := by
    rw [show 2*ehP q T*((↑(2*r:ℕ):ℤ)+1)+1=↑(4*q*m*(2*r+1)+1:ℕ) by
      unfold ehP T;push_cast;ring]
    exact_mod_cast hl
  have hb : (n:ℤ) ≡ 1 [ZMOD ehP q T] := by
    rw [h₁]
    simpa using Int.natCast_modEq_iff.mpr hn
  have hc := ehFacts h
  have hd := le_mul_of_one_le_right (show 0 ≤ 2*ehP q T by omega)
    (show 1 ≤ (↑(2*r:ℕ):ℤ)+1 by omega)
  have : NeZero n := ⟨by omega⟩
  obtain ⟨G,hG⟩ := ecLiftG.{u} ehNoLoop (ehPuncture h hb)
    (ehHard h h₀ hb (by omega) (by omega))
  exact ⟨_,G,by rw [Nat.card_eq_fintype_card,Fintype.card_ulift,ZMod.card],hG⟩

private theorem ehHigher {q : ℕ} (hq : 4 ≤ q) (r : ℕ) :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 (q+1) r := by
  have hn : 12*q*(2*r+1)^2+1 ≡ 1 [MOD 2*q*(3*(2*r+1))] := by
    have h : 2*q*(3*(2*r+1)) ∣ 12*q*(2*r+1)^2 := ⟨2*(2*r+1),by ring⟩
    simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_right 1
  obtain ⟨V,G,_,hG⟩ := ehOrders.{u} hq (r:=r) le_rfl hn (by exact le_of_eq (by ring))
  exact ⟨V,G,hG⟩

theorem Opn.erdos_944 :
    ∀ k ≥ 4, ∀ r ≥ 1, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r := by
  intro k hk r _
  rcases eq_or_lt_of_le hk with h|h
  · subst k
    obtain ⟨n,_,G,hG⟩ := ecFourBounded.{u} r
    exact ⟨_,G,hG⟩
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact ehHigher (by omega : 4 ≤ q) r
