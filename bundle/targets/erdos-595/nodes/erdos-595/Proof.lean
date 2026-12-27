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
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Erdős problem 595: **Erdős Problem 595 (\$250)**: Is there an infinite graph $G$ which contains no $K_4$ and is not the union of countably many triangle-free graphs? — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/595.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open SimpleGraph Set
open Erdos595

/- Independent formalization following toktatop, "A candidate solution to
Erdős problem 595", review draft 2 (December 2026), §§2–8,
https://github.com/Toktatop/erdos-595/blob/349a97792b26a78e7a50122398dea03cb79250ec/Paper/Erdos595-toktatop.md .
We only homogenize three truth values. The final branches directly select
a star. A single well-ordered traversal of padded histories suffices. -/

private theorem eRec {J : Type} [LinearOrder J] [WellFoundedLT J] {B : J → Sort*}
    (F : ∀ i, (∀ j, j < i → B j) → B i) :
    ∃ f : ∀ i, B i, ∀ i, f i = F i (fun j _ => f j) := by
  exact ⟨wellFounded_lt.fix F,fun i => WellFounded.fix_eq _ _ _⟩

private theorem eHuge (A : Type) :
    ∃ (I : Type) (_ : LinearOrder I), WellFoundedLT I ∧ ∀ g : I → A, ¬Function.Injective g := by
  obtain ⟨o,wf⟩ := exists_wellFoundedLT (Set A)
  exact ⟨Set A,o,wf,Function.cantor_injective⟩

/-- An earlier segment can be chosen while retaining the observations of a single
last point. Indices in the target order need not be countable. -/
private theorem eTail (J A : Type) [LinearOrder J] [WellFoundedLT J] :
    ∃ (I : Type) (_ : LinearOrder I), WellFoundedLT I ∧
      ∀ T : ∀ i : J, (∀ j, j < i → I) → I → A,
        ∃ (f : J → I) (u : I), StrictMono f ∧
          ∀ i, T i (fun j _ => f j) (f i) = T i (fun j _ => f j) u := by
  classical
  obtain ⟨I,ord,wf,nin⟩ := eHuge (J → Prop × A)
  refine ⟨I,ord,wf,?_⟩
  intro T
  let candidates (u : I) (i : J) (p : ∀ j, j < i → I) : Set I :=
    {z | T i p z = T i p u ∧ ∀ j (h : j < i), p j h < u → p j h < z}
  have self (u : I) (i : J) (p : ∀ j, j < i → I) : u ∈ candidates u i p :=
    ⟨rfl,fun _ _ e => e⟩
  have wfI : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
  have ext (u : I) : ∃ f : J → I, ∀ i,
      f i ∈ candidates u i (fun j _ => f j) ∧
        ∀ z ∈ candidates u i (fun j _ => f j), f i ≤ z := by
    obtain ⟨f,hf⟩ := eRec (B := fun _ : J => I)
      (fun i p => wfI.min (candidates u i p) ⟨u,self u i p⟩)
    refine ⟨f,fun i => ?_⟩
    rw [hf i]
    exact ⟨wfI.min_mem _ _,fun _ hz => wfI.min_le hz⟩
  choose f hf using ext
  let recd (u : I) (i : J) := (f u i < u,T i (fun j _ => f u j) u)
  have bad := nin recd
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨u,v,eq,ne⟩ := bad
  have bits (i : J) : f u i < u ↔ f v i < v :=
    Iff.of_eq (congrArg Prod.fst (congrFun eq i))
  have same (i : J) : f u i = f v i := by
    refine (wellFounded_lt : WellFounded (@LT.lt J _)).induction (C := fun i => f u i = f v i) i ?_
    intro i ih
    ·
      have hp : (fun j (_ : j < i) => f u j) = (fun j (_ : j < i) => f v j) :=
        funext fun j => funext fun hj => ih j hj
      have ht : T i (fun j _ => f u j) u = T i (fun j _ => f v j) v :=
        congrArg Prod.snd (congrFun eq i)
      have ec : candidates u i (fun j _ => f u j) = candidates v i (fun j _ => f v j) := by
        ext z
        change (T i _ z = T i (fun j _ => f u j) u ∧ ∀ j, j < i → f u j < u → f u j < z) ↔
          (T i _ z = T i (fun j _ => f v j) v ∧ ∀ j, j < i → f v j < v → f v j < z)
        rw [ht,hp]
        apply and_congr_right
        intro _
        exact forall_congr' fun j => imp_congr_right fun hj =>
          imp_congr (bits j) (by rw [ih j hj])
      exact le_antisymm ((hf u i).2 _ (ec.symm ▸ (hf v i).1))
        ((hf v i).2 _ (ec ▸ (hf u i).1))
  have lt (i : J) : f u i < u := by
    by_contra hu
    have hv := mt (bits i).mpr hu
    exact ne ((le_antisymm (le_of_not_gt hu) ((hf u i).2 _ (self _ _ _))).trans
      ((same i).trans (le_antisymm ((hf v i).2 _ (self _ _ _)) (le_of_not_gt hv))))
  exact ⟨f u,u,fun i j hij => (hf u j).1.2 i hij (lt i),fun i => (hf u i).1.1⟩
private def ePad {J I : Type} [LinearOrder J] (i : J)
    (p : ∀ j, j < i → I) (u : I) (j : J) : I :=
  if h : j < i then p j h else u

private theorem eOne (J C : Type) [LinearOrder J] [WellFoundedLT J] :
    ∃ (I : Type) (_ : LinearOrder I), WellFoundedLT I ∧ ∀ a : I → C,
      ∃ (f : J → I) (c : C), StrictMono f ∧ ∀ i, a (f i) = c := by
  obtain ⟨I,o,hw,H⟩ := eTail J C
  refine ⟨I,o,hw,fun a => ?_⟩
  obtain ⟨f,u,hf,e⟩ := H (fun _ _ => a)
  exact ⟨f,a u,hf,e⟩

private theorem eTwo (J C : Type) [LinearOrder J] [WellFoundedLT J] :
    ∃ (I : Type) (_ : LinearOrder I), WellFoundedLT I ∧ ∀ a : I → I → C,
      ∃ (f : J → I) (c : C), StrictMono f ∧ ∀ i j, i < j → a (f i) (f j) = c := by
  obtain ⟨K,ok,wk,H⟩ := eOne J C
  obtain ⟨I,o,hw,G⟩ := eTail K (K → C)
  refine ⟨I,o,hw,fun a => ?_⟩
  obtain ⟨f,u,hf,e⟩ := G (fun i p z j => a (ePad i p z j) z)
  obtain ⟨g,c,hg,d⟩ := H (fun x => a (f x) u)
  refine ⟨f ∘ g,c,hf.comp hg,fun i j ij => ?_⟩
  have he := congrFun (e (g j)) (g i)
  simpa [ePad,hg ij,d] using he

private theorem eThree (J C : Type) [LinearOrder J] [WellFoundedLT J] :
    ∃ (I : Type) (_ : LinearOrder I), WellFoundedLT I ∧ ∀ a : I → I → I → C,
      ∃ (f : J → I) (c : C), StrictMono f ∧
        ∀ i j k, i < j → j < k → a (f i) (f j) (f k) = c := by
  obtain ⟨K,ok,wk,H⟩ := eTwo J C
  obtain ⟨I,o,hw,G⟩ := eTail K (K → K → C)
  refine ⟨I,o,hw,fun a => ?_⟩
  obtain ⟨f,u,hf,e⟩ := G (fun k p z i j => a (ePad k p z i) (ePad k p z j) z)
  obtain ⟨g,c,hg,d⟩ := H (fun x y => a (f x) (f y) u)
  refine ⟨f ∘ g,c,hf.comp hg,fun i j k ij jk => ?_⟩
  have he := congrFun (congrFun (e (g k)) (g i)) (g j)
  simpa [ePad,hg jk,hg (ij.trans jk),d i j ij] using he

private theorem eFour (J C : Type) [LinearOrder J] [WellFoundedLT J] :
    ∃ (I : Type) (_ : LinearOrder I), WellFoundedLT I ∧ ∀ a : I → I → I → I → C,
      ∃ (f : J → I) (c : C), StrictMono f ∧
        ∀ i j k l, i < j → j < k → k < l → a (f i) (f j) (f k) (f l) = c := by
  obtain ⟨K,ok,wk,H⟩ := eThree J C
  obtain ⟨I,o,hw,G⟩ := eTail K (K → K → K → C)
  refine ⟨I,o,hw,fun a => ?_⟩
  obtain ⟨f,u,hf,e⟩ := G (fun l p z i j k =>
    a (ePad l p z i) (ePad l p z j) (ePad l p z k) z)
  obtain ⟨g,c,hg,d⟩ := H (fun x y z => a (f x) (f y) (f z) u)
  refine ⟨f ∘ g,c,hf.comp hg,fun i j k l ij jk kl => ?_⟩
  have he := congrFun (congrFun (congrFun (e (g l)) (g i)) (g j)) (g k)
  simpa [ePad,hg kl,hg (jk.trans kl),hg (ij.trans (jk.trans kl)),d i j k ij jk] using he
private theorem eRow {A I : Type} (t : (A → Set I) → A) :
    ∃ d, ∀ Y, ∃ S, t S = d ∧ S d = Y := by
  by_contra! h
  choose y hy using h
  exact hy (t y) y rfl rfl

private def eMasked {P I : Type} [LinearOrder I] (H : P → P → Prop)
    (D : P → P → Set ℕ) (F : I → Set I → P) : Prop :=
  (∀ i j L M, H (F i L) (F j M) ↔ i < j ∧ j ∈ L) ∧
  (∀ i j, i < j → ∀ L M, D (F i L) (F j M) = D (F i L) (F j ∅))

/-- Every layer can present an arbitrary trace without changing any earlier
incoming color. Its row has one coordinate per earlier layer and mask. -/
private theorem eLayers (I : Type) [LinearOrder I] [WellFoundedLT I] :
    ∃ (P : Type) (H : P → P → Prop), (∀ x, ¬H x x) ∧
      ∀ D : P → P → Set ℕ, ∃ F : I → Set I → P, eMasked H D F := by
  classical
  obtain ⟨A,ha⟩ := eRec (B := fun _ : I => Type)
    (fun i X => ∀ (j : I) (h : j < i), (X j h → Set I) → Set ℕ)
  let Old (i : I) := ∀ (j : I), j < i → A j
  let Mask (i : I) := A i → Set I
  let P := Σ i : I, Old i × Mask i
  let u (i : I) (q : Old i) (S : Mask i) : P := ⟨i,q,S⟩
  let H (x y : P) := ∃ e : x.1 < y.1, y.1 ∈ x.2.2 (y.2.1 x.1 e)
  refine ⟨P,H,fun x h => lt_irrefl _ h.choose,?_⟩
  intro D
  let pack (i : I) : (∀ j, j < i → Mask j → Set ℕ) ≃ A i :=
    Equiv.cast (ha i).symm
  let recd (i : I) (q : Old i) (S : Mask i) : ∀ j, j < i → Mask j → Set ℕ :=
    fun j h M => D (u j (fun x e => q x (e.trans h)) M) (u i q S)
  have pick (i : I) (q : Old i) := eRow (fun S => pack i (recd i q S))
  choose next hn using pick
  obtain ⟨d,hd⟩ := eRec (B := A) next
  let old (i : I) : Old i := fun j _ => d j
  have chooseMask (i : I) (L : Set I) : ∃ S,
      pack i (recd i (old i) S) = d i ∧ S (d i) = L := by
    rw [hd i]
    exact hn i (old i) L
  choose mask packEq rowEq using chooseMask
  let F (i : I) (L : Set I) := u i (old i) (mask i L)
  refine ⟨F,?_,?_⟩
  · intro i j L M
    change (∃ _ : i < j, j ∈ mask i L (d i)) ↔ _
    rw [rowEq]
    simp
  intro i j h L M
  have er := (pack j).injective ((packEq j M).trans (packEq j ∅).symm)
  exact congrFun (congrFun (congrFun er i) h) (mask i L)
private abbrev eA := Set (Set ℕ)

private theorem eMore : ∃ (B : Type) (_ : LinearOrder B), WellFoundedLT B ∧
    Nonempty B ∧ (∀ g : B → eA, ¬Function.Injective g) ∧
      ∃ q : eA → B, Function.Injective q := by
  obtain ⟨o,h⟩ := exists_wellFoundedLT (Set eA)
  exact ⟨Set eA,o,h,⟨∅⟩,Function.cantor_injective,fun y => {y},Set.singleton_injective⟩

private def eSmall {I : Type} (L : Set I) : Prop :=
  ∃ f : I → eA, Set.InjOn f L

private def eGood {I : Type} (d : I → Set I → I → Set ℕ) (i j k : I) (L : Set I) : Prop :=
  j ∈ L ∧ k ∈ L ∧ d i L j = d i L k

private theorem eChoose {I : Type} (d : I → Set I → I → Set ℕ) :
    ∃ L : I → I → I → Set I, (∀ i j k, eSmall (L i j k)) ∧
      ∀ i j k T, eSmall T → eGood d i j k T → eGood d i j k (L i j k) := by
  classical
  have pick (i j k : I) : ∃ V, eSmall V ∧
      ∀ T, eSmall T → eGood d i j k T → eGood d i j k V := by
    by_cases ht : ∃ T, eSmall T ∧ eGood d i j k T
    · obtain ⟨T,hs,he⟩ := ht
      exact ⟨T,hs,fun _ _ _ => he⟩
    exact ⟨∅,⟨fun _ => ∅,Set.injOn_empty _⟩,fun T hs he => (ht ⟨T,hs,he⟩).elim⟩
  choose L hl he using pick
  exact ⟨L,hl,he⟩

private abbrev eBlocks (B : Type) := ℕ ×ₗ B

private def eAt {B : Type} (n : ℕ) (x : B) : eBlocks B := toLex (n,x)

private theorem eLeft {B : Type} [LinearOrder B] {i j : ℕ}
    (a b : B) (h : i < j) : eAt i a < eAt j b :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

private theorem eSame {B : Type} [LinearOrder B] (i : ℕ) {a b : B}
    (h : a < b) : eAt i a < eAt i b :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,h⟩)

private theorem eTied {B I : Type} [LinearOrder B] [LinearOrder I] (q : eA → B)
    (hq : Function.Injective q) {φ : eBlocks B → I}
    {d : I → Set I → I → Set ℕ} {L : I → I → I → Set I}
    (hl : ∀ i j k T, eSmall T → eGood d i j k T → eGood d i j k (L i j k)) (i : I) :
    ∃ j k : B, j < k ∧
      eGood d i (φ (eAt 1 j)) (φ (eAt 1 k)) (L i (φ (eAt 1 j)) (φ (eAt 1 k))) := by
  let g := fun a => φ (eAt 1 (q a))
  let T := Set.range g
  have small : eSmall T := by
    refine ⟨Function.invFun g,?_⟩
    intro x hx y hy e
    exact (Function.invFun_eq hx).symm.trans ((congrArg g e).trans (Function.invFun_eq hy))
  have no := Function.cantor_injective (fun a => d i T (g a))
  unfold Function.Injective at no
  push Not at no
  obtain ⟨a,b,e,ne⟩ := no
  rcases lt_or_gt_of_ne (hq.ne ne) with ab|ba
  · exact ⟨q a,q b,ab,hl i _ _ T small ⟨⟨a,rfl⟩,⟨b,rfl⟩,e⟩⟩
  exact ⟨q b,q a,ba,hl i _ _ T small ⟨⟨b,rfl⟩,⟨a,rfl⟩,e.symm⟩⟩

private def eTest {I : Type} (d : I → Set I → I → Set ℕ)
    (L : I → I → I → Set I) (i j k l : I) : Prop × Prop × Prop :=
  (eGood d i j k (L i j k),j ∈ L i k l,k ∈ L i j l)

private theorem eOmit {B I : Type} [LinearOrder B] [LinearOrder I]
    (no : ∀ g : B → eA, ¬Function.Injective g)
    {φ : eBlocks B → I} (hf : StrictMono φ) (n : ℕ) {T : Set I} (ht : eSmall T) :
    ¬∀ y, φ (eAt n y) ∈ T := by
  obtain ⟨g,hg⟩ := ht
  intro h
  apply no (fun y => g (φ (eAt n y)))
  intro x y e
  exact congrArg (fun w : eBlocks B => (ofLex w).2) (hf.injective (hg (h x) (h y) e))
/-- A common target later than the entire shift block permits just two
incidence tests. The homogeneous colors record no actual edge colors. -/
private theorem eCalibrate {B I : Type} [LinearOrder B] [LinearOrder I]
    (z : B) (q : eA → B) (hq : Function.Injective q)
    (no : ∀ g : B → eA, ¬Function.Injective g)
    {φ : eBlocks B → I} (hf : StrictMono φ) {d : I → Set I → I → Set ℕ}
    {L : I → I → I → Set I} (hs : ∀ i j k, eSmall (L i j k))
    (hl : ∀ i j k T, eSmall T → eGood d i j k T → eGood d i j k (L i j k))
    {c : Prop × Prop × Prop}
    (hom : ∀ i j k l : eBlocks B, i < j → j < k → k < l →
      eTest d L (φ i) (φ j) (φ k) (φ l) = c) :
    c.1 ∧ ¬c.2.1 ∧ ¬c.2.2 := by
  obtain ⟨j,k,jk,tie⟩ := eTied (φ := φ) q hq hl (φ (eAt 0 z))
  have first := hom (eAt 0 z) (eAt 1 j) (eAt 1 k) (eAt 2 z)
    (eLeft _ _ (by decide)) (eSame _ jk) (eLeft _ _ (by decide))
  refine ⟨Eq.mp (congrArg Prod.fst first) tie,?_,?_⟩
  · intro bit
    apply eOmit no hf 1 (hs (φ (eAt 0 z)) (φ (eAt 2 z)) (φ (eAt 4 z)))
    intro y
    have eq := hom (eAt 0 z) (eAt 1 y) (eAt 2 z) (eAt 4 z)
      (eLeft _ _ (by decide)) (eLeft _ _ (by decide)) (eLeft _ _ (by decide))
    rw [← eq] at bit
    exact bit
  intro bit
  apply eOmit no hf 3 (hs (φ (eAt 0 z)) (φ (eAt 2 z)) (φ (eAt 4 z)))
  intro y
  have eq := hom (eAt 0 z) (eAt 2 z) (eAt 3 y) (eAt 4 z)
    (eLeft _ _ (by decide)) (eLeft _ _ (by decide)) (eLeft _ _ (by decide))
  rw [← eq] at bit
  exact bit

private theorem eClean {B I : Type} [LinearOrder B] [LinearOrder I]
    (z : B) {φ : eBlocks B → I} {d : I → Set I → I → Set ℕ}
    {L : I → I → I → Set I} {c : Prop × Prop × Prop}
    (hom : ∀ i j k l : eBlocks B, i < j → j < k → k < l →
      eTest d L (φ i) (φ j) (φ k) (φ l) = c)
    (bits : c.1 ∧ ¬c.2.1 ∧ ¬c.2.2) (a b : B) (ab : a < b) :
    let i := φ (eAt 0 a)
    let j := φ (eAt 0 b)
    let t := φ (eAt 1 z)
    eGood d i j t (L i j t) ∧ ∀ y, a < y → φ (eAt 0 y) ∈ L i j t → y = b := by
  have hg := hom (eAt 0 a) (eAt 0 b) (eAt 1 z) (eAt 2 z)
    (eSame _ ab) (eLeft _ _ (by decide)) (eLeft _ _ (by decide))
  refine ⟨?_,fun y ay hy => ?_⟩
  · rw [← hg] at bits
    exact bits.1
  rcases lt_trichotomy y b with yb|eq|by'
  · have eq := hom (eAt 0 a) (eAt 0 y) (eAt 0 b) (eAt 1 z)
      (eSame _ ay) (eSame _ yb) (eLeft _ _ (by decide))
    rw [← eq] at bits
    exact (bits.2.1 hy).elim
  · exact eq
  have eq := hom (eAt 0 a) (eAt 0 b) (eAt 0 y) (eAt 1 z)
    (eSame _ ab) (eSame _ by') (eLeft _ _ (by decide))
  rw [← eq] at bits
  exact (bits.2.2 hy).elim
private def eShift {P B : Type} [LinearOrder B] (H : P → P → Prop)
    (D : P → P → Set ℕ) (z : P) (p : B → B → P) : Prop :=
  ∀ a b, a < b → H (p a b) z ∧ ∀ x y, x < y →
    (H (p a b) (p x y) ↔ b = x) ∧ (b = x → D (p a b) (p x y) = D (p a b) z)

private theorem eEmbed {B I P : Type} [LinearOrder B] [LinearOrder I]
    {H : P → P → Prop} {D : P → P → Set ℕ} {F : I → Set I → P}
    (hm : eMasked H D F) {φ : eBlocks B → I} (hf : StrictMono φ)
    (z : B) (L : I → I → I → Set I)
    (h : ∀ a b : B, a < b →
      let i := φ (eAt 0 a)
      let j := φ (eAt 0 b)
      let t := φ (eAt 1 z)
      eGood (fun i M j => D (F i M) (F j ∅)) i j t (L i j t) ∧
        ∀ y, a < y → φ (eAt 0 y) ∈ L i j t → y = b) :
    ∃ (w : P) (p : B → B → P), eShift H D w p := by
  let σ := fun a => φ (eAt 0 a)
  let t := φ (eAt 1 z)
  have inc : StrictMono σ := fun _ _ e => hf (eSame _ e)
  have endLt (a : B) : σ a < t := hf (eLeft _ _ (by decide))
  let M := fun a b => L (σ a) (σ b) t
  refine ⟨F t ∅,fun a b => F (σ a) (M a b),?_⟩
  intro a b ab
  obtain ⟨⟨hb,ht,he⟩,uniq⟩ := h a b ab
  refine ⟨(hm.1 _ _ _ _).mpr ⟨endLt a,ht⟩,?_⟩
  intro x y _
  refine ⟨?_,?_⟩
  · rw [hm.1]
    exact ⟨fun hh => (uniq x (inc.lt_iff_lt.mp hh.1) hh.2).symm,
      fun eq => by subst x; exact ⟨inc ab,hb⟩⟩
  intro eq
  subst x
  exact (hm.2 _ _ (inc ab) _ _).trans he

private def eEither {P : Type} (H : P → P → Prop) (x y : P) : Prop :=
  H x y ∨ H y x

private def eSafe {P : Type} (H : P → P → Prop) (S : Set P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, eEither H x y → eEither H x z → eEither H y z → False

private def eStar {P : Type} (H : P → P → Prop) (w : P) (S : Set P) : Prop :=
  (∀ x ∈ S, H x w) ∧ eSafe H S

private def eLeaves {P B : Type} [LinearOrder B] (p : B → B → P) : Set P :=
  {u | ∃ a b, a < b ∧ p a b = u}

private theorem eAcyclic {B : Type} [LinearOrder B] {a b c d e f : B}
    (ab : a < b) (cd : c < d) (ef : e < f)
    (xy : b = c ∨ d = a) (xz : b = e ∨ f = a) (yz : d = e ∨ f = c) : False := by
  rcases xy with rfl|rfl <;> rcases xz with rfl|rfl <;> rcases yz with y|y <;> grind

private theorem eLeafStar {B P : Type} [LinearOrder B]
    {H : P → P → Prop} {D : P → P → Set ℕ} {z : P} {p : B → B → P}
    (h : eShift H D z p) : eStar H z (eLeaves p) := by
  constructor
  · rintro _ ⟨a,b,ab,rfl⟩
    exact (h a b ab).1
  rintro _ ⟨a,b,ab,rfl⟩ _ ⟨c,d,cd,rfl⟩ _ ⟨e,f,ef,rfl⟩ xy xz yz
  have eq {i j k l : B} (ij : i < j) (kl : k < l) :
      eEither H (p i j) (p k l) → j = k ∨ l = i :=
    Or.imp ((h i j ij).2 k l kl).1.mp ((h k l kl).2 i j ij).1.mp
  exact eAcyclic ab cd ef (eq ab cd xy) (eq ab ef xz) (eq cd ef yz)

private theorem eRepeated {B : Type} [LinearOrder B] (no : ∀ g : B → eA, ¬Function.Injective g)
    (d : B → B → ℕ) : ∃ i j k, i < j ∧ j < k ∧ d i j = d j k := by
  let Q (i : B) := {n | ∃ j, i < j ∧ d i j = n}
  have nin : ¬Function.Injective Q := fun e =>
    no (fun i => {Q i}) (Set.singleton_injective.comp e)
  unfold Function.Injective at nin
  push Not at nin
  obtain ⟨i,j,eq,ne⟩ := nin
  have aux (x y : B) (xy : x < y) (q : Q x = Q y) : ∃ k, y < k ∧ d x y = d y k := by
    have h : d x y ∈ Q x := ⟨y,xy,rfl⟩
    rw [q] at h
    obtain ⟨k,hk,e⟩ := h
    exact ⟨k,hk,e.symm⟩
  rcases lt_or_gt_of_ne ne with ij|ji
  · obtain ⟨k,hk,e⟩ := aux i j ij eq
    exact ⟨i,j,k,ij,hk,e⟩
  obtain ⟨k,hk,e⟩ := aux j i ji eq.symm
  exact ⟨j,i,k,ji,hk,e⟩

private def eRich {P : Type} (H : P → P → Prop) : Prop :=
  ∀ D : P → P → Set ℕ, ∃ z S, eStar H z S ∧ ∀ d : P → ℕ,
    ∃ x ∈ S, ∃ y ∈ S, H x y ∧ d x = d y ∧ D x y = D x z

private theorem eAuxiliary : ∃ (P : Type) (H : P → P → Prop),
    (∀ x, ¬H x x) ∧ eRich H := by
  obtain ⟨B,o,wf,⟨z⟩,no,q,hq⟩ := eMore
  obtain ⟨I,oi,wi,part⟩ := eFour (eBlocks B) (Prop × Prop × Prop)
  obtain ⟨P,H,irr,f⟩ := eLayers I
  refine ⟨P,H,irr,fun D => ?_⟩
  obtain ⟨F,hm⟩ := f D
  let d := fun i M j => D (F i M) (F j ∅)
  obtain ⟨L,hs,hl⟩ := eChoose d
  obtain ⟨φ,c,hf,hom⟩ := part (eTest d L)
  have bits := eCalibrate z q hq no hf hs hl hom
  obtain ⟨w,p,hp⟩ := eEmbed hm hf z L (eClean z hom bits)
  refine ⟨w,eLeaves p,eLeafStar hp,fun g => ?_⟩
  obtain ⟨i,j,k,ij,jk,e⟩ := eRepeated no (fun a b => g (p a b))
  have hr := (hp i j ij).2 j k jk
  exact ⟨p i j,⟨i,j,ij,rfl⟩,p j k,⟨j,k,jk,rfl⟩,hr.1.mpr rfl,e,hr.2 rfl⟩
/-- A family with lower bounds on all the required chains, including
the empty chain. -/
private def eClosed (J : Type) [LinearOrder J] {X : Type} (good : Set X → Prop) : Prop :=
  (∀ V, good V → V.Nonempty) ∧ ∀ (A : Set J) (F : J → Set X),
    (∀ i ∈ A, good (F i)) →
      (∀ i ∈ A, ∀ j ∈ A, i < j → F j ⊆ F i) →
        ∃ E, good E ∧ ∀ i ∈ A, E ⊆ F i

private abbrev eState (X C : Type) := Set X × (X → C)

/-- Perform one visit at a time, shrinking a common condition regardless of the
earlier labels carried by the eventual point. -/
private theorem eTraverse {J X C : Type} [LinearOrder J] [WellFoundedLT J]
    {good : Set X → Prop} (cl : eClosed J good)
    (sat : ∀ i : J, (∀ j, j < i → eState X C) → eState X C → Prop)
    (next : ∀ i q E, good E → ∃ v, good v.1 ∧ v.1 ⊆ E ∧ sat i q v) :
    ∃ F : J → eState X C, (∀ i, sat i (fun j _ => F j) (F i)) ∧
      ∃ p, ∀ i, p ∈ (F i).1 := by
  classical
  let below (i : J) (q : ∀ j, j < i → eState X C) (E : Set X) :=
    ∀ j (h : j < i), E ⊆ (q j h).1
  have visit (i : J) (q : ∀ j, j < i → eState X C) :
      ∃ v, good v.1 ∧ sat i q v ∧ ((∃ E, good E ∧ below i q E) → below i q v.1) := by
    by_cases h : ∃ E, good E ∧ below i q E
    · obtain ⟨E,hE,lower⟩ := h
      obtain ⟨v,hv,sub,ok⟩ := next i q E hE
      exact ⟨v,hv,ok,fun _ j e => sub.trans (lower j e)⟩
    obtain ⟨E,hE,_⟩ := cl.2 ∅ (fun _ => ∅) (by simp) (by simp)
    obtain ⟨v,hv,_,ok⟩ := next i q E hE
    exact ⟨v,hv,ok,fun e => (h e).elim⟩
  choose step hs using visit
  obtain ⟨F,eq⟩ := eRec (B := fun _ : J => eState X C) step
  have data (i : J) : good (F i).1 ∧ sat i (fun j _ => F j) (F i) ∧
      ((∃ E, good E ∧ ∀ j, j < i → E ⊆ (F j).1) → ∀ j, j < i → (F i).1 ⊆ (F j).1) := by
    have aux := hs i (fun j _ => F j)
    rw [← eq i] at aux
    exact aux
  have chain (i : J) : ∀ j, j < i → (F i).1 ⊆ (F j).1 := by
    refine (wellFounded_lt : WellFounded (@LT.lt J _)).induction
      (C := fun i => ∀ j, j < i → (F i).1 ⊆ (F j).1) i ?_
    intro a ih
    apply (data a).2.2
    exact cl.2 {j | j < a} (fun j => (F j).1) (fun j _ => (data j).1)
      (fun x _ y hy xy => ih y hy x xy)
  obtain ⟨E,hE,lower⟩ := cl.2 Set.univ (fun i => (F i).1)
    (fun i _ => (data i).1) (fun i _ j _ ij => chain j i ij)
  obtain ⟨p,hp⟩ := cl.1 E hE
  exact ⟨F,fun i => (data i).2.1,p,fun i => lower i (Set.mem_univ _) hp⟩

private abbrev eVisits (R C : Type) := R ×ₗ (R → C)

private def eVisit {R C : Type} [LinearOrder R] (z : C) (a : R) (h : R → C) :
    eVisits R C := toLex (a,fun j => if j < a then h j else z)

private theorem ePrev {R C : Type} [LinearOrder R] [LinearOrder (R → C)]
    (z : C) (i : eVisits R C) (j : R) (h : j < (ofLex i).1) :
    eVisit z j (ofLex i).2 < i :=
  Prod.Lex.lt_iff.mpr (Or.inl h)

private def eHistory {R C X : Type} [LinearOrder R] [LinearOrder (R → C)]
    (z : C) (i : eVisits R C) (q : ∀ j, j < i → eState X C) : Set X :=
  {x | ∀ j (h : j < (ofLex i).1),
    let v := q _ (ePrev z i j h)
    x ∈ v.1 ∧ v.2 x = (ofLex i).2 j}

private theorem eHistoryEq {R C X : Type} [LinearOrder R] [LinearOrder (R → C)]
    (z : C) (F : eVisits R C → eState X C) (a : R) (h : R → C) :
    eHistory z (eVisit z a h) (fun i _ => F i) =
      {x | ∀ j, j < a → x ∈ (F (eVisit z j h)).1 ∧ (F (eVisit z j h)).2 x = h j} := by
  ext x
  apply forall_congr'
  intro j
  apply forall_congr'
  intro ja
  change j < a at ja
  have key : eVisit z j (ofLex (eVisit z a h)).2 = eVisit z j h := by
    unfold eVisit
    apply congrArg (toLex (α := R × (R → C)))
    apply congrArg (Prod.mk j)
    funext l
    by_cases hl : l < j
    · simp [hl,hl.trans ja]
    simp [hl]
  change (x ∈ (F (eVisit z j (ofLex (eVisit z a h)).2)).1 ∧
    (F (eVisit z j (ofLex (eVisit z a h)).2)).2 x = (if j < a then h j else z)) ↔ _
  rw [key,if_pos ja]

private theorem ePath {R C X : Type} [LinearOrder R] [WellFoundedLT R]
    (z : C) (F : eVisits R C → eState X C) (x : X) :
    ∃ h : R → C, ∀ a, (F (eVisit z a h)).2 x = h a := by
  obtain ⟨h,he⟩ := eRec (B := fun _ : R => C)
    (fun a q => (F (toLex (a,ePad a q z))).2 x)
  refine ⟨h,fun a => ?_⟩
  have eq : eVisit z a h = toLex (a,ePad a (fun j _ => h j) z) := by
    unfold eVisit
    apply congrArg (toLex (α := R × (R → C)))
    apply congrArg (Prod.mk a)
    funext j
    by_cases hj : j < a <;> simp [ePad,hj]
  rw [eq]
  exact (he a).symm
private def eFiber {X C : Type} (W V : Set X) (g : X → C) (p : X) : Set X :=
  {x | x ∈ W ∧ x ∈ V ∧ g x = g p}

private def eFull {X D : Type} (C : Type) (good : Set X → Prop) (rec : Set X → Set D) : Prop :=
  ∃ E W, good E ∧ ∀ V, good V → V ⊆ E → ∀ g : X → C,
    ∃ p ∈ W, p ∈ V ∧ rec W ⊆ rec (eFiber W V g p)

/-- Histories are padded with a fixed default, so visits to earlier rounds
are independent of the unused tail. An unrestricted W lets us encode the
entire history without identifying its cell with a cylinder. -/
private theorem ePreserve {R C X D : Type} [LinearOrder R] [WellFoundedLT R]
    [LinearOrder (R → C)] [WellFoundedLT (R → C)] (z : C) (no : ∀ g : R → D, ¬Function.Injective g)
    {good : Set X → Prop} (cl : eClosed (eVisits R C) good)
    {rec : Set X → Set D} (mono : Monotone rec) : eFull C good rec := by
  classical
  by_contra fail
  let sat (i : eVisits R C) (q : ∀ j, j < i → eState X C) (v : eState X C) :=
    let W := eHistory z i q
    ∀ p ∈ W, p ∈ v.1 → ¬rec W ⊆ rec (eFiber W v.1 v.2 p)
  have next (i : eVisits R C) (q : ∀ j, j < i → eState X C) (E : Set X) (he : good E) :
      ∃ v : eState X C, good v.1 ∧ v.1 ⊆ E ∧ sat i q v := by
    let W := eHistory z i q
    have deny : ¬(∀ V, good V → V ⊆ E → ∀ g : X → C,
        ∃ p ∈ W, p ∈ V ∧ rec W ⊆ rec (eFiber W V g p)) :=
      fun full => fail ⟨E,W,he,full⟩
    push Not at deny
    obtain ⟨V,hv,hsub,g,hg⟩ := deny
    exact ⟨(V,g),hv,hsub,hg⟩
  obtain ⟨F,hs,p,hp⟩ := eTraverse cl sat next
  obtain ⟨h,he⟩ := ePath z F p
  let f (a : R) := F (eVisit z a h)
  let W (a : R) := {x | ∀ j, j < a → x ∈ (f j).1 ∧ (f j).2 x = h j}
  let Y (a : R) := eFiber (W a) (f a).1 (f a).2 p
  have loss (a : R) : ∃ d ∈ rec (W a), d ∉ rec (Y a) := by
    have h0 := hs (eVisit z a h)
    dsimp only [sat] at h0
    rw [eHistoryEq] at h0
    exact Set.not_subset.mp (h0 p (fun j _ => ⟨hp _,he j⟩) (hp _))
  choose d hd out using loss
  have sep {a b : R} (ab : a < b) : d a ≠ d b := by
    have sub : W b ⊆ Y a := by
      intro x hx
      exact ⟨fun j ja => hx j (ja.trans ab),(hx a ab).1,(hx a ab).2.trans (he a).symm⟩
    exact fun eq => out a (eq.symm ▸ mono sub (hd b))
  apply no d
  intro a b eq
  exact le_antisymm (le_of_not_gt fun ba => sep ba eq.symm) (le_of_not_gt fun ab => sep ab eq)
private theorem eLength (J : Type) :
    ∃ (K : Type) (_ : LinearOrder K), WellFoundedLT K ∧ Nonempty K ∧
      (∀ f : J → K, ∃ k, ∀ i, f i < k) ∧ (∀ i : K, ∃ j, i < j) := by
  let c := max (Cardinal.mk J) Cardinal.aleph0
  let u := Order.succ c
  let K := u.ord.ToType
  have hr : u.IsRegular := Cardinal.isRegular_succ (le_max_right _ _)
  have co : c < Order.cof K := by
    unfold K
    rw [← Ordinal.cof_type,Ordinal.type_toType]
    exact (Order.lt_succ c).trans_le hr.2
  refine ⟨K,inferInstance,inferInstance,Ordinal.nonempty_toType_iff.mpr hr.ord_pos.ne',?_,?_⟩
  · intro f
    by_contra! h
    have hc : IsCofinal (Set.range f) := by
      intro x
      obtain ⟨i,hi⟩ := h x
      exact ⟨f i,⟨i,rfl⟩,hi⟩
    exact co.not_ge ((Order.cof_le hc).trans
      (Cardinal.mk_range_le.trans (le_max_left _ _)))
  intro x
  by_contra! h
  have hc : IsCofinal ({x} : Set K) := fun y => ⟨x,rfl,h y⟩
  have b := Order.cof_le hc
  rw [Cardinal.mk_singleton] at b
  exact co.not_ge (b.trans (Cardinal.one_le_aleph0.trans (le_max_right _ _)))

private def eCyl {K M : Type} [LinearOrder K] (k : K) (s : K → M) : Set (K → M) :=
  {x | ∀ i, i < k → x i = s i}

private def eOpen {K M : Type} [LinearOrder K] (V : Set (K → M)) : Prop :=
  ∃ k s, V = eCyl k s

private theorem eIntersection {J K M : Type} [LinearOrder J] [LinearOrder K]
    [Nonempty K] (m : M) (limit : ∀ f : J → K, ∃ k, ∀ i, f i < k) :
    eClosed J (eOpen (K := K) (M := M)) := by
  classical
  constructor
  · rintro _ ⟨k,s,rfl⟩
    exact ⟨s,fun _ _ => rfl⟩
  intro A F good down
  have rep (i : J) : ∃ k s, i ∈ A → F i = eCyl k s := by
    by_cases hi : i ∈ A
    · obtain ⟨k,s,he⟩ := good i hi
      exact ⟨k,s,fun _ => he⟩
    exact ⟨Classical.arbitrary K,fun _ => m,fun h => (hi h).elim⟩
  choose k s he using rep
  have compat (i j : J) (hi : i ∈ A) (hj : j ∈ A) (ij : i ≤ j) (b : K) (bi : b < k i) :
      s j b = s i b := by
    have p : s j ∈ F j := by rw [he j hj]; exact fun _ _ => rfl
    have q : s j ∈ F i := (ij.eq_or_lt.elim (fun eq => eq.symm ▸ p)
      (fun lt => down i hi j hj lt p))
    rw [he i hi] at q
    exact q b bi
  have coord (b : K) : ∃ v, ∀ i ∈ A, b < k i → v = s i b := by
    by_cases h : ∃ i ∈ A, b < k i
    · obtain ⟨i,hi,bi⟩ := h
      refine ⟨s i b,fun j hj bj => ?_⟩
      exact (le_total i j).elim (fun ij => (compat i j hi hj ij b bi).symm)
        (fun ji => compat j i hj hi ji b bj)
    exact ⟨m,fun i hi bi => (h ⟨i,hi,bi⟩).elim⟩
  choose a ha using coord
  obtain ⟨l,hl⟩ := limit k
  refine ⟨eCyl l a,⟨l,a,rfl⟩,?_⟩
  intro i hi x hx
  rw [he i hi]
  exact fun b hb => (hx b (hb.trans (hl i))).trans (ha b i hi hb)
private abbrev eBranch (P K : Type) := K → Option (P × Set P)
private abbrev eVertex (P K : Type) := P × eBranch P K

/-- The symbol on the right names the entire star. Different right symbols
cannot be joined across their first difference. -/
private def eArrow {P K : Type} [LinearOrder K] (H : P → P → Prop)
    (x y : eVertex P K) : Prop :=
  ∃ (k : K) (S : Set P), (∀ j, j < k → x.2 j = y.2 j) ∧
    x.2 k = none ∧ y.2 k = some (y.1,S) ∧ x.1 ∈ S ∧ eStar H y.1 S

private theorem eProject {P K : Type} [LinearOrder K] {H : P → P → Prop}
    {x y : eVertex P K} (e : eArrow H x y) : H x.1 y.1 := by
  obtain ⟨_,_,_,_,_,hx,h⟩ := e
  exact h.1 _ hx

private theorem eApart {P K : Type} [LinearOrder K] {H : P → P → Prop}
    {x y : eVertex P K} (e : eEither (eArrow H) x y) : ∃ j, x.2 j ≠ y.2 j := by
  rcases e with ⟨k,S,_,hx,hy,_⟩|⟨k,S,_,hy,hx,_⟩ <;> exact ⟨k,by simp [hx,hy]⟩

private theorem eFirst {P K : Type} [LinearOrder K] {H : P → P → Prop}
    {x y : eVertex P K} {k : K} (before : ∀ j, j < k → x.2 j = y.2 j)
    (diff : x.2 k ≠ y.2 k) (e : eArrow H x y) :
    ∃ S, x.2 k = none ∧ y.2 k = some (y.1,S) ∧ x.1 ∈ S ∧ eStar H y.1 S := by
  obtain ⟨i,S,hi,hx,hy,h⟩ := e
  rcases lt_trichotomy i k with lt|eq|gt
  · have := before i lt
    simp [hx,hy] at this
  · subst i; exact ⟨S,hx,hy,h⟩
  exact (diff (hi k gt)).elim

private theorem eRight {P K : Type} [LinearOrder K] {H : P → P → Prop}
    {x y : eVertex P K} {k : K} (before : ∀ j, j < k → x.2 j = y.2 j)
    (diff : x.2 k ≠ y.2 k) (e : eEither (eArrow H) x y) (right : y.2 k ≠ none) :
    ∃ S, x.2 k = none ∧ y.2 k = some (y.1,S) ∧ x.1 ∈ S ∧ eStar H y.1 S := by
  rcases e with ex|ey
  · exact eFirst before diff ex
  obtain ⟨_,eq,_⟩ := eFirst (fun l hl => (before l hl).symm) diff.symm ey
  exact (right eq).elim

private theorem eFan {P K : Type} [LinearOrder K] (long : ∀ i : K, ∃ j, i < j)
    {H : P → P → Prop} {z : P} {S : Set P} (star : eStar H z S)
    {E : Set (eBranch P K)} (he : eOpen E) :
    ∃ L R, eOpen L ∧ eOpen R ∧ L ⊆ E ∧ R ⊆ E ∧
      ∀ i ∈ S, ∀ x ∈ L, ∀ y ∈ R, eArrow H (i,x) (z,y) := by
  obtain ⟨k,s,rfl⟩ := he
  obtain ⟨j,hj⟩ := long k
  let f := fun a => Function.update s k a
  have sub (a : Option (P × Set P)) : eCyl j (f a) ⊆ eCyl k s := by
    intro x hx b hb
    exact (hx b (hb.trans hj)).trans (Function.update_of_ne hb.ne _ _)
  refine ⟨eCyl j (f none),eCyl j (f (some (z,S))),⟨_,_,rfl⟩,⟨_,_,rfl⟩,sub _,sub _,?_⟩
  intro i hi x hx y hy
  exact ⟨k,S,fun l hl => (sub _ hx l hl).trans (sub _ hy l hl).symm,
    (hx k hj).trans (Function.update_self _ _ _),(hy k hj).trans (Function.update_self _ _ _),
    hi,star⟩
private theorem eLeavesAcross {P K : Type} [LinearOrder K]
    {H : P → P → Prop} (irr : ∀ p, ¬H p p) {x y a : eVertex P K} {k : K} {S : Set P}
    (ha : a.2 k = some (a.1,S)) (hy : y.2 k = none)
    (pa : ∀ j, j < k → x.2 j = a.2 j) (py : ∀ j, j < k → y.2 j = x.2 j)
    (ea : eEither (eArrow H) x a) (ey : x.2 k ≠ y.2 k → eEither (eArrow H) y x) :
    x.1 ∈ S := by
  by_cases same : x.2 k = a.2 k
  · have xx : x.2 k ≠ none := by simp [same,ha]
    have ne : x.2 k ≠ y.2 k := by rw [hy]; exact xx
    obtain ⟨T,_,ht,_⟩ := eRight py ne.symm (ey ne) xx
    have eq : x.1 = a.1 :=
      congrArg (fun b : P × Set P => b.1) (Option.some.inj (ht.symm.trans (same.trans ha)))
    have hp : eEither H x.1 a.1 := Or.imp eProject eProject ea
    rw [eq] at hp
    exact (irr _ (hp.elim id id)).elim
  obtain ⟨T,_,ht,hx,_⟩ := eRight pa same ea (by simp [ha])
  have eq : T = S := congrArg Prod.snd (Option.some.inj (ht.symm.trans ha))
  exact eq ▸ hx

private theorem eNoFour {P K : Type} [LinearOrder K] [WellFoundedLT K]
    {H : P → P → Prop} (irr : ∀ p, ¬H p p) {W : Type*}
    (v : W → eVertex P K) (s : Finset W) (size : s.card = 4)
    (cl : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → eEither (eArrow H) (v x) (v y)) : False := by
  classical
  let A := {k : K | ∃ x ∈ s, ∃ y ∈ s, (v x).2 k ≠ (v y).2 k}
  have non : A.Nonempty := by
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    obtain ⟨k,hk⟩ := eApart (cl x hx y hy ne)
    exact ⟨k,x,hx,y,hy,hk⟩
  let wf : WellFounded ((· < ·) : K → K → Prop) := wellFounded_lt
  let k := wf.min A non
  have agree {x y : W} (hx : x ∈ s) (hy : y ∈ s) (j : K) (hj : j < k) :
      (v x).2 j = (v y).2 j := by
    by_contra ne
    exact (wf.min_le (show j ∈ A from ⟨x,hx,y,hy,ne⟩)).not_gt hj
  have both {x y : W} (hx : x ∈ s) (hy : y ∈ s) (ne : (v y).2 k ≠ (v x).2 k) :
      eEither (eArrow H) (v x) (v y) :=
    cl x hx y hy (fun e => ne (by rw [e]))
  have split : ∃ a ∈ s, ∃ b ∈ s, ∃ S, (v a).2 k = some ((v a).1,S) ∧
      (v b).2 k = none ∧ eStar H (v a).1 S := by
    obtain ⟨x,hx,y,hy,ne⟩ := (show k ∈ A from wf.min_mem A non)
    rcases both hx hy ne.symm with e|e
    · obtain ⟨S,hx',hy',_,hs⟩ := eFirst (agree hx hy) ne e
      exact ⟨y,hy,x,hx,S,hy',hx',hs⟩
    obtain ⟨S,hy',hx',_,hs⟩ := eFirst (agree hy hx) ne.symm e
    exact ⟨x,hx,y,hy,S,hx',hy',hs⟩
  obtain ⟨a,ha,b,hb,S,ha',hb',star⟩ := split
  have leaf {x : W} (hx : x ∈ s.erase a) : (v x).1 ∈ S := by
    obtain ⟨ne,hx'⟩ := Finset.mem_erase.mp hx
    exact eLeavesAcross irr ha' hb' (agree hx' ha) (agree hb hx')
      (cl x hx' a ha ne) (both hb hx')
  have edge {x y : W} (hx : x ∈ s.erase a) (hy : y ∈ s.erase a)
      (xy : x ≠ y) : eEither H (v x).1 (v y).1 :=
    Or.imp eProject eProject (cl x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 xy)
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp
    (show (s.erase a).card = 3 by rw [Finset.card_erase_of_mem ha,size])
  have hx : x ∈ s.erase a := by rw [eq]; simp
  have hy : y ∈ s.erase a := by rw [eq]; simp
  have hz : z ∈ s.erase a := by rw [eq]; simp
  exact star.2 _ (leaf hx) _ (leaf hy) _ (leaf hz) (edge hx hy xy) (edge hx hz xz)
    (edge hy hz yz)
private theorem eFamilies (D C M : Type) (z : C) (m : M) :
    ∃ (K : Type) (_ : LinearOrder K), WellFoundedLT K ∧ Nonempty K ∧
      (∀ i : K, ∃ j, i < j) ∧
        ∀ T : Set (K → M) → Set D, Monotone T → eFull C eOpen T := by
  obtain ⟨R,ord,wf,no⟩ := eHuge D
  obtain ⟨hist,wh⟩ := exists_wellFoundedLT (R → C)
  obtain ⟨K,o,hk,ne,lim,long⟩ := eLength (eVisits R C)
  exact ⟨K,o,hk,ne,long,fun _ mono => ePreserve z no (eIntersection m lim) mono⟩

private def eRecords {P K : Type} [LinearOrder K] (H : P → P → Prop)
    (g : eVertex P K → eVertex P K → ℕ) (W : Set (eBranch P K)) : Set (P × P × ℕ) :=
  {r | ∃ x ∈ W, ∃ y ∈ W, eArrow H (r.1,x) (r.2.1,y) ∧ g (r.1,x) (r.2.1,y) = r.2.2}

private theorem eMonotone {P K : Type} [LinearOrder K] (H : P → P → Prop)
    (g : eVertex P K → eVertex P K → ℕ) : Monotone (eRecords H g) := by
  rintro U V sub r ⟨x,hx,y,hy,e,eq⟩
  exact ⟨x,sub hx,y,sub hy,e,eq⟩

private def eWin {P K : Type} [LinearOrder K] (H : P → P → Prop)
    (g : eVertex P K → eVertex P K → ℕ) : Prop :=
  ∃ x y z, eArrow H x y ∧ eArrow H x z ∧ eArrow H y z ∧
    g x y = g x z ∧ g x y = g y z

private theorem eTriangle {P K : Type} [LinearOrder K]
    {H : P → P → Prop} (rich : eRich H) (long : ∀ i : K, ∃ j, i < j)
    (g : eVertex P K → eVertex P K → ℕ)
    (full : eFull (P → ℕ) eOpen (eRecords H g)) : eWin H g := by
  obtain ⟨E,W,hE,keep⟩ := full
  let D (i j : P) := {n | (i,j,n) ∈ eRecords H g W}
  obtain ⟨z,S,star,rep⟩ := rich D
  obtain ⟨L,R,hL,hR,sl,sr,fan⟩ := eFan long star hE
  obtain ⟨r,hr,hrR,_⟩ := keep R hR sr (fun _ _ => 0)
  let f (x : eBranch P K) (i : P) := g (i,x) (z,r)
  obtain ⟨s,hs,hsL,same⟩ := keep L hL sl f
  obtain ⟨i,hi,j,hj,_,eq,ed⟩ := rep (f s)
  have spoke : f s i ∈ D i z := ⟨s,hs,r,hr,fan i hi s hsL r hrR,rfl⟩
  rw [← ed] at spoke
  obtain ⟨x,⟨_,hx,fx⟩,y,⟨_,hy,fy⟩,edge,color⟩ := same
    (show (i,j,f s i) ∈ eRecords H g W from spoke)
  exact ⟨(i,x),(j,y),(z,r),edge,fan i hi x hx r hrR,fan j hj y hy r hrR,
    color.trans (congrFun fx i).symm,color.trans (eq.trans (congrFun fy j).symm)⟩

private theorem eGraph :
    ∃ (P K : Type) (_ : LinearOrder K) (H : P → P → Prop),
      WellFoundedLT K ∧ (∀ x, ¬H x x) ∧
        ∀ g : eVertex P K → eVertex P K → ℕ, eWin H g := by
  obtain ⟨P,H,irr,rich⟩ := eAuxiliary
  obtain ⟨K,o,wf,_,long,full⟩ :=
    eFamilies (P × P × ℕ) (P → ℕ) (Option (P × Set P)) (fun _ => 0) none
  exact ⟨P,K,o,H,wf,irr,fun g => eTriangle rich long g (full _ (eMonotone H g))⟩
/-- Transport through an arbitrary equivalence so the final graph can be
placed in the requested universe. -/
private theorem eTransport {P K : Type} [LinearOrder K] [WellFoundedLT K]
    {H : P → P → Prop} (irr : ∀ p, ¬H p p)
    (win : ∀ g : eVertex P K → eVertex P K → ℕ, eWin H g)
    {W : Type*} (e : W ≃ eVertex P K) :
    ∃ (_ : Infinite W) (G : SimpleGraph W), G.CliqueFree 4 ∧ ¬IsCountableUnionOfTriangleFree G := by
  classical
  refine ⟨?_,?_⟩
  · constructor
    intro h
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat W
    obtain ⟨x,y,_,hxy,_,_,_,eq⟩ := win (fun u _ => f (e.symm u))
    have ne := eProject hxy
    have eq' : x = y := e.symm.injective (hf eq)
    rw [eq'] at ne
    exact irr _ ne
  let G : SimpleGraph W := {
    Adj := fun x y => eEither (eArrow H) (e x) (e y)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => irr _ (eProject (h.elim id id))⟩ }
  refine ⟨G,?_,?_⟩
  · intro s h
    exact eNoFour irr e s h.2 (fun _ hx _ hy ne => h.1 hx hy ne)
  rintro ⟨T,free,cover⟩
  have pick (x y : eVertex P K) : ∃ n : ℕ, eArrow H x y → (T n).Adj (e.symm x) (e.symm y) := by
    by_cases he : eArrow H x y
    · have ha : G.Adj (e.symm x) (e.symm y) := by
        change eEither (eArrow H) (e (e.symm x)) (e (e.symm y))
        rw [e.apply_symm_apply,e.apply_symm_apply]
        exact Or.inl he
      rw [cover,SimpleGraph.iSup_adj] at ha
      obtain ⟨n,hn⟩ := ha
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose g hg using pick
  obtain ⟨x,y,z,xy,xz,yz,ex,ey⟩ := win g
  have h1 := hg x y xy
  have h2 := hg x z xz
  have h3 := hg y z yz
  rw [← ex] at h2
  rw [← ey] at h3
  exact free (g x y) _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1,h2,h3⟩)
theorem Opn.erdos_595 :
    ∃ (V : Type*) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬IsCountableUnionOfTriangleFree G := by
  obtain ⟨P,K,o,H,wf,irr,win⟩ := eGraph
  refine ⟨ULift (eVertex P K),?_⟩
  exact eTransport irr win Equiv.ulift
