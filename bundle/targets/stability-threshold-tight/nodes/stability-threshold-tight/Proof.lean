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
import Defs.CombinatoricsRoommates

/-! Fanelli–Moscardelli conjecture on approximate roommates stability — imported from google-deepmind/formal-conjectures (FormalConjectures/Paper/ApproximatelyStableMatching.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

/- Odd complete roommates markets. We follow the perturbation method in
Sai Smaran S B, https://hexagonmath.org/pdf/2612.00231v1, §4.
The row estimate below uses a local injection in place of the global
charging and equality cases of Proposition 4.11. Ranks here start at 0. -/

private def rmPair {α : Type} [DecidableEq α] (a b : α) (m : α → α) (x : α) : α :=
  if x = a then b else if x = b then a else m x

private def rmFits {α : Type} (R : α → α → Prop) (V : Finset α) (m : α → α) : Prop :=
  ∀ x ∈ V, m x ∈ V ∧ m (m x) = x ∧ R x (m x)

private theorem rmAdd {α : Type} [DecidableEq α] {R : α → α → Prop} {V : Finset α}
    {m : α → α} {a b : α} (ha : a ∉ V) (hb : b ∉ V)
    (hab : a ≠ b) (he : R a b) (he' : R b a) (hm : rmFits R V m) :
    rmFits R (insert a (insert b V)) (rmPair a b m) := by
  intro x hx
  simp only [Finset.mem_insert] at hx
  rcases hx with rfl|rfl|hx
  · simp [rmPair, Ne.symm hab, he]
  · simp [rmPair, Ne.symm hab, he']
  rcases hm x hx with ⟨hmv, hmi, hme⟩
  have xa : x ≠ a := fun h => ha (h ▸ hx)
  have xb : x ≠ b := fun h => hb (h ▸ hx)
  have ma : m x ≠ a := fun h => ha (h ▸ hmv)
  have mb : m x ≠ b := fun h => hb (h ▸ hmv)
  simp [rmPair, xa, xb, ma, mb, hmv, hmi, hme]

private theorem rmStrip {α : Type} [DecidableEq α] {R : α → α → Prop} {V : Finset α}
    {m : α → α} {a b : α} (ha : a ∈ V) (hm : rmFits R V m) (hab : m a = b) :
    rmFits R ((V.erase a).erase b) m := by
  subst b
  intro x hx
  simp only [Finset.mem_erase] at hx
  rcases hm x hx.2.2 with ⟨hmv, hmi, hme⟩
  refine ⟨?_,hmi,hme⟩
  simp only [Finset.mem_erase]
  refine ⟨fun h => hx.2.1 ?_,fun h => hx.1 ?_,hmv⟩
  · rw [← hmi, h, (hm a ha).2.1]
  · rw [← hmi, h]

private theorem rmRebuild {α : Type} [DecidableEq α] {R : α → α → Prop} {V : Finset α}
    {m : α → α} {a b : α} (ha : a ∈ V) (hb : b ∈ V)
    (hab : a ≠ b) (he : R a b) (he' : R b a)
    (hm : rmFits R ((V.erase a).erase b) m) : rmFits R V (rmPair a b m) := by
  have e := rmAdd (a := a) (b := b) (by simp) (by simp) hab he he' hm
  rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm,hb⟩),
      Finset.insert_erase ha] at e
  exact e

private theorem rmEven {α : Type} [DecidableEq α] (V : Finset α) :
    V.card % 2 = 0 ↔ ∃ m, rmFits (fun i j => i ≠ j) V m := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with h|⟨a,ha⟩
    · subst V
      exact ⟨fun _ => ⟨id, by simp [rmFits]⟩, fun _ => rfl⟩
    have aux (b : α) (hb : b ∈ V.erase a) :
        V.card % 2 = 0 ↔ ∃ m, rmFits (fun i j => i ≠ j) ((V.erase a).erase b) m := by
      have hsub := (Finset.erase_ssubset hb).trans (Finset.erase_ssubset ha)
      rw [← ih _ hsub, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      have h := Finset.card_pos.mpr ⟨b,hb⟩
      rw [Finset.card_erase_of_mem ha] at h
      omega
    constructor
    · intro h
      have h0 := Finset.card_pos.mpr ⟨a,ha⟩
      obtain ⟨b,hb⟩ := Finset.card_pos.mp
        (show 0 < (V.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
      obtain ⟨m,hm⟩ := (aux b hb).mp h
      rcases Finset.mem_erase.mp hb with ⟨ne,hb'⟩
      exact ⟨_, rmRebuild ha hb' ne.symm ne.symm ne hm⟩
    · rintro ⟨m,hm⟩
      exact (aux (m a) (Finset.mem_erase.mpr
        ⟨(hm a ha).2.2.symm,(hm a ha).1⟩)).mpr ⟨m,rmStrip ha hm rfl⟩

private theorem rmEvenPair {α : Type} [DecidableEq α] {V : Finset α} {a b : α}
    (hv : V.card % 2 = 0) (ha : a ∈ V) (hb : b ∈ V) (ne : a ≠ b) :
    ∃ m, rmFits (fun i j => i ≠ j) V m ∧ m a = b := by
  have hn := Finset.mem_erase.mpr ⟨ne.symm,hb⟩
  obtain ⟨m,hm⟩ := (rmEven ((V.erase a).erase b)).mp (by
    rw [Finset.card_erase_of_mem hn, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr ⟨b,hn⟩
    rw [Finset.card_erase_of_mem ha] at this
    omega)
  exact ⟨_, rmRebuild ha hb ne ne ne.symm hm, by simp [rmPair]⟩
private abbrev rmA (k : ℕ) := Fin (2*k+1)

private abbrev rmP (k : ℕ) := Roommates.CompleteProfile (2*k+1)

private def rmR {k : ℕ} (p : rmP k) (x y : rmA k) : ℕ := (p.rank x y).val

private def rmF {k : ℕ} (p : rmP k) (x : rmA k) : rmA k :=
  (p.rank x).symm ⟨k, by omega⟩

private theorem rmOwn {k : ℕ} (p : rmP k) (x : rmA k) : rmR p x x = 2*k := by
  have h : rmR p x x + 1 = 2*k+1 := p.self_last x
  omega

private theorem rmCut {k : ℕ} (p : rmP k) (x : rmA k) : rmR p x (rmF p x) = k := by
  simp [rmR,rmF]

private theorem rmInj {k : ℕ} {p : rmP k} {x y z : rmA k}
    (h : rmR p x y = rmR p x z) : y = z :=
  (p.rank x).injective (Fin.ext h)

private theorem rmCenter {k : ℕ} {p : rmP k} {x y : rmA k}
    (h : rmR p x y = k) : rmF p x = y := rmInj ((rmCut p x).trans h.symm)

private theorem rmLow {k : ℕ} {x y : rmA k} (p : rmP k)
    (h : x ≠ y) : rmR p x y < 2*k := by
  have ha : rmR p x y < 2*k+1 := (p.rank x y).isLt
  exact lt_of_le_of_ne (Nat.le_of_lt_succ ha)
    (fun he => h (rmInj ((rmOwn p x).trans he.symm)))

private def rmE {k : ℕ} (p : rmP k) (x y : rmA k) : Prop :=
  rmR p x y < k ∧ rmR p y x < k

private theorem rmEs {k : ℕ} {p : rmP k} {x y : rmA k} (e : rmE p x y) : rmE p y x :=
  ⟨e.2,e.1⟩

private theorem rmNe {k : ℕ} {p : rmP k} {x y : rmA k} (e : rmE p x y) : x ≠ y := by
  rintro rfl
  have h := e.1
  rw [rmOwn] at h
  omega

private abbrev rmM {k : ℕ} (p : rmP k) (V : Finset (rmA k)) (m : rmA k → rmA k) :=
  rmFits (rmE p) V m

private def rmMax {k : ℕ} (p : rmP k) (V : Finset (rmA k)) : Prop :=
  ∀ W m, rmM p W m → W.card ≤ V.card

private def rmBad {k : ℕ} (p : rmP k) : Prop :=
  ∀ g : rmA k → rmA k, Function.Involutive g →
    ∃ x y, x ≠ y ∧ rmR p x y + k ≤ rmR p x (g x) ∧ rmR p y x + k ≤ rmR p y (g y)

private theorem rmMaximum {k : ℕ} (p : rmP k) : ∃ V m, rmM p V m ∧ rmMax p V := by
  classical
  let L := Finset.univ.filter (fun V : Finset (rmA k) => ∃ m, rmM p V m)
  have hL : (∅ : Finset (rmA k)) ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,id,by simp [rmM,rmFits]⟩
  obtain ⟨V,hv,hm⟩ := Finset.exists_max_image L Finset.card ⟨_,hL⟩
  obtain ⟨m,h⟩ := (Finset.mem_filter.mp hv).2
  exact ⟨V,m,h,fun W t e => hm W (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,e⟩)⟩

private theorem rmOutside {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hm : rmM p V m) (hM : rmMax p V)
    {x y : rmA k} (hx : x ∉ V) (hy : y ∉ V) : ¬ rmE p x y := by
  intro h
  have c := hM _ _ (rmAdd hx hy (rmNe h) h (rmEs h) hm)
  rw [Finset.card_insert_of_notMem (by simp [hx,rmNe h]), Finset.card_insert_of_notMem hy] at c
  omega

private theorem rmEvenRest {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hm : rmM p V m) {c : rmA k} (hc : c ∉ V) :
    (Vᶜ.erase c).card % 2 = 0 := by
  have hv : V.card % 2 = 0 := (rmEven V).mpr
    ⟨m,fun i hi => ⟨(hm i hi).1,(hm i hi).2.1,rmNe (hm i hi).2.2⟩⟩
  have hpos := Finset.card_pos.mpr ⟨c,Finset.mem_compl.mpr hc⟩
  rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hc)]
  have ht := Finset.card_add_card_compl V
  rw [show Fintype.card (rmA k) = 2*k+1 from Fintype.card_fin _] at ht
  omega
private theorem rmFirstTrial {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {c : rmA k} (hc : c ∉ V) {t : rmA k → rmA k}
    (ht : rmFits (fun x y => x ≠ y) (Vᶜ.erase c) t) :
    rmF p c ∉ V ∧ c ≠ rmF p c ∧ rmR p (rmF p c) c < k ∧
    rmR p (rmF p c) c + k ≤ rmR p (rmF p c) (t (rmF p c)) := by
  let g := fun x => if x ∈ V then m x else if x = c then c else t x
  have gi : Function.Involutive g := by
    intro x
    by_cases hx : x ∈ V
    · simp [g,hx,(hm x hx).1,(hm x hx).2.1]
    by_cases he : x = c
    · subst x; simp [g,hc]
    obtain ⟨hy,h2,_⟩ := ht x (by simp [hx,he])
    simp only [Finset.mem_erase,Finset.mem_compl] at hy
    simp [g,hx,he,hy.1,hy.2,h2]
  obtain ⟨x,y,hxy,ha,hb⟩ := h g gi
  have weak (a b : rmA k) (hh : rmR p a b + k ≤ rmR p a (g a)) :
      a ∉ V ∧ (a ≠ c → rmR p a b < k) := by
    have naw : a ∉ V := by
      intro av
      have hh' := (hm a av).2.2.1
      simp [g,av] at hh
      omega
    refine ⟨naw,fun ne => ?_⟩
    have hne := (ht a (by simp [naw,ne])).2.2
    have l := rmLow p hne
    simp [g,naw,ne] at hh
    omega
  have hx := weak x y ha
  have hy := weak y x hb
  have aux (u : rmA k) (ne : c ≠ u) (hu : u ∉ V)
      (h1 : rmR p c u + k ≤ rmR p c (g c))
      (h2 : rmR p u c + k ≤ rmR p u (g u)) : rmF p c = u ∧ rmR p u c < k ∧
      rmR p u c + k ≤ rmR p u (t u) := by
    have lt := (weak u c h2).2 ne.symm
    have nl : ¬ rmR p c u < k := fun l => rmOutside hm hM hc hu ⟨l,lt⟩
    simp [g,hc,rmOwn] at h1
    exact ⟨rmCenter (by omega),lt,by simpa [g,hu,ne.symm] using h2⟩
  by_cases hxc : x = c
  · subst x
    rcases aux y hxy hy.1 ha hb with ⟨he,hl,hs⟩
    rw [he]
    exact ⟨hy.1,hxy,hl,hs⟩
  by_cases hyc : y = c
  · subst y
    rcases aux x hxy.symm hx.1 hb ha with ⟨he,hl,hs⟩
    rw [he]
    exact ⟨hx.1,hxy.symm,hl,hs⟩
  exact (rmOutside hm hM hx.1 hy.1 ⟨hx.2 hxc, hy.2 hyc⟩).elim

private def rmOrbit {k : ℕ} (p : rmP k) (V : Finset (rmA k)) : Prop :=
  ∀ c ∉ V, rmF p c ∉ V ∧ c ≠ rmF p c ∧ rmF p (rmF p c) ≠ c ∧ rmR p (rmF p c) c = 0

private theorem rmCycle {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V) :
    rmOrbit p V := by
  have aux {c : rmA k} (hc : c ∉ V) :
      rmF p c ∉ V ∧ c ≠ rmF p c ∧ rmF p (rmF p c) ≠ c := by
    obtain ⟨t,ht⟩ := (rmEven _).mp (rmEvenRest hm hc)
    obtain ⟨ho,ne,hl,_⟩ := rmFirstTrial h hm hM hc ht
    refine ⟨ho,ne,fun he => ?_⟩
    have hcut := rmCut p (rmF p c)
    rw [he] at hcut
    omega
  intro c hc
  obtain ⟨hy,ne,h2⟩ := aux hc
  obtain ⟨hz,ne',_⟩ := aux hy
  obtain ⟨t,ht,eq⟩ := rmEvenPair (rmEvenRest hm hc) (a := rmF p c) (b := rmF p (rmF p c))
    (by simp [hy,ne.symm]) (by simp [hz,h2]) ne'
  have h0 := (rmFirstTrial h hm hM hc ht).2.2.2
  rw [eq,rmCut] at h0
  exact ⟨hy,ne,h2,by omega⟩

private theorem rmPrev {k : ℕ} {p : rmP k} {V : Finset (rmA k)} (ho : rmOrbit p V)
    {c : rmA k} (hc : c ∉ V) : ∃ b ∉ V, rmF p b = c := by
  have hm : Set.MapsTo (rmF p) (Vᶜ : Finset (rmA k)) (Vᶜ : Finset (rmA k)) :=
    fun x hx => Finset.mem_compl.mpr (ho x (Finset.mem_compl.mp hx)).1
  have hi : Set.InjOn (rmF p) (Vᶜ : Finset (rmA k)) := by
    intro x hx y hy he
    have h1 := (ho x (Finset.mem_compl.mp hx)).2.2.2
    have h2 := (ho y (Finset.mem_compl.mp hy)).2.2.2
    rw [he] at h1
    exact rmInj (h1.trans h2.symm)
  obtain ⟨x,hx,he⟩ := Finset.surjOn_of_injOn_of_card_le (rmF p) hm hi le_rfl
    (show c ∈ (Vᶜ : Finset (rmA k)) from Finset.mem_compl.mpr hc)
  exact ⟨x,Finset.mem_compl.mp hx,he⟩
private theorem rmIsolated {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {c : rmA k} (hc : c ∉ V) (x : rmA k) : ¬ rmE p c x := by
  by_cases hx : x ∈ V
  · intro e
    obtain ⟨hb,_,he⟩ := hm x hx
    obtain ⟨b,hbo,hbe⟩ := rmPrev (rmCycle h hm hM) hc
    let W := insert c (V.erase (m x))
    have hw : rmM p W (rmPair c x m) := by
      have rt := rmStrip hx hm rfl
      rw [Finset.erase_right_comm] at rt
      have ha := rmAdd (a := c) (b := x) (by simp [hc]) (by simp) (rmNe e) e (rmEs e) rt
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨rmNe he,hx⟩)] at ha
      exact ha
    have cw : W.card = V.card := by
      unfold W
      rw [Finset.card_insert_of_notMem (by simp [hc]),Finset.card_erase_of_mem hb]
      have := Finset.card_pos.mpr ⟨x,hx⟩
      omega
    have mw : rmMax p W := fun s t ht => (hM s t ht).trans_eq cw.symm
    have hbc : b ≠ c := fun e' => ((rmCycle h hm hM) b hbo).2.1 (e'.trans hbe.symm)
    have ho := (rmCycle h hw mw b (by simp [W,hbo,hbc])).1
    rw [hbe] at ho
    exact ho (Finset.mem_insert_self _ _)
  · exact rmOutside hm hM hc hx

private theorem rmThree {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hm : rmM p V m) (ho : rmOrbit p V) : 3 ≤ Vᶜ.card := by
  have hv : V.card % 2 = 0 := (rmEven V).mpr
    ⟨m,fun i hi => ⟨(hm i hi).1,(hm i hi).2.1,rmNe (hm i hi).2.2⟩⟩
  have ht := Finset.card_add_card_compl V
  rw [show Fintype.card (rmA k) = 2*k+1 from Fintype.card_fin _] at ht
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < Vᶜ.card by omega)
  have hd : rmF p c ∈ Vᶜ := Finset.mem_compl.mpr (ho c (Finset.mem_compl.mp hc)).1
  have hcd := (ho c (Finset.mem_compl.mp hc)).2.1
  have hle := Finset.card_le_card (show ({c,rmF p c} : Finset _) ⊆ Vᶜ by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hc
    · exact hd)
  rw [Finset.card_pair hcd] at hle
  omega

private theorem rmAnother {k : ℕ} {V : Finset (rmA k)} (hv : 3 ≤ Vᶜ.card) (x : rmA k) :
    ∃ c ∉ V, x ≠ c := by
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (Vᶜ.erase x).card by
    by_cases hx : x ∈ Vᶜ
    · rw [Finset.card_erase_of_mem hx]; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega)
  exact ⟨c,Finset.mem_compl.mp (Finset.mem_erase.mp hc).2,(Finset.mem_erase.mp hc).1.symm⟩

private theorem rmCovered {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m)
    (hM : rmMax p V) : V.Nonempty := by
  obtain ⟨c,hc'⟩ := Finset.card_pos.mp (show 0 < Vᶜ.card from
    lt_of_lt_of_le (by decide : 0 < 3) (rmThree hm (rmCycle h hm hM)))
  have hc := Finset.mem_compl.mp hc'
  obtain ⟨hu,hcu,_,hu0⟩ := rmCycle h hm hM c hc
  let u := rmF p c
  obtain ⟨z,hz⟩ := (p.rank u).surjective ⟨1,by omega⟩
  have rz : rmR p u z = 1 := congrArg Fin.val hz
  have nz : u ≠ z := by intro he; rw [← he,rmOwn] at rz; omega
  have nc : z ≠ c := by intro he; rw [he] at rz; exact one_ne_zero (rz.symm.trans hu0)
  refine ⟨z, ?_⟩
  by_contra z0
  obtain ⟨t,ht,htz⟩ := rmEvenPair (rmEvenRest hm hc)
    (Finset.mem_erase.mpr ⟨hcu.symm,Finset.mem_compl.mpr hu⟩)
    (Finset.mem_erase.mpr ⟨nc,Finset.mem_compl.mpr z0⟩) nz
  have h0 := (rmFirstTrial h hm hM hc ht).2.2.2
  change rmR p u c + k ≤ rmR p u (t u) at h0
  rw [htz,rz] at h0
  omega
private theorem rmPrepare {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hm : rmM p V m) (ho : rmOrbit p V)
    {c : rmA k} (hc : c ∉ V) (s : rmA k) :
    ∃ t, rmFits (fun x y => x ≠ y) (Vᶜ.erase c) t ∧
      ∀ u ∈ Vᶜ.erase c, rmR p s u = k → rmR p u (t u) ≤ k := by
  by_cases hu : rmF p s ∈ Vᶜ.erase c
  · let u := rmF p s
    have hv := Finset.mem_compl.mp (Finset.mem_erase.mp hu).2
    obtain ⟨hy,ne,h2,_⟩ := ho u hv
    have aux : ∃ y ∈ Vᶜ.erase c, u ≠ y ∧ rmR p u y ≤ k := by
      by_cases he : rmF p u = c
      · obtain ⟨b,hb,heb⟩ := rmPrev ho hv
        have bn : b ≠ c := by
          intro he'
          exact h2 (by rw [he,← he']; exact heb)
        have bn' : u ≠ b := fun e => (ho b hb).2.1 (e.symm.trans heb.symm)
        have h0 := (ho b hb).2.2.2
        rw [heb] at h0
        exact ⟨b,by simp [hb,bn],bn',h0.le.trans (Nat.zero_le _)⟩
      exact ⟨rmF p u,by simp [hy,he],ne,(rmCut p u).le⟩
    obtain ⟨y,hy',hne,hle⟩ := aux
    obtain ⟨t,ht,he⟩ := rmEvenPair (rmEvenRest hm hc) hu hy' hne
    refine ⟨t,ht,fun v _ hv' => ?_⟩
    rw [← rmCenter hv',he]
    exact hle
  obtain ⟨t,ht⟩ := (rmEven _).mp (rmEvenRest hm hc)
  refine ⟨t,ht,fun v hv he => ?_⟩
  exact (hu ((rmCenter he).symm ▸ hv)).elim

/-- Complete the remaining uncovered agents while protecting the unique single agent
from an obstruction across the boundary. -/
private theorem rmCore {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {c s : rmA k} (hc : c ∉ V) (hs : s ∈ V) (g : rmA k → rmA k)
    (hg : ∀ x ∈ insert c V, g x ∈ insert c V ∧ g (g x) = x ∧ (g x = x → x = s)) :
    ∃ x ∈ insert c V, ∃ y ∈ insert c V, x ≠ y ∧ rmR p x y + k ≤ rmR p x (g x) ∧
      rmR p y x + k ≤ rmR p y (g y) := by
  have ho := rmCycle h hm hM
  obtain ⟨t,ht,hcut⟩ := rmPrepare hm ho hc s
  let A := insert c V
  have split (u : rmA k) : u ∉ A ↔ u ∈ Vᶜ.erase c := by simp [A]
  let w := fun x => if x ∈ A then g x else t x
  have hi : Function.Involutive w := by
    intro x
    by_cases hx : x ∈ A
    · have hx' : g x ∈ A := (hg x hx).1
      simp [w,hx,hx',(hg x hx).2.1]
    · have htx := ht x ((split x).mp hx)
      simp [w,hx,(split _).mpr htx.1,htx.2.1]
  have inside (u v : rmA k) (h1 : rmR p u v + k ≤ rmR p u (w u))
      (h2 : rmR p v u + k ≤ rmR p v (w v)) : u ∈ A := by
    by_contra hu
    have hu' := (split _).mp hu
    have hv' := Finset.mem_compl.mp (Finset.mem_erase.mp hu').2
    have hlow := rmLow p (ht u hu').2.2
    rw [show w u = t u from if_neg hu] at h1
    have hnu : ¬ rmR p v u < k := fun hl =>
      rmIsolated h hm hM hv' v ⟨by omega,hl⟩
    have he : w v = v := by
      by_contra hn
      have := rmLow p (Ne.symm hn)
      omega
    have hva : v ∈ A := by
      by_contra n
      exact (ht v ((split _).mp n)).2.2 (by rw [show w v = t v from if_neg n] at he; exact he.symm)
    rw [he,rmOwn] at h2
    rw [show w v = g v from if_pos hva] at he
    have ev := (hg v hva).2.2 he
    subst v
    have hle := hcut u hu' (by omega)
    obtain ⟨b,hb,be⟩ := rmPrev ho hv'
    have h0 := (ho b hb).2.2.2
    rw [be] at h0
    have e : b = s := rmInj (h0.trans (by omega))
    exact hb (e.symm ▸ hs)
  obtain ⟨x,y,hne,h1,h2⟩ := h w hi
  have hx := inside x y h1 h2
  have hy := inside y x h2 h1
  rw [show w x = g x from if_pos hx] at h1
  rw [show w y = g y from if_pos hy] at h2
  exact ⟨x,hx,y,hy,hne,h1,h2⟩
/-- Delete one pair, leave its second endpoint single and give the first an outsider. -/
private theorem rmTwo {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m t : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p)
    (hm : rmM p V m) (hM : rmMax p V)
    {a b c : rmA k} (ha : a ∈ V) (hb : b ∈ V) (ne : a ≠ b) (hc : c ∉ V)
    (ht : rmM p ((V.erase a).erase b) t) :
    rmR p a b + k ≤ rmR p a c ∨ (rmR p b c = k ∧ rmR p c b + k ≤ rmR p c a) := by
  have ca : c ≠ a := fun he => hc (he.symm ▸ ha)
  have cb : c ≠ b := fun he => hc (he.symm ▸ hb)
  let g := rmPair a c (fun i => if i = b then b else t i)
  have ga : g a = c := by simp [g,rmPair]
  have gc : g c = a := by simp [g,rmPair,ca]
  have gb : g b = b := by simp [g,rmPair,cb.symm,ne.symm]
  have rest (x : rmA k) (hx : x ∈ insert c V) (hxa : x ≠ a) (hxb : x ≠ b)
      (hxc : x ≠ c) : g x ∈ insert c V ∧ g (g x) = x ∧ rmE p x (g x) := by
    obtain ⟨hv,hi,he⟩ := ht x (by simp [hxb,hxa,(Finset.mem_insert.mp hx).resolve_left hxc])
    simp only [Finset.mem_erase] at hv
    have tc : t x ≠ c := fun eq => hc (eq ▸ hv.2.2)
    have er : g x = t x := by simp [g,rmPair,hxa,hxb,hxc]
    rw [er]
    exact ⟨Finset.mem_insert_of_mem hv.2.2, by simp [g,rmPair,hv.2.1,hv.1,tc,hi],he⟩
  have hg : ∀ x ∈ insert c V, g x ∈ insert c V ∧ g (g x) = x ∧ (g x = x → x = b) := by
    intro x hx
    by_cases hxa : x = a
    · subst x; simp [ga,gc,ca]
    by_cases hxb : x = b
    · subst x; simp [gb,hb]
    by_cases hxc : x = c
    · subst x; simp [gc,ga,ha,ca.symm]
    obtain ⟨hv,hi,he⟩ := rest x hx hxa hxb hxc
    exact ⟨hv,hi,fun eq => ((rmNe he) eq.symm).elim⟩
  obtain ⟨x,hx,y,hy,hxy,h1,h2⟩ := rmCore h hm hM hc hb g hg
  have few (i j : rmA k) (hi : i ∈ insert c V)
      (hl : rmR p i j + k ≤ rmR p i (g i)) : i = a ∨ i = b ∨ i = c := by
    by_contra! he
    have hl' := (rest i hi he.1 he.2.1 he.2.2).2.2.1
    omega
  have aux (h1' : rmR p b c + k ≤ rmR p b (g b))
      (h2' : rmR p c b + k ≤ rmR p c (g c)) :
      rmR p b c = k ∧ rmR p c b + k ≤ rmR p c a := by
    rw [gc] at h2'
    rw [gb,rmOwn] at h1'
    have hca := rmLow p ca
    have hl : ¬ rmR p b c < k := fun hh => rmIsolated h hm hM hc b ⟨by omega,hh⟩
    exact ⟨by omega,h2'⟩
  have fx := few x y hx h1
  have fy := few y x hy h2
  rcases fx with rfl|rfl|rfl <;> rcases fy with rfl|rfl|rfl <;> try exact (hxy rfl).elim
  all_goals
    first
    | exact Or.inr (aux h1 h2)
    | exact Or.inr (aux h2 h1)
    | left; rw [ga] at h1; omega
    | left; rw [ga] at h2; omega

private theorem rmLink {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m t : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p)
    (hm : rmM p V m) (hM : rmMax p V)
    {a b : rmA k} (ha : a ∈ V) (hb : b ∈ V) (ne : a ≠ b)
    (ht : rmM p ((V.erase a).erase b) t) : rmE p a b := by
  have aux (x y : rmA k) (hx : x ∈ V) (hy : y ∈ V) (en : x ≠ y)
      (he : rmM p ((V.erase x).erase y) t) : rmR p x y < k := by
    obtain ⟨c,hc,ne'⟩ := rmAnother (rmThree hm (rmCycle h hm hM)) (rmF p y)
    have hh := (rmTwo hk h hm hM hx hy en hc he).resolve_right (fun hz => ne' (rmCenter hz.1))
    have hxc := rmLow p (show x ≠ c from fun e => hc (e ▸ hx))
    omega
  exact ⟨aux a b ha hb ne ht,aux b a hb ha ne.symm (by rw [Finset.erase_right_comm]; exact ht)⟩
private theorem rmFlip {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p)
    (hm : rmM p V m) (hM : rmMax p V)
    {a b : rmA k} (ha : a ∈ V) (hb : b ∈ V) (e : rmE p a b) :
    rmE p (m a) (m b) := by
  obtain ⟨hA,ia,ea⟩ := hm a ha
  obtain ⟨hB,ib,eb⟩ := hm b hb
  by_cases ab : m a = b
  · rw [← ab,ia]
    exact rmEs ea
  have ba : m b ≠ a := by
    intro z
    rw [← z,ib] at ab
    exact ab rfl
  have mab : m a ≠ m b := by
    intro z
    rw [z,ib] at ia
    exact rmNe e ia.symm
  have ht := rmStrip (Finset.mem_erase.mpr ⟨Ne.symm ab,
    Finset.mem_erase.mpr ⟨(rmNe e).symm,hb⟩⟩) (rmStrip ha hm rfl) rfl
  have ht' : rmM p ((((V.erase (m a)).erase (m b)).erase a).erase b) m := by
    convert ht using 1
    ext x
    simp only [Finset.mem_erase]
    tauto
  apply rmLink hk h hm hM hA hB mab
    (t := rmPair a b m)
  exact rmRebuild (by simp [ha,rmNe ea,ba.symm]) (by simp [hb,rmNe eb,Ne.symm ab])
    (rmNe e) e (rmEs e) ht'

private theorem rmSwitch {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p)
    (hm : rmM p V m) (hM : rmMax p V)
    {a b : rmA k} (ha : a ∈ V) (hb : b ∈ V) (e : rmE p a b) :
    ∃ n, rmM p V n ∧ n a = b ∧
      ∀ x ∈ V, x ≠ a → x ≠ b → m x ≠ a → m x ≠ b → n x = m x := by
  by_cases ab : m a = b
  · exact ⟨m,hm,ab,fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨hA,ia,ea⟩ := hm a ha
  obtain ⟨hB,ib,eb⟩ := hm b hb
  have ba : m b ≠ a := by
    intro z
    rw [← z,ib] at ab
    exact ab rfl
  have em := rmFlip hk h hm hM ha hb e
  have ht := rmStrip (Finset.mem_erase.mpr ⟨Ne.symm ab,
    Finset.mem_erase.mpr ⟨(rmNe e).symm,hb⟩⟩) (rmStrip ha hm rfl) rfl
  have ht' : rmM p ((((V.erase a).erase b).erase (m a)).erase (m b)) m := by
    convert ht using 1
    ext x
    simp only [Finset.mem_erase]
    tauto
  have hr : rmM p ((V.erase a).erase b) (rmPair (m a) (m b) m) :=
    rmRebuild (by simp [hA,(rmNe ea).symm,ab]) (by simp [hB,(rmNe eb).symm,ba])
      (rmNe em) em (rmEs em) ht'
  refine ⟨_,rmRebuild ha hb (rmNe e) e (rmEs e) hr,by simp [rmPair],?_⟩
  intro x _ xa xb ma mb
  have xA : x ≠ m a := fun eq => ma (by rw [eq,ia])
  have xB : x ≠ m b := fun eq => mb (by rw [eq,ib])
  simp [rmPair,xa,xb,xA,xB]

private theorem rmTogether {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p)
    (hm : rmM p V m) (hM : rmMax p V)
    {a x v b : rmA k} (ha : a ∈ V) (hx : x ∈ V) (hv : v ∈ V) (hb : b ∈ V)
    (eax : rmE p a x) (evb : rmE p v b)
    (av : a ≠ v) (ab : a ≠ b) (xv : x ≠ v) (xb : x ≠ b) :
    ∃ n, rmM p V n ∧ n a = x ∧ n v = b := by
  obtain ⟨t,ht,tx,_⟩ := rmSwitch hk h hm hM ha hx eax
  obtain ⟨n,hn,nv,ne⟩ := rmSwitch hk h ht hM hv hb evb
  exact ⟨n,hn,(ne a ha av ab (by rw [tx]; exact xv) (by rw [tx]; exact xb)).trans tx,nv⟩

private theorem rmBridge {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p)
    (hm : rmM p V m) (hM : rmMax p V)
    {x a b y : rmA k} (hx : x ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hy : y ∈ V)
    (exa : rmE p x a) (eab : rmE p a b) (eby : rmE p b y)
    (hxy : x ≠ y) : rmE p x y := by
  by_cases xb : x = b
  · rw [xb]; exact eby
  by_cases ay : a = y
  · rw [← ay]; exact exa
  obtain ⟨t,ht,ta,tb⟩ := rmTogether hk h hm hM ha hx hb hy
    (rmEs exa) eby (rmNe eab) ay xb hxy
  have e := rmFlip hk h ht hM ha hb eab
  rw [ta,tb] at e
  exact e

private theorem rmEdgeTrial {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m)
    (hM : rmMax p V) {a b c : rmA k} (ha : a ∈ V) (hb : b ∈ V) (e : rmE p a b)
    (hc : c ∉ V) :
    rmR p a b + k ≤ rmR p a c ∨ (rmR p b c = k ∧ rmR p c b + k ≤ rmR p c a) := by
  obtain ⟨t,ht,te,_⟩ := rmSwitch hk h hm hM ha hb e
  exact rmTwo hk h hm hM ha hb (rmNe e) hc (rmStrip ha ht te)

private def rmMany {k : ℕ} (p : rmP k) (V : Finset (rmA k)) (v : rmA k) : Prop :=
  ∃ a ∈ V, ∃ b ∈ V, rmE p v a ∧ rmE p v b ∧ a ≠ b

private theorem rmExtra {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {v : rmA k} (hd : rmMany p V v) (x : rmA k) :
    ∃ a ∈ V, rmE p v a ∧ a ≠ x := by
  obtain ⟨a,ha,b,hb,ea,eb,ab⟩ := hd
  by_cases ax : a = x
  · exact ⟨b,hb,eb,fun ebx => ab (ax.trans ebx.symm)⟩
  exact ⟨a,ha,ea,ax⟩

private theorem rmManyAcross {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m)
    (hM : rmMax p V) {v w : rmA k} (hv : v ∈ V) (hw : w ∈ V)
    (hd : rmMany p V v) (e : rmE p v w) : rmMany p V w := by
  obtain ⟨a,ha,ea,aw⟩ := rmExtra hd w
  obtain ⟨t,ht,te,_⟩ := rmSwitch hk h hm hM hv hw e
  have eh := rmFlip hk h ht hM hv ha ea
  rw [te] at eh
  refine ⟨v,hv,t a,(ht a ha).1,rmEs e,eh,fun en => aw ?_⟩
  rw [← te,en,(ht a ha).2.1]

private theorem rmPositive {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {v : rmA k} (hd : rmMany p V v) : ∃ a ∈ V, rmE p v a ∧ 0 < rmR p v a := by
  obtain ⟨a,ha,b,hb,ea,eb,ab⟩ := hd
  have ne : rmR p v a ≠ rmR p v b := fun he => ab (rmInj he)
  by_cases pa : 0 < rmR p v a
  · exact ⟨a,ha,ea,pa⟩
  exact ⟨b,hb,eb,by omega⟩

private theorem rmSeparate {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m)
    (hM : rmMax p V) {v w c : rmA k} (hv : v ∈ V) (hw : w ∈ V)
    (hd : rmMany p V v) (e : rmE p v w) (hc : c ∉ V) :
    rmR p v w + k ≤ rmR p v c := by
  rcases rmEdgeTrial hk h hm hM hv hw e hc with hl|⟨he,hc'⟩
  · exact hl
  obtain ⟨z,hz,ez,hp⟩ := rmPositive (rmManyAcross hk h hm hM hv hw hd e)
  have hcv := rmLow p (show c ≠ v from fun q => hc (q.symm ▸ hv))
  rcases rmEdgeTrial hk h hm hM hw hz ez hc with hl|⟨_,hl⟩ <;> omega

private theorem rmFar {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m)
    (hM : rmMax p V) {v c : rmA k} (hv : v ∈ V)
    (hd : rmMany p V v) (hc : c ∉ V) : k < rmR p v c := by
  obtain ⟨z,hz,ez,hp⟩ := rmPositive hd
  have := rmSeparate hk h hm hM hv hz hd ez hc
  omega
private theorem rmActive {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {c s : rmA k} (hc : c ∉ V) (hs : s ∈ V) (ne : rmF p s ≠ c) (g : rmA k → rmA k)
    (hg : ∀ x ∈ insert c V, g x ∈ insert c V ∧ g (g x) = x ∧ (g x = x → x = s)) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ rmR p x y + k ≤ rmR p x (g x) ∧
      rmR p y x + k ≤ rmR p y (g y) := by
  obtain ⟨x,hx,y,hy,hxy,h1,h2⟩ := rmCore h hm hM hc hs g hg
  have aux (u v : rmA k) (hu : u ∈ insert c V) (hv : v ∈ insert c V)
      (ha : rmR p u v + k ≤ rmR p u (g u)) (hb : rmR p v u + k ≤ rmR p v (g v)) :
      u ∈ V := by
    rcases Finset.mem_insert.mp hu with eqc|hu'
    · subst u
      have hcg : c ≠ g c := fun e => hc (((hg c hu).2.2 e.symm).symm ▸ hs)
      have hcv : rmR p c v < k := by have := rmLow p hcg; omega
      have nvc : ¬ rmR p v c < k := fun e => rmIsolated h hm hM hc v ⟨hcv,e⟩
      have eq : g v = v := by
        by_contra hn
        have := rmLow p (Ne.symm hn)
        omega
      rw [eq,rmOwn] at hb
      have hev := (hg v hv).2.2 eq
      exact (ne (by rw [← hev]; exact rmCenter (by omega))).elim
    exact hu'
  exact ⟨x,aux x y hx hy h1 h2,y,aux y x hy hx h2 h1,hxy,h1,h2⟩

/-- For two disjoint edges (a,x), (v,b), match (x,v) and (b,c), keeping a single.
The strict preference of x for v above the midpoint protects x. -/
private theorem rmFour {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {a x v b c : rmA k} (ha : a ∈ V) (hx : x ∈ V) (hv : v ∈ V) (hb : b ∈ V)
    (eax : rmE p a x) (evb : rmE p v b)
    (av : a ≠ v) (ab : a ≠ b) (xv : x ≠ v) (xb : x ≠ b)
    (hc : c ∉ V) (hfc : rmF p a ≠ c) (hxr : rmR p x v < k) :
    (rmR p a v ≤ k ∧ rmR p v a + k ≤ rmR p v x) ∨
    (rmR p a b ≤ k ∧ rmR p b a + k ≤ rmR p b c) ∨
    (rmR p v b + k ≤ rmR p v x ∧ rmR p b v + k ≤ rmR p b c) := by
  obtain ⟨t,ht,ta,tv⟩ := rmTogether hk h hm hM ha hx hv hb eax evb av ab xv xb
  have hr := rmStrip (Finset.mem_erase.mpr ⟨xv.symm, Finset.mem_erase.mpr ⟨av.symm,hv⟩⟩)
    (rmStrip ha ht ta) tv
  have ax := rmNe eax
  have vb := rmNe evb
  have nc (u : rmA k) (hu : u ∈ V) : u ≠ c := fun e => hc (e ▸ hu)
  let g := rmPair b c (rmPair x v (fun i => if i = a then a else t i))
  have ga : g a = a := by simp [g,rmPair,ab,nc a ha,ax,av]
  have gb : g b = c := by simp [g,rmPair]
  have gc : g c = b := by simp [g,rmPair,(nc b hb).symm]
  have gx : g x = v := by simp [g,rmPair,xb,nc x hx]
  have gv : g v = x := by simp [g,rmPair,vb,nc v hv,xv.symm]
  have rest (i : rmA k) (hi : i ∈ V) (ia : i ≠ a) (ix : i ≠ x) (iv : i ≠ v) (ib : i ≠ b) :
      g i ∈ V ∧ g (g i) = i ∧ rmE p i (g i) := by
    obtain ⟨hj,h2,he⟩ := hr i (by simp [hi,ia,ix,iv,ib])
    simp only [Finset.mem_erase] at hj
    have eg : g i = t i := by simp [g,rmPair,ia,ix,iv,ib,nc i hi]
    rw [eg]
    exact ⟨hj.2.2.2.2,by simp [g,rmPair,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,
      nc _ hj.2.2.2.2,h2],he⟩
  have hg : ∀ i ∈ insert c V, g i ∈ insert c V ∧ g (g i) = i ∧ (g i = i → i = a) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hi'|hi'
    · subst i; simp [gc,gb,hb,nc b hb]
    by_cases ia : i = a
    · subst i; simp [ga,ha]
    by_cases ix : i = x
    · subst i; simp [gx,gv,hv,xv.symm]
    by_cases iv : i = v
    · subst i; simp [gv,gx,hx,xv]
    by_cases ib : i = b
    · subst i; simp [gb,gc,(nc b hb).symm]
    obtain ⟨h0,h1,h2⟩ := rest i hi' ia ix iv ib
    exact ⟨Finset.mem_insert_of_mem h0,h1,fun e => (rmNe h2 e.symm).elim⟩
  have few (i j : rmA k) (hi : i ∈ V) (hl : rmR p i j + k ≤ rmR p i (g i)) :
      i = a ∨ i = v ∨ i = b := by
    by_contra! he
    by_cases ix : i = x
    · subst i; rw [gx] at hl; omega
    have := (rest i hi he.1 ix he.2.1 he.2.2).2.2.1
    omega
  obtain ⟨i,hi,j,hj,ne,h1,h2⟩ := rmActive h hm hM hc ha hfc g hg
  have fi := few i j hi h1
  have fj := few j i hj h2
  rcases fi with rfl|rfl|rfl <;> rcases fj with rfl|rfl|rfl <;> try exact (ne rfl).elim
  all_goals
    simp only [ga,gv,gb,rmOwn] at h1 h2
    omega
/-- If x is in the low slot opposite v and two v-neighbors are beyond that slot
after shifting by k, x and v cannot share any neighbor. -/
private theorem rmNoCommon {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {v x u w : rmA k} (hv : v ∈ V) (hx : x ∈ V) (hu : u ∈ V) (hw : w ∈ V)
    (eu : rmE p v u) (ew : rmE p v w) (uw : u ≠ w) (xv : x ≠ v)
    (hl : k ≤ rmR p v x) (ht : rmR p x v < k)
    (lu : rmR p v x < rmR p v u + k) (lw : rmR p v x < rmR p v w + k)
    {a : rmA k} (ha : a ∈ V) (ea : rmE p x a) : ¬rmE p v a := by
  intro ee
  have sub {z : rmA k} (hz : z ∈ V) (ez : rmE p v z) : rmE p x z := by
    have xz : x ≠ z := fun eq => (not_lt.mpr hl) (eq.symm ▸ ez.1)
    exact rmBridge hk h hm hM hx ha hv hz ea (rmEs ee) ez xz
  have forced {i j : rmA k} (hi : i ∈ V) (hj : j ∈ V) (ei : rmE p v i) (ej : rmE p v j)
      (ij : i ≠ j) (li : rmR p v x < rmR p v i + k)
      (lj : rmR p v x < rmR p v j + k) : rmR p j i < k := by
    obtain ⟨c,hc,nc⟩ := rmAnother (rmThree hm (rmCycle h hm hM)) (rmF p i)
    have hjc := rmLow p (show j ≠ c from fun e => hc (e ▸ hj))
    have d := rmFour hk h hm hM hi hx hv hj (rmEs (sub hi ei)) ej
      (rmNe ei).symm ij xv (rmNe (sub hj ej)) hc nc ht
    rcases d with d|d|d <;> omega
  have e : rmE p u w := ⟨forced hw hu ew eu uw.symm lw lu,forced hu hw eu ew uw lu lw⟩
  have con := rmBridge hk h hm hM hv hu hw hx eu e (rmEs (sub hw ew)) xv.symm
  exact (not_lt.mpr hl) con.1

private theorem rmCharge {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {v x u w : rmA k} (hv : v ∈ V) (hx : x ∈ V) (hu : u ∈ V) (hw : w ∈ V)
    (eu : rmE p v u) (ew : rmE p v w) (uw : u ≠ w) (xv : x ≠ v)
    (hl : k ≤ rmR p v x) (ht : rmR p x v < k)
    (lu : rmR p v x < rmR p v u + k) (lw : rmR p v x < rmR p v w + k) :
    ¬rmE p v (m x) ∧ rmR p v (m x) + k ≤ rmR p v x := by
  obtain ⟨ha,_,ea⟩ := hm x hx
  have na := rmNoCommon hk h hm hM hv hx hu hw eu ew uw xv hl ht lu lw ha ea
  have av : m x ≠ v := fun q => (not_lt.mpr hl) (q ▸ ea.2)
  obtain ⟨b,hb,eb,lb,nb⟩ : ∃ b ∈ V, rmE p v b ∧ rmR p v x < rmR p v b + k ∧
      rmF p (m x) ≠ b := by
    by_cases he : rmF p (m x) = u
    · exact ⟨w,hw,ew,lw,fun he' => uw (he.symm.trans he')⟩
    exact ⟨u,hu,eu,lu,he⟩
  have ab : m x ≠ b := fun eq => na (eq.symm ▸ eb)
  have xb : x ≠ b := fun eq => (not_lt.mpr hl) (eq.symm ▸ eb.1)
  obtain ⟨c,hc,nc⟩ := rmAnother (rmThree hm (rmCycle h hm hM)) (rmF p (m x))
  have d := rmFour hk h hm hM ha hx hv hb (rmEs ea) eb av ab xv xb hc nc ht
  refine ⟨na,?_⟩
  rcases d with d|d|d
  · exact d.2
  · have low := rmLow p (show b ≠ c from fun eq => hc (eq ▸ hb))
    have ne : rmR p (m x) b ≠ k := fun e => nb (rmCenter e)
    have e : rmE p (m x) b := ⟨by omega,by omega⟩
    have d' := rmBridge hk h hm hM hx ha hb hv ea e (rmEs eb) xv
    exact ((not_lt.mpr hl) d'.2).elim
  · omega
private def rmN {k : ℕ} (p : rmP k) (V : Finset (rmA k)) (v : rmA k) :=
  V.filter fun x => rmR p v x < k ∧ rmR p x v < k

private def rmZ {k : ℕ} (p : rmP k) (V : Finset (rmA k)) (v : rmA k) :=
  V.filter fun x => x ≠ v ∧ k ≤ rmR p v x ∧ k ≤ rmR p x v

private def rmOut {k : ℕ} (p : rmP k) (V : Finset (rmA k)) (v : rmA k) :=
  V.filter fun x => rmR p v x < k

private def rmIn {k : ℕ} (p : rmP k) (V : Finset (rmA k)) (v : rmA k) :=
  V.filter fun x => rmR p x v < k

private def rmSlots {k : ℕ} (p : rmP k) (v : rmA k) (s t : ℕ) :=
  Finset.univ.filter fun x => s ≤ rmR p v x ∧ rmR p v x < t

private theorem rmSize {k : ℕ} (p : rmP k) (v : rmA k) (s t : ℕ) (ht : t ≤ 2*k+1) :
    (rmSlots p v s t).card = t-s := by
  rw [← Nat.card_Ico]
  apply Finset.card_bij (fun x _ => rmR p v x)
  · intro x hx
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
  · exact fun _ _ _ _ e => rmInj e
  intro j hj
  obtain ⟨jl,jr⟩ := Finset.mem_Ico.mp hj
  obtain ⟨x,hx⟩ := (p.rank v).surjective ⟨j,lt_of_lt_of_le jr ht⟩
  have h0 : rmR p v x = j := congrArg Fin.val hx
  exact ⟨x,by simp [rmSlots,h0,jl,jr],h0⟩

private theorem rmWorst {k : ℕ} {p : rmP k} {V : Finset (rmA k)} {v : rmA k}
    (hd : rmMany p V v) : ∃ u ∈ V, ∃ w ∈ V, rmE p v u ∧ rmE p v w ∧ u ≠ w ∧
      rmR p v u ≤ rmR p v w ∧ ∀ x ∈ (rmN p V v).erase w, rmR p v x ≤ rmR p v u := by
  obtain ⟨x,hx,ex,_⟩ := rmExtra hd v
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image (rmN p V v) (rmR p v)
    ⟨x,Finset.mem_filter.mpr ⟨hx,ex⟩⟩
  obtain ⟨y,hy,ey,ny⟩ := rmExtra hd w
  obtain ⟨u,hu,hmax'⟩ := Finset.exists_max_image ((rmN p V v).erase w) (rmR p v)
    ⟨y,Finset.mem_erase.mpr ⟨ny,Finset.mem_filter.mpr ⟨hy,ey⟩⟩⟩
  obtain ⟨uw,hu'⟩ := Finset.mem_erase.mp hu
  exact ⟨u,(Finset.mem_filter.mp hu').1,w,(Finset.mem_filter.mp hw).1,
    (Finset.mem_filter.mp hu').2,(Finset.mem_filter.mp hw).2,uw,hmax u hu',hmax'⟩

private theorem rmLowSlots {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {v u : rmA k} (hv : v ∈ V) (hu : u ∈ V) (hd : rmMany p V v) (eu : rmE p v u)
    {x : rmA k} (hx : x ∈ rmSlots p v k (k + rmR p v u)) :
    x ∈ V ∧ x ≠ v ∧ k ≤ rmR p v x ∧ rmR p v x < rmR p v u + k := by
  obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hx).2
  have hlt := eu.1
  have hxv : x ≠ v := by
    rintro rfl
    rw [rmOwn] at hr
    omega
  refine ⟨?_,hxv,hl,by omega⟩
  by_contra n
  have := rmSeparate hk h hm hM hv hu hd eu n
  omega

/-- Row argument. Each one-way low slot uses its distinct mate in a high slot
that cannot already be occupied by a mutual neighbor. -/
private theorem rmLocal {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {v : rmA k} (hv : v ∈ V) (hd : rmMany p V v) :
    (rmN p V v).card ≤ (rmZ p V v).card + 2 := by
  obtain ⟨u,hu,w,hw,eu,ew,uw,hs,hmax⟩ := rmWorst hd
  let s := rmR p v u
  let L := rmSlots p v k (k+s)
  let A := L.filter fun x => rmR p x v < k
  let B := L.filter fun x => ¬rmR p x v < k
  let D := (rmN p V v).erase w
  have low (x : rmA k) (hx : x ∈ L) := rmLowSlots hk h hm hM hv hu hd eu hx
  have charged (x : rmA k) (hx : x ∈ A) : ¬rmE p v (m x) ∧ rmR p v (m x) < s := by
    obtain ⟨hxl,ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxv,hne,hl,hr⟩ := low x hxl
    obtain ⟨hn,hh⟩ := rmCharge hk h hm hM hv hxv hu hw eu ew uw hne hl ht hr (by omega)
    exact ⟨hn,by unfold s; omega⟩
  have inj : Set.InjOn m A := by
    intro x hx y hy e
    have h1 := (hm x (low x (Finset.mem_filter.mp hx).1).1).2.1
    have h2 := (hm y (low y (Finset.mem_filter.mp hy).1).1).2.1
    rw [e,h2] at h1
    exact h1.symm
  have dis : Disjoint D (A.image m) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hzz
    exact (charged x hx).1 (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
  have sub : D ∪ A.image m ⊆ rmSlots p v 0 (s+1) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _,?_⟩
    rcases Finset.mem_union.mp hz with hzd|hza
    · exact Nat.lt_succ_of_le (hmax z hzd)
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hza
    exact Nat.lt_succ_of_le (charged x hx).2.le
  have hs' : s < k := eu.1
  have budget := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj,
      rmSize p v 0 (s+1) (by omega)] at budget
  have hw' : w ∈ rmN p V v := Finset.mem_filter.mpr ⟨hw,ew⟩
  have cd : D.card = (rmN p V v).card - 1 := Finset.card_erase_of_mem hw'
  have cb : B.card ≤ (rmZ p V v).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hl,hn⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxv,ne,le,_⟩ := low x hl
    exact Finset.mem_filter.mpr ⟨hxv,ne,le,le_of_not_gt hn⟩
  have cab : A.card + B.card = L.card :=
    Finset.card_filter_add_card_filter_not _
  have cl : L.card = s := (rmSize p v k (k+s) (by omega)).trans (by omega)
  omega
private theorem rmTotal {k : ℕ} (p : rmP k) (V : Finset (rmA k)) (v : rmA k) :
    (rmOut p V v).card + (rmOut p Vᶜ v).card = k := by
  have d : Disjoint (rmOut p V v) (rmOut p Vᶜ v) := by
    apply Finset.disjoint_left.mpr
    exact fun _ hx hy =>
      (Finset.mem_compl.mp (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hx).1
  have eq : rmOut p V v ∪ rmOut p Vᶜ v = rmSlots p v 0 k := by
    ext x
    simp [rmOut,rmSlots]
    tauto
  rw [← Finset.card_union_of_disjoint d,eq,rmSize p v 0 k (by omega),Nat.sub_zero]

private theorem rmBalance {k : ℕ} (p : rmP k) {V : Finset (rmA k)}
    {v : rmA k} (hv : v ∈ V) :
    (rmOut p V v).card + (rmIn p V v).card + (rmZ p V v).card + 1 =
      V.card + (rmN p V v).card := by
  have he : rmOut p V v ∩ rmIn p V v = rmN p V v := by
    ext x
    simp [rmOut,rmIn,rmN]
    tauto
  have hd : Disjoint (rmOut p V v ∪ rmIn p V v) (rmZ p V v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    simp only [rmOut,rmIn,rmZ,Finset.mem_union,Finset.mem_filter] at hx hz
    omega
  have hz : (rmOut p V v ∪ rmIn p V v) ∪ rmZ p V v = V.erase v := by
    ext x
    by_cases hx : x = v
    · subst x
      simp [rmOut,rmIn,rmZ,rmOwn]
      omega
    by_cases h : x ∈ V
    · simp [rmOut,rmIn,rmZ,h,hx]
      omega
    simp [rmOut,rmIn,rmZ,h]
  have ha := Finset.card_union_add_card_inter (rmOut p V v) (rmIn p V v)
  have hb := Finset.card_union_of_disjoint hd
  rw [he] at ha
  rw [hz,Finset.card_erase_of_mem hv] at hb
  have := Finset.card_pos.mpr ⟨v,hv⟩
  omega

private theorem rmUbound {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {v : rmA k} (hv : v ∈ V) : rmOut p Vᶜ v ⊆ {rmF p (m v)} := by
  intro c hc
  obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hc
  have d := rmEdgeTrial hk h hm hM hv (hm v hv).1 (hm v hv).2.2 (Finset.mem_compl.mp hu)
  exact Finset.mem_singleton.mpr (rmCenter ((d.resolve_left (by omega)).1)).symm

private def rmRigid {k : ℕ} (p : rmP k) (V : Finset (rmA k)) (m : rmA k → rmA k)
    (v : rmA k) : Prop :=
  rmN p V v = {m v} ∧ rmOut p Vᶜ v = {rmF p (m v)} ∧ rmZ p V v = ∅

private theorem rmBound {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    {v : rmA k} (hv : v ∈ V) : (rmIn p V v).card ≤ (rmOut p V v).card ∧
      ((rmIn p V v).card = (rmOut p V v).card → rmRigid p V m v) := by
  have h1 := rmTotal p V v
  have h2 := rmBalance p hv
  have ht := Finset.card_add_card_compl V
  rw [show Fintype.card (rmA k) = 2*k+1 from Fintype.card_fin _] at ht
  have h3 := rmThree hm (rmCycle h hm hM)
  by_cases hd : rmMany p V v
  · have h4 := rmLocal hk h hm hM hv hd
    have h5 : rmOut p Vᶜ v = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hc
      have := rmFar hk h hm hM hv hd (Finset.mem_compl.mp hu)
      omega
    rw [h5,Finset.card_empty] at h1
    exact ⟨by omega,fun _ => by exfalso; omega⟩
  have dn : rmN p V v = {m v} := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hxv,ex⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_singleton.mpr
      exact of_not_not (fun ne => hd ⟨x,hxv,m v,(hm v hv).1,ex,(hm v hv).2.2,ne⟩)
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨(hm v hv).1,(hm v hv).2.2⟩)
  rw [dn,Finset.card_singleton] at h2
  have sub := rmUbound hk h hm hM hv
  have h4 := Finset.card_le_card sub
  rw [Finset.card_singleton] at h4
  refine ⟨by omega,fun eq => ⟨dn,Finset.eq_of_subset_of_card_le sub ?_,Finset.card_eq_zero.mp ?_⟩⟩
  · rw [Finset.card_singleton]
    omega
  · omega

private theorem rmAll {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V) :
    ∀ v ∈ V, rmRigid p V m v := by
  have eq : ∑ v ∈ V, (rmIn p V v).card = ∑ v ∈ V, (rmOut p V v).card := by
    have sumFilter (q : rmA k → Prop) [DecidablePred q] :
        (V.filter q).card = ∑ x ∈ V, if q x then 1 else 0 := by simp
    simp only [rmIn,rmOut,sumFilter]
    rw [Finset.sum_comm]
  have le : ∀ v ∈ V, (rmIn p V v).card ≤ (rmOut p V v).card :=
    fun _ hv => (rmBound hk h hm hM hv).1
  intro v hv
  apply (rmBound hk h hm hM hv).2
  by_contra n
  exact (ne_of_lt (Finset.sum_lt_sum le ⟨v,hv,lt_of_le_of_ne (le v hv) n⟩)) eq

private theorem rmMid {k : ℕ} {p : rmP k} {V : Finset (rmA k)} {m : rmA k → rmA k}
    (hm : rmM p V m) (hr : ∀ v ∈ V, rmRigid p V m v) {v : rmA k} (hv : v ∈ V) :
    rmF p v ∉ V ∧ rmR p (m v) (rmF p v) < k ∧ rmF p v ≠ rmF p (m v) := by
  have hv' := (hr (m v) (hm v hv).1).2.1
  rw [(hm v hv).2.1] at hv'
  have hmem : rmF p v ∈ rmOut p Vᶜ (m v) := by rw [hv']; simp
  obtain ⟨hu,hlt⟩ := Finset.mem_filter.mp hmem
  refine ⟨Finset.mem_compl.mp hu,hlt,fun eq => ?_⟩
  rw [eq,rmCut] at hlt
  exact (lt_irrefl _) hlt

private theorem rmForce {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    (hr : ∀ v ∈ V, rmRigid p V m v) {x v : rmA k} (hx : x ∈ V) (hv : v ∈ V)
    (xv : x ≠ v) (av : m x ≠ v) (ht : rmR p x v < k) :
    rmF p (m x) = rmF p v := by
  by_contra ne
  obtain ⟨ha,ia,ea⟩ := hm x hx
  obtain ⟨hb,ib,eb⟩ := hm v hv
  have ab : m x ≠ m v := fun e => xv (ia.symm.trans ((congrArg m e).trans ib))
  have xb : x ≠ m v := fun e => av ((congrArg m e).trans ib)
  obtain ⟨hc,hbc,_⟩ := rmMid hm hr hv
  have d := rmFour hk h hm hM ha hx hv hb (rmEs ea) eb av ab xv xb hc ne ht
  rcases d with d|d|d
  · have n : rmR p (m x) v ≠ k := fun e => (rmMid hm hr ha).1 ((rmCenter e).symm ▸ hv)
    have hlow := rmLow p xv.symm
    have hn : v ∈ rmN p V (m x) := Finset.mem_filter.mpr ⟨hv,by omega,by omega⟩
    rw [(hr _ ha).1,ia] at hn
    exact xv (Finset.mem_singleton.mp hn).symm
  · omega
  · omega

private theorem rmCompare {k : ℕ} {p : rmP k} {V : Finset (rmA k)}
    {m : rmA k → rmA k} (hk : 3 ≤ k) (h : rmBad p) (hm : rmM p V m) (hM : rmMax p V)
    (hr : ∀ v ∈ V, rmRigid p V m v) {x v : rmA k} (hx : x ∈ V) (hv : v ∈ V)
    (xv : x ≠ v) (av : m x ≠ v) :
    rmF p (m x) = rmF p v ∨ rmF p (m v) = rmF p x := by
  have vx : m v ≠ x := fun e => av ((congrArg m e.symm).trans (hm v hv).2.1)
  by_cases ht : rmR p x v < k
  · exact Or.inl (rmForce hk h hm hM hr hx hv xv av ht)
  by_cases ht' : rmR p v x < k
  · exact Or.inr (rmForce hk h hm hM hr hv hx xv.symm vx ht')
  have hb : x ∈ rmZ p V v := Finset.mem_filter.mpr ⟨hx,xv,le_of_not_gt ht',le_of_not_gt ht⟩
  rw [(hr v hv).2.2] at hb
  exact (Finset.notMem_empty _ hb).elim

private theorem rmOdd {k : ℕ} (hk : 3 ≤ k) (p : rmP k) : ¬rmBad p := by
  intro h
  obtain ⟨V,m,hm,hM⟩ := rmMaximum p
  obtain ⟨x,hx⟩ := rmCovered hk h hm hM
  have hr := rmAll hk h hm hM
  have hnum := rmTotal p V x
  rw [(hr x hx).2.1,Finset.card_singleton] at hnum
  have hmem : m x ∈ rmOut p V x := Finset.mem_filter.mpr ⟨(hm x hx).1,(hm x hx).2.2.1⟩
  obtain ⟨v,hv'⟩ := Finset.card_pos.mp (show 0 < ((rmOut p V x).erase (m x)).card by
    rw [Finset.card_erase_of_mem hmem]
    omega)
  obtain ⟨va,ht⟩ := Finset.mem_erase.mp hv'
  obtain ⟨hv,hl⟩ := Finset.mem_filter.mp ht
  have xv : x ≠ v := by intro e; rw [← e,rmOwn] at hl; omega
  have vb := (hm v hv).1
  have ib := (hm v hv).2.1
  have xb : x ≠ m v := fun e => va (ib.symm.trans (congrArg m e.symm))
  have ab : m x ≠ m v := fun e => xv ((hm x hx).2.1.symm.trans ((congrArg m e).trans ib))
  have h1 := rmCompare hk h hm hM hr hx hv xv va.symm
  have h2 := rmCompare hk h hm hM hr hx vb xb ab
  rw [ib] at h2
  have nx := (rmMid hm hr hx).2.2
  have nv := (rmMid hm hr hv).2.2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact nv (h1.symm.trans h2)
  · exact nx (h2.symm.trans h1.symm)
  · exact nx (h1.symm.trans h2.symm)
  · exact nv (h2.trans h1.symm)

private theorem rmThreshold {k : ℕ} (hk : 3 ≤ k) : Roommates.stabilityThreshold (2*k+1) ≤ k := by
  apply Roommates.stabilityThreshold_le (by omega)
  intro p
  by_contra no
  apply rmOdd hk p
  intro g hi
  let μ : Roommates.Matching (rmA k) := ⟨⟨g,g,hi,hi⟩,hi⟩
  have bad : ¬Roommates.IsKStable ⊤ p.partnerRank k μ := fun hs => no ⟨μ,hs⟩
  have ok : Roommates.IsAcceptable ⊤ μ := by
    intro i
    by_cases ei : μ.val i = i
    · exact Or.inl ei
    exact Or.inr ((SimpleGraph.top_adj _ _).2 (Ne.symm ei))
  have nb : ¬∀ i j, ¬Roommates.IsKBlockingPair ⊤ p.partnerRank k μ i j :=
    fun e => bad ⟨ok,e⟩
  push Not at nb
  obtain ⟨i,j,adj,_,h1,h2⟩ := nb
  change rmR p i j + 1 + k ≤ rmR p i (g i) + 1 at h1
  change rmR p j i + 1 + k ≤ rmR p j (g j) + 1 at h2
  exact ⟨i,j,(SimpleGraph.top_adj _ _).1 adj,by omega,by omega⟩

theorem Opn.stability_threshold_tight_refuted :
    ¬ (∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ N ≥ N₀, Roommates.stabilityThreshold N = (N + 1) / 2) := by
  rintro ⟨k,hk,he⟩
  have hu := rmThreshold hk
  rw [he _ (by omega)] at hu
  omega

