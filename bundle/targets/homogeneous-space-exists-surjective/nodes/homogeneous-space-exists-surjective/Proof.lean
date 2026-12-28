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
import Defs.TopologyHomogeneous

/-! Conjectures around homogeneous topological spaces — imported from google-deepmind/formal-conjectures (FormalConjectures/Paper/Homogenous.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open TopologicalSpace Topology Filter Set
open scoped Cardinal

/- Formalized by Ranbaixin with OpenAI Codex (GPT-6).
We use the strategy described in the public mathematical summary at
https://lefttosolve.com/p/Homogeneous.homogeneousSpace_exists_surjective
(Left to Solve credits asieke on 24 December 2026 and links PRs 93204
and 349374. The page marked statement verification pending.) Our implementation
uses finite trees and multiplicities 0, 1 and at least 2 to turn each
coordinate split into a reversible permutation. We prove pointed
absorption for every profinite space, then cover arbitrary compact
Hausdorff spaces via ultrafilters. The prior Lean source was not used. -/

private def hcPut {V : Type} (p : V) : Option Bool → List V → List V
  | none, l => l
  | some false, l => p :: l
  | some true, l => p :: p :: l

private def hcGet {V : Type} [DecidableEq V] (p : V) (l : List V) :
    Option (Option Bool × List V) :=
  if p ∉ l then some (none,l)
  else match l with
  | [] => none
  | b :: t =>
    if b ≠ p then none
    else if p ∉ t then some (some false,t)
    else match t with
    | [] => none
    | c :: r => if c = p ∧ p ∉ r then some (some true,r) else none

private theorem hcGetPut {V : Type} [DecidableEq V] (p : V) (l : List V) (h : p ∉ l)
    (b : Option Bool) : hcGet p (hcPut p b l) = some (b,l) := by
  cases b with
  | none => simp [hcGet,hcPut,h]
  | some a => cases a <;> simp [hcGet,hcPut,h]

private theorem hcGetSpec {V : Type} [DecidableEq V] {p : V} {l t : List V} {a : Option Bool}
    (h : hcGet p l = some (a,t)) : p ∉ t ∧ l = hcPut p a t := by
  unfold hcGet at h
  split at h
  · rename_i hp
    cases h
    exact ⟨hp,rfl⟩
  split at h
  · contradiction
  split at h
  · contradiction
  · rename_i b u _ hb
    have eb : b = p := not_not.mp hb
    subst b
    split at h
    · rename_i hp
      cases h
      exact ⟨hp,rfl⟩
    · split at h
      · contradiction
      · split at h
        · rename_i hp
          cases h
          exact ⟨hp.2,by rw [hp.1]; rfl⟩
        · contradiction

private def hcExchange (rev : Bool) : ℕ → Option Bool → ℕ × Option Bool :=
  match rev with
  | false => fun n b => match b with
    | none => (2*n,some true)
    | some true => (2*n+1,some true)
    | some false => if n%2 = 0 then (n/2,none) else (n/2,some false)
  | true => fun n b => match b with
    | none => (2*n,some false)
    | some false => (2*n+1,some false)
    | some true => if n%2 = 0 then (n/2,none) else (n/2,some true)

private theorem hcExchangeBack (r : Bool) (n : ℕ) (b : Option Bool) :
    hcExchange (!r) (hcExchange r n b).1 (hcExchange r n b).2 = (n,b) := by
  have h0 : 2*n % 2 = 0 := by omega
  by_cases hn : n % 2 = 0
  all_goals cases r <;> rcases b with _|(_|_) <;> simp [hcExchange,hn,h0] <;> omega

private def hcToggle {V : Type} [DecidableEq V] (p : V) (rev : Bool) (n : ℕ) (l : List V) :
    ℕ × List V :=
  match hcGet p l with
  | none => (n,l)
  | some (b,t) =>
    let e := hcExchange rev n b
    (e.1, hcPut p e.2 t)

private theorem hcToggleBack {V : Type} [DecidableEq V] (p : V) (r : Bool) (n : ℕ) (l : List V) :
    hcToggle p (!r) (hcToggle p r n l).1 (hcToggle p r n l).2 = (n,l) := by
  cases h : hcGet p l with
  | none => simp [hcToggle,h]
  | some a =>
    obtain ⟨b,t⟩ := a
    obtain ⟨ht,he⟩ := hcGetSpec h
    simp only [hcToggle,h,hcGetPut p t ht,hcExchangeBack]
    rw [he]

/- Changes to a list commute with relabellings fixing and reflecting the chosen coordinate. -/

private theorem hcGetMap {V : Type} [DecidableEq V] {p : V} {f : V → V}
    (hf : ∀ x, f x = p ↔ x = p) (l : List V) :
    hcGet p (l.map f) = (hcGet p l).map (fun a => (a.1,a.2.map f)) := by
  have hm (s : List V) : p ∈ s.map f ↔ p ∈ s := by
    simp [List.mem_map,hf]
  rcases l with _|⟨b,_|⟨c,t⟩⟩
  · simp [hcGet]
  · by_cases hb : b = p <;> simp [hcGet,hf,hb,eq_comm (a := p)]
  · by_cases hb : b = p <;> by_cases hc : c = p <;> by_cases h : p ∈ t <;>
      simp [hcGet,hf,hm,hb,hc,h,eq_comm (a := p)]

private theorem hcToggleMap {V : Type} [DecidableEq V] {p : V} {f : V → V}
    (hf : ∀ x, f x = p ↔ x = p) (r : Bool) (n : ℕ) (l : List V) :
    hcToggle p r n (l.map f) =
      ((hcToggle p r n l).1, (hcToggle p r n l).2.map f) := by
  have hm (s : List V) (b : Option Bool) : (hcPut p b s).map f = hcPut p b (s.map f) := by
    rcases b with _|(_|_) <;> simp [hcPut,(hf p).mpr rfl]
  unfold hcToggle
  rw [hcGetMap hf]
  cases hcGet p l with
  | none => rfl
  | some a => rcases a with ⟨b,t⟩; simp [hm]

private theorem hcToggleAway {V : Type} [DecidableEq V] (p : V) (r : Bool) (n : ℕ) (l : List V)
    (x : V) (h : x ≠ p) :
    (hcToggle p r n l).2.count x = l.count x := by
  have hm (s : List V) (b : Option Bool) : (hcPut p b s).count x = s.count x := by
    rcases b with _|(_|_) <;> simp [hcPut,List.count_cons_of_ne h.symm]
  cases e : hcGet p l with
  | none => simp [hcToggle,e]
  | some a =>
    obtain ⟨b,t⟩ := a
    obtain ⟨_,he⟩ := hcGetSpec e
    simp only [hcToggle,e,hm]
    rw [he,hm]

private theorem hcToggleHere {V : Type} [DecidableEq V] (p : V) (n : ℕ) (l : List V) :
    2 ≤ (hcToggle p false n l).2.count p ↔ l.count p ≠ 1 := by
  cases e : hcGet p l with
  | none =>
    have hp : p ∈ l := by
      by_contra h
      simp [hcGet,h] at e
    have hn : l.count p ≠ 0 := by simpa [List.count_eq_zero] using hp
    simp only [hcToggle,e]
    omega
  | some a =>
    obtain ⟨b,t⟩ := a
    obtain ⟨ht,he⟩ := hcGetSpec e
    have h0 : t.count p = 0 := List.count_eq_zero.mpr ht
    simp only [hcToggle,e]
    rw [he]
    rcases b with _|(_|_) <;> by_cases hn : n % 2 = 0 <;> simp [hcExchange,hn,hcPut,h0]

/- A coordinate has a label, a copy number and a finite list of earlier coordinates. -/

private abbrev hcTree (A : Type) := WType (fun a : A × ℕ × ℕ => Fin a.2.2)

private def hcPack {A : Type} (a : A) (n : ℕ) (l : List (hcTree A)) : hcTree A :=
  WType.mk (a,n,l.length) l.get

private def hcUnpack {A : Type} (t : hcTree A) : A × ℕ × List (hcTree A) :=
  match t with
  | WType.mk a f => (a.1,a.2.1,List.ofFn f)

private theorem hcUnpackPack {A : Type} (a : A) (n : ℕ) (l : List (hcTree A)) :
    hcUnpack (hcPack a n l) = (a,n,l) := by
  simp [hcPack,hcUnpack]

private theorem hcPackOfFn {A : Type} (a : A) (n d : ℕ) (f : Fin d → hcTree A) :
    hcPack a n (List.ofFn f) = WType.mk (a,n,d) f := by
  unfold hcPack
  have hh : ∀ (m : ℕ) (g : Fin m → hcTree A), List.ofFn f = List.ofFn g →
      (WType.mk (a,n,m) g : hcTree A) = WType.mk (a,n,d) f := by
    intro m g h
    have e : d = m := by simpa using congrArg List.length h
    subst m
    rw [List.ofFn_inj.mp h]
  apply hh
  exact (List.ofFn_get _).symm

private theorem hcPackUnpack {A : Type} (t : hcTree A) :
    hcPack (hcUnpack t).1 (hcUnpack t).2.1 (hcUnpack t).2.2 = t := by
  obtain ⟨⟨a,n,d⟩,f⟩ := t
  exact hcPackOfFn a n d f

private abbrev hcHead {A : Type} (t : hcTree A) := (hcUnpack t).1

private abbrev hcList {A : Type} (t : hcTree A) := (hcUnpack t).2.2

private abbrev hcBase {A : Type} (a : A) := hcPack a 0 []

private def hcCount {A : Type} [DecidableEq (hcTree A)] (t u : hcTree A) : ℕ :=
  (hcList t).count u

private theorem hcInduct {A : Type} {P : hcTree A → Prop}
    (h : ∀ a n l, (∀ t ∈ l, P t) → P (hcPack a n l)) (t : hcTree A) : P t := by
  induction t with
  | mk a f ih =>
    obtain ⟨c,n,d⟩ := a
    rw [← hcPackOfFn c n d f]
    apply h
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact ih i

private def hcStep {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool)
    (a : A) (n : ℕ) (l : List (hcTree A)) : ℕ × List (hcTree A) :=
  if b a then hcToggle (hcBase i) r n l else (n,l)

private def hcMove {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool) :
    hcTree A → hcTree A :=
  WType.elim (hcTree A) (fun s =>
    let e := hcStep i r b s.1.1 s.1.2.1 (List.ofFn s.2)
    hcPack s.1.1 e.1 e.2)

private theorem hcMovePack {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool)
    (a : A) (n : ℕ) (l : List (hcTree A)) :
    hcMove i r b (hcPack a n l) =
      let e := hcStep i r b a n (l.map (hcMove i r b))
      hcPack a e.1 e.2 := by
  have eq : l.map (hcMove i r b) = List.ofFn (fun k => hcMove i r b (l.get k)) := by
    rw [← Function.comp_def (hcMove i r b) l.get, ← List.map_ofFn, List.ofFn_get]
  rw [eq]
  rfl

/- The permutation fixes its pivot and respects incidence counts away from that pivot. -/

private theorem hcMoveHead {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool)
    (t : hcTree A) : hcHead (hcMove i r b t) = hcHead t := by
  induction t using hcInduct with
  | h a n l _ => simp only [hcMovePack,hcHead,hcUnpackPack]

private theorem hcMoveAt {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool)
    (bi : b i = false) : hcMove i r b (hcBase i) = hcBase i := by
  simp [hcBase,hcMovePack,hcStep,bi]

private theorem hcPackEq {A : Type} {a i : A} (n : ℕ) (l : List (hcTree A)) :
    hcPack a n l = hcBase i ↔ a = i ∧ n = 0 ∧ l = [] := by
  constructor
  · intro h
    simpa [hcBase,hcUnpackPack] using congrArg hcUnpack h
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private theorem hcMoveBase {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool)
    (bi : b i = false) (t : hcTree A) : hcMove i r b t = hcBase i ↔ t = hcBase i := by
  induction t using hcInduct with
  | h a n l _ =>
    by_cases hi : a = i
    · subst a
      simp [hcMovePack,hcPackEq,hcStep,bi]
    · simp [hcMovePack,hcPackEq,hi]

private theorem hcMoveBack {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool)
    (bi : b i = false) (t : hcTree A) : hcMove i (!r) b (hcMove i r b t) = t := by
  induction t using hcInduct with
  | h a n l ih =>
    have eq : (l.map (hcMove i r b)).map (hcMove i (!r) b) = l := by
      rw [List.map_map]
      exact List.map_congr_left (g := id) (fun v hv => ih v hv) |>.trans (List.map_id _)
    cases ha : b a with
    | false => simp [hcMovePack,hcStep,ha,eq]
    | true =>
      simp only [hcMovePack,hcStep,ha,if_true]
      have hm := hcToggleMap (hcMoveBase i (!r) b bi) r n (l.map (hcMove i r b))
      rw [eq] at hm
      have e1 := congrArg Prod.fst hm
      have e2 := congrArg Prod.snd hm
      dsimp at e1 e2
      rw [← e1, ← e2, hcToggleBack]

private theorem hcMoveOnto {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool)
    (bi : b i = false) : Function.Bijective (hcMove i r b) := by
  refine ⟨Function.LeftInverse.injective (hcMoveBack i r b bi), ?_⟩
  intro t
  exact ⟨_,by simpa using hcMoveBack i (!r) b bi t⟩

private theorem hcMoveList {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool)
    (t : hcTree A) : hcList (hcMove i r b t) =
      (hcStep i r b (hcHead t) (hcUnpack t).2.1 ((hcList t).map (hcMove i r b))).2 := by
  induction t using hcInduct with
  | h a n l _ => simp only [hcMovePack,hcHead,hcList,hcUnpackPack]

private theorem hcMoveAway {A : Type} [DecidableEq (hcTree A)] (i : A) (r : Bool) (b : A → Bool)
    (bi : b i = false) (t u : hcTree A) (hu : u ≠ hcBase i) :
    hcCount (hcMove i r b t) (hcMove i r b u) = hcCount t u := by
  have hne : hcMove i r b u ≠ hcBase i := fun e => hu ((hcMoveBase i r b bi u).mp e)
  unfold hcCount
  rw [hcMoveList]
  have h1 := List.count_map_of_injective (hcList t) _ (hcMoveOnto i r b bi).1 u
  unfold hcStep
  split
  · exact (hcToggleAway _ _ _ _ _ hne).trans h1
  · exact h1

private theorem hcMoveHere {A : Type} [DecidableEq (hcTree A)] (i : A) (b : A → Bool)
    (bi : b i = false) (t : hcTree A) :
    2 ≤ hcCount (hcMove i false b t) (hcBase i) ↔
      2 ≤ hcCount t (hcBase i) ∨ (b (hcHead t) = true ∧ hcCount t (hcBase i) = 0) := by
  have e := List.count_map_of_injective (hcList t) _ (hcMoveOnto i false b bi).1 (hcBase i)
  rw [hcMoveAt i false b bi] at e
  unfold hcCount
  rw [hcMoveList]
  cases h : b (hcHead t) with
  | false => simp [hcStep,h,e]
  | true =>
    simp only [hcStep,h,if_true,hcToggleHere,e,true_and]
    omega

/- A repeated entry imposes a unary restriction. Two coordinates with
zero counts in both directions satisfy a pairwise incompatibility rule. -/

private abbrev hcLabels (A X : Type) := A → A → X → Bool

private def hcPair {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (w : hcTree A → X) (t u : hcTree A) : Prop :=
  (2 ≤ hcCount t u → C (hcHead t) (hcHead u) (w t) = false) ∧
  (2 ≤ hcCount u t → C (hcHead u) (hcHead t) (w u) = false) ∧
  (hcCount t u = 0 → hcCount u t = 0 →
    C (hcHead t) (hcHead u) (w t) = false ∨ C (hcHead u) (hcHead t) (w u) = false)

private def hcValid {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (w : hcTree A → X) : Prop := ∀ t u, hcPair C w t u

private abbrev hcSpace {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X) :=
  {w : hcTree A → X // hcValid C w}

private abbrev hcFiber {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X) (i : A) (x : X) :=
  {w : hcTree A → X // hcValid C w ∧ w (hcBase i) = x}

private theorem hcPairComm {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (w : hcTree A → X) (t u : hcTree A) :
    hcPair C w t u ↔ hcPair C w u t := by
  unfold hcPair
  tauto

private theorem hcBaseHead {A : Type} (i : A) : hcHead (hcBase i) = i := by
  simp [hcHead,hcBase,hcUnpackPack]

private theorem hcBaseCount {A : Type} [DecidableEq (hcTree A)] (i : A) (u : hcTree A) :
    hcCount (hcBase i) u = 0 := by
  simp [hcCount,hcList,hcBase,hcUnpackPack]

private theorem hcPairBase {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (w : hcTree A → X) (i : A) (t : hcTree A) :
    hcPair C w t (hcBase i) ↔
      ((2 ≤ hcCount t (hcBase i) ∨
        (C i (hcHead t) (w (hcBase i)) = true ∧ hcCount t (hcBase i) = 0)) →
        C (hcHead t) i (w t) = false) := by
  cases h : C i (hcHead t) (w (hcBase i)) <;>
    simp [hcPair,hcBaseCount,hcBaseHead,h]
  tauto

private theorem hcTransfer {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (ci : ∀ i x, C i i x = false) (x : X) (cx : ∀ i j, C i j x = false)
    (i : A) (w v : hcTree A → X) (hv : v (hcBase i) = x)
    (hm : ∀ t, t ≠ hcBase i →
      v (hcMove i false (fun a => C i a (w (hcBase i))) t) = w t) :
    hcValid C w ↔ hcValid C v := by
  let b (a : A) := C i a (w (hcBase i))
  have bi : b i = false := ci i _
  let m := hcMove i false b
  have h0 : m (hcBase i) = hcBase i := hcMoveAt i false b bi
  have hp (t : hcTree A) : hcPair C w t (hcBase i) ↔ hcPair C v (m t) (m (hcBase i)) := by
    rw [h0,hcPairBase,hcPairBase,hv,cx]
    by_cases h : t = hcBase i
    · subst t
      simp [h0,hcBaseHead,ci]
    · dsimp only [m]
      rw [hcMoveHere i b bi,hcMoveHead,hm t h]
      simp [b]
  have ht (t u : hcTree A) : hcPair C w t u ↔ hcPair C v (m t) (m u) := by
    by_cases h : u = hcBase i
    · subst u
      exact hp t
    by_cases g : t = hcBase i
    · subst t
      exact (hcPairComm C w _ _).trans ((hp u).trans (hcPairComm C v _ _))
    · dsimp only [m,hcPair]
      rw [hcMoveAway i false b bi t u h,hcMoveAway i false b bi u t g,
        hcMoveHead,hcMoveHead,hm t g,hm u h]
  constructor
  · intro hw t u
    obtain ⟨t,rfl⟩ := (hcMoveOnto i false b bi).2 t
    obtain ⟨u,rfl⟩ := (hcMoveOnto i false b bi).2 u
    exact (ht t u).mp (hw t u)
  · exact fun h t u => (ht t u).mpr (h _ _)

/- Changing the pivot value and reindexing gives the required bijection. -/

private def hcShift {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X) (i : A)
    (r : Bool) (z y : X) (w : hcTree A → X) (t : hcTree A) : X :=
  if t = hcBase i then y else w (hcMove i r (fun a => C i a z) t)

private theorem hcShiftPivot {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X) (i : A)
    (r : Bool) (z y : X) (w : hcTree A → X) :
    hcShift C i r z y w (hcBase i) = y := by simp [hcShift]

private theorem hcShiftUndo {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (ci : ∀ i x, C i i x = false) (i : A) (r : Bool) (z y : X) (w : hcTree A → X) :
    hcShift C i r z (w (hcBase i)) (hcShift C i (!r) z y w) = w := by
  let b (a : A) := C i a z
  have bi : b i = false := ci i z
  funext t
  by_cases h : t = hcBase i
  · subst t
    apply hcShiftPivot
  have hn : hcMove i r b t ≠ hcBase i := fun e => h ((hcMoveBase i r b bi t).mp e)
  unfold hcShift
  rw [if_neg h,if_neg hn,hcMoveBack i r b bi]

private theorem hcShiftValid {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (ci : ∀ i x, C i i x = false) (x : X) (cx : ∀ i j, C i j x = false)
    (i : A) (w : hcTree A → X) :
    hcValid C w ↔ hcValid C (hcShift C i true (w (hcBase i)) x w) := by
  apply hcTransfer C ci x cx i w _ (hcShiftPivot _ _ _ _ _ _)
  intro t h
  let b (a : A) := C i a (w (hcBase i))
  have bi : b i = false := ci i _
  have hn : hcMove i false b t ≠ hcBase i := fun e => h ((hcMoveBase i false b bi t).mp e)
  unfold hcShift
  rw [if_neg hn]
  exact congrArg w (hcMoveBack i false b bi t)

private theorem hcBackValid {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (ci : ∀ i x, C i i x = false) (x : X) (cx : ∀ i j, C i j x = false)
    (i : A) (z : X) (v : hcFiber C i x) :
    hcValid C (hcShift C i false z z v.val) := by
  apply (hcShiftValid C ci x cx i _).mpr
  rw [hcShiftPivot]
  have h := hcShiftUndo C ci i true z z v.val
  rw [v.property.2,Bool.not_true] at h
  rw [h]
  exact v.property.1

private def hcEquiv {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (ci : ∀ i x, C i i x = false) (x : X) (cx : ∀ i j, C i j x = false)
    (i : A) : hcSpace C ≃ X × hcFiber C i x where
  toFun w := (w.val (hcBase i), ⟨hcShift C i true (w.val (hcBase i)) x w.val,
    (hcShiftValid C ci x cx i w.val).mp w.property, hcShiftPivot _ _ _ _ _ _⟩)
  invFun p := ⟨hcShift C i false p.1 p.1 p.2.val, hcBackValid C ci x cx i p.1 p.2⟩
  left_inv w := Subtype.ext (hcShiftUndo C ci i false (w.val (hcBase i)) x w.val)
  right_inv p := by
    apply Prod.ext
    · apply hcShiftPivot
    · apply Subtype.ext
      dsimp only
      rw [hcShiftPivot]
      have h := hcShiftUndo C ci i true p.1 p.1 p.2.val
      rw [p.2.property.2] at h
      exact h

/- Each new coordinate index is locally constant by induction on its finite tree. -/

private theorem hcMoveEvent {A P : Type} [DecidableEq (hcTree A)] {l : Filter P}
    (i : A) (r : Bool) {b : P → A → Bool} {d : A → Bool}
    (hb : ∀ a, ∀ᶠ p in l, b p a = d a) (t : hcTree A) :
    ∀ᶠ p in l, hcMove i r (b p) t = hcMove i r d t := by
  induction t using hcInduct with
  | h a n s ih =>
    have ht : ∀ᶠ p in l, ∀ j : Fin s.length,
        hcMove i r (b p) (s.get j) = hcMove i r d (s.get j) :=
      eventually_all.mpr fun j => ih _ (s.get_mem _)
    filter_upwards [ht,hb a] with p hs ha
    have he : s.map (hcMove i r (b p)) = s.map (hcMove i r d) := by
      apply List.map_congr_left
      intro t h
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
      exact hs j
    simp only [hcMovePack,hcStep,he,ha]

private theorem hcShiftCont {A X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    [DecidableEq (hcTree A)] (C : hcLabels A X) (hc : ∀ i j, Continuous (C i j))
    (i : A) (r : Bool) (z y : P → X) (w : P → hcTree A → X)
    (hz : Continuous z) (hy : Continuous y) (hw : Continuous w) :
    Continuous (fun p => hcShift C i r (z p) (y p) (w p)) := by
  apply continuous_pi
  intro t
  by_cases ht : t = hcBase i
  · subst t
    simpa only [hcShiftPivot] using hy
  simp only [hcShift,if_neg ht]
  apply continuous_iff_continuousAt.mpr
  intro p
  let b (u : P) (a : A) := C i a (z u)
  have hb (a : A) : ∀ᶠ u in 𝓝 p, b u a = b p a := by
    have he : Tendsto (fun u => b u a) (𝓝 p) (𝓝 (b p a)) := ((hc i a).comp hz).continuousAt
    rw [nhds_discrete Bool] at he
    exact tendsto_pure.mp he
  have he := hcMoveEvent i r (b := b) (d := b p) hb t
  apply (((continuous_apply (hcMove i r (b p) t)).comp hw).continuousAt).congr_of_eventuallyEq
  filter_upwards [he] with u hu
  exact congrArg (w u) hu

private theorem hcSplit {A X : Type} [TopologicalSpace X] [DecidableEq (hcTree A)]
    (C : hcLabels A X) (ci : ∀ i x, C i i x = false) (x : X)
    (cx : ∀ i j, C i j x = false) (hc : ∀ i j, Continuous (C i j)) (i : A) :
    ∃ e : hcSpace C ≃ₜ X × hcFiber C i x, ∀ w, (e w).1 = w.val (hcBase i) := by
  let e := hcEquiv C ci x cx i
  have hf : Continuous e := by
    have hz := (continuous_apply (hcBase i) : Continuous (fun w : hcTree A → X =>
      w (hcBase i))).comp (continuous_subtype_val (p := hcValid C))
    exact hz.prodMk ((hcShiftCont C hc i true _ _ _ hz
      (continuous_const (y := x)) continuous_subtype_val).subtype_mk _)
  have hg : Continuous e.symm := by
    exact (hcShiftCont C hc i false _ _ _ continuous_fst continuous_fst
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact ⟨⟨e,hf,hg⟩,fun _ => rfl⟩

/- The space of admissible configurations is closed and contains a constant point. -/

private theorem hcClosedIf {Z : Type} [TopologicalSpace Z] (P : Prop) {f : Z → Prop}
    (h : IsClosed {p | f p}) : IsClosed {p | P → f p} := by
  by_cases hp : P
  · simpa only [hp,true_implies] using h
  · simp [hp]

private theorem hcClosedPair {A X : Type} [TopologicalSpace X] [DecidableEq (hcTree A)]
    (C : hcLabels A X) (hc : ∀ i j, Continuous (C i j)) (t u : hcTree A) :
    IsClosed {w : hcTree A → X | hcPair C w t u} := by
  have h (t u : hcTree A) :
      IsClosed {w : hcTree A → X | C (hcHead t) (hcHead u) (w t) = false} :=
    isClosed_eq ((hc _ _).comp (continuous_apply t)) continuous_const
  exact (hcClosedIf _ (h t u)).inter ((hcClosedIf _ (h u t)).inter
    (hcClosedIf _ (hcClosedIf _ ((h t u).union (h u t)))))

private theorem hcCompact {A X : Type} [TopologicalSpace X] [CompactSpace X]
    [DecidableEq (hcTree A)] (C : hcLabels A X) (hc : ∀ i j, Continuous (C i j)) :
    CompactSpace (hcSpace C) := by
  have h : IsClosed {w : hcTree A → X | hcValid C w} := by
    simp only [hcValid,Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun u => hcClosedPair C hc t u
  exact isCompact_iff_compactSpace.mp h.isCompact

private theorem hcPoint {A X : Type} [DecidableEq (hcTree A)] (C : hcLabels A X)
    (x : X) (cx : ∀ i j, C i j x = false) : Nonempty (hcSpace C) := by
  refine ⟨⟨fun _ => x, ?_⟩⟩
  intro t u
  simp [hcPair,cx]

/- A well-ordered set of rows carries a graph of prescribed clopen tests.
Any admissible assignment must attain the distinguished point by Cantor's theorem. -/

private theorem hcIndicators {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (x y : X) :
    ∃ f : X → Bool, Continuous f ∧ f x = false ∧ (y ≠ x → f y = true) := by
  by_cases he : y = x
  · exact ⟨fun _ => false,continuous_const,rfl,fun h => (h he).elim⟩
  obtain ⟨s,hs,hy,hx⟩ := exists_isClopen_of_totally_separated he
  refine ⟨s.boolIndicator, (continuous_boolIndicator_iff_isClopen _).mpr hs, ?_, ?_⟩
  · exact (s.notMem_iff_boolIndicator x).mp hx
  · exact fun _ => (s.mem_iff_boolIndicator y).mp hy

private theorem hcLabelsExist {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (x : X) :
    ∃ (A : Type) (C : hcLabels A X), (∀ i z, C i i z = false) ∧
      (∀ i j, C i j x = false) ∧ (∀ i j, Continuous (C i j)) ∧
      ∀ f : A → X, (∀ i j, C i j (f i) = false ∨ C j i (f j) = false) → ∃ i, f i = x := by
  classical
  choose D hD hDx hDy using hcIndicators x
  let A := Set X × (Set X → X)
  let R := @WellOrderingRel (Set X)
  have hw : IsWellOrder (Set X) R := WellOrderingRel.isWellOrder
  let C : hcLabels A X := fun i j =>
    if R i.1 j.1 then D (j.2 i.1) else if R j.1 i.1 then D (i.2 j.1) else fun _ => false
  refine ⟨A,C,?_,?_,?_,?_⟩
  · intro i z
    simp [C,irrefl (r := R)]
  · intro i j
    unfold C
    split
    · exact hDx _
    split
    · exact hDx _
    · rfl
  · intro i j
    unfold C
    split
    · exact hD _
    split
    · exact hD _
    · exact continuous_const
  intro f hf
  by_contra! hn
  let F (i : Set X) (g : ∀ j, R j i → X) := f (i,fun j => if h : R j i then g j h else x)
  let d : Set X → X := hw.wf.fix F
  let v (i : Set X) : A := (i,fun j => if R j i then d j else x)
  have hd (i : Set X) : d i = f (v i) := by
    change hw.wf.fix F i = _
    rw [WellFounded.fix_eq]
    simp [F,v,d]
  have hne (i j : Set X) (h : R i j) : d i ≠ d j := by
    intro e
    have h1 : C (v i) (v j) = D (d i) := by simp [C,v,h]
    have h2 : C (v j) (v i) = D (d i) := by simp [C,v,h,asymm h]
    have hn' : D (d i) (d i) = true := hDy _ (by rw [hd]; exact hn _)
    have h3 := hf (v i) (v j)
    rw [h1,h2,← hd,← hd j,← e,hn'] at h3
    simp at h3
  apply Function.cantor_injective d
  intro i j e
  rcases trichotomous_of R i j with h|h|h
  · exact (hne i j h e).elim
  · exact h
  · exact (hne j i h e.symm).elim

/- With a pointed factor available at every index, a shift absorbs one additional copy. -/

private def hcAbsorb {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) : Prop :=
  ∃ e : Y ≃ₜ X × Y, e y = (x,y)

private theorem hcAbsorbSeq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : ℕ → Type} [∀ n, TopologicalSpace (F n)]
    (x : X) (y : ℕ → Y) (e : ∀ n, Y ≃ₜ X × F n)
    (he : ∀ n, (e n (y n)).1 = x) : hcAbsorb x y := by
  let h (w : ℕ → Y) : X × (ℕ → Y) :=
    ((e 0 (w 0)).1, fun n => (e n).symm ((e (n+1) (w (n+1))).1, (e n (w n)).2))
  let l (z : X × (ℕ → Y)) (n : ℕ) := match n with
    | 0 => z.1
    | i+1 => (e i (z.2 i)).1
  let g (z : X × (ℕ → Y)) : ℕ → Y := fun n =>
    (e n).symm (l z n,(e n (z.2 n)).2)
  have hL : Function.LeftInverse g h := by
    intro w
    funext n
    cases n <;> simp [h,g,l]
  have hR : Function.RightInverse g h := by
    intro z
    apply Prod.ext
    · simp [h,g,l]
    · funext n
      simp [h,g,l]
  have hh : Continuous h := by
    exact (((e 0).continuous.comp (continuous_apply 0)).fst).prodMk
      (continuous_pi fun n => (e n).symm.continuous.comp
        ((((e (n+1)).continuous.comp (continuous_apply (n+1))).fst).prodMk
        (((e n).continuous.comp (continuous_apply n)).snd)))
  have hg : Continuous g := by
    have hl (n) : Continuous (fun z => l z n) := by
      cases n with
      | zero => exact continuous_fst
      | succ j =>
        exact ((e j).continuous.comp ((continuous_apply j).comp continuous_snd)).fst
    exact continuous_pi fun n => (e n).symm.continuous.comp
      ((hl n).prodMk ((e n).continuous.comp ((continuous_apply n).comp continuous_snd)).snd)
  refine ⟨⟨⟨h,g,hL,hR⟩,hh,hg⟩,?_⟩
  change h y = (x,y)
  apply Prod.ext
  · exact he _
  · funext n
    change (e n).symm ((e (n+1) (y (n+1))).1, (e n (y n)).2) = y n
    rw [he (n+1), ← he n]
    exact (e n).symm_apply_apply _

/- One product supplies simultaneous absorption for every chosen point of the input. -/

private theorem hcPointed {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (x : X) :
    ∃ Z : Profinite.{0}, Nonempty Z ∧ ∀ z : Z, hcAbsorb x z := by
  classical
  obtain ⟨A,C,ci,cx,hc,hf⟩ := hcLabelsExist x
  let _ : CompactSpace (hcSpace C) := hcCompact C hc
  let _ : Nonempty (hcSpace C) := hcPoint C x cx
  refine ⟨Profinite.of (ℕ → hcSpace C),inferInstance,?_⟩
  intro w
  change ℕ → hcSpace C at w
  have h (n : ℕ) : ∃ i, (w n).val (hcBase i) = x := by
    apply hf (fun i => (w n).val (hcBase i))
    intro i j
    have he := ((w n).property (hcBase i) (hcBase j)).2.2
      (hcBaseCount _ _) (hcBaseCount _ _)
    simpa only [hcBaseHead] using he
  choose i hi using h
  choose e he using fun n => hcSplit C ci x cx hc (i n)
  exact hcAbsorbSeq (F := fun n => hcFiber C (i n) x) x w e
    (fun n => (he n _).trans (hi n))

private theorem hcAtCoord {X I : Type} [TopologicalSpace X] {Y : I → Type}
    [∀ i, TopologicalSpace (Y i)] (i : I) (x : X) (y : ∀ j, Y j)
    (h : hcAbsorb x (y i)) : hcAbsorb x y := by
  classical
  obtain ⟨e,he⟩ := h
  let Z := (j : {j // j ≠ i}) → Y j.val
  let p := Homeomorph.piSplitAt i Y
  let d := (e.prodCongr (Homeomorph.refl Z)).trans (Homeomorph.prodAssoc X (Y i) Z)
  refine ⟨p.trans (d.trans ((Homeomorph.refl X).prodCongr p.symm)),?_⟩
  change ((e (y i)).1, p.symm ((e (y i)).2, (p y).2)) = (x,y)
  rw [he]
  exact Prod.ext rfl (p.symm_apply_apply _)

private theorem hcNext (X : Profinite.{0}) :
    ∃ Y : Profinite.{0}, Nonempty Y ∧ ∀ (x : X) (y : Y), hcAbsorb x y := by
  classical
  choose Z nz hz using fun x : X => hcPointed x
  let _ : ∀ x : X, Nonempty (Z x) := nz
  refine ⟨Profinite.of ((x : X) → Z x),inferInstance,?_⟩
  exact fun x y => hcAtCoord (Y := fun j => Z j) x x y (hz x (y x))

/- Successive levels absorb their predecessors. The full product absorbs any of its points. -/

private theorem hcTowerShift {Z : ℕ → Type} [∀ n, TopologicalSpace (Z n)]
    (a b : ∀ n, Z n) (h : ∀ n, hcAbsorb (a n) (b (n+1))) : hcAbsorb a b := by
  choose e he using h
  let P := ∀ n, Z n
  let back (z : P) : P := fun n => match n with
    | 0 => z 0
    | k+1 => (e k (z (k+1))).2
  let f (z : P) : P × P := ((fun n => (e n (z (n+1))).1), back z)
  let g (u : P × P) : P := fun n => match n with
    | 0 => u.2 0
    | k+1 => (e k).symm (u.1 k,u.2 (k+1))
  have hL : Function.LeftInverse g f := by
    intro z
    funext n
    cases n <;> simp [g,f,back]
  have hR : Function.RightInverse g f := by
    intro u
    apply Prod.ext
    · funext n
      simp [f,g]
    · funext n
      cases n <;> simp [f,g,back]
  have hf : Continuous f := by
    have hb : Continuous back := by
      apply continuous_pi
      intro n
      cases n with
      | zero => exact continuous_apply 0
      | succ n => exact ((e n).continuous.comp (continuous_apply (n+1))).snd
    exact (continuous_pi fun n => ((e n).continuous.comp (continuous_apply (n+1))).fst).prodMk hb
  have hg : Continuous g := by
    apply continuous_pi
    intro n
    cases n with
    | zero => exact (continuous_apply 0).comp continuous_snd
    | succ n =>
      exact (e n).symm.continuous.comp (((continuous_apply n).comp continuous_fst).prodMk
        ((continuous_apply (n+1)).comp continuous_snd))
  refine ⟨⟨⟨f,g,hL,hR⟩,hf,hg⟩,?_⟩
  change f b = (a,b)
  apply Prod.ext
  · funext n
    simp [f,he]
  · funext n
    cases n <;> simp [f,back,he]

private theorem hcTransitive {P : Type} [TopologicalSpace P] (h : ∀ a b : P, hcAbsorb a b) :
    HomogeneousSpace P := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨e,he⟩ := h b a
  obtain ⟨d,hd⟩ := h a b
  refine ⟨e.trans ((Homeomorph.prodComm P P).trans d.symm),?_⟩
  change d.symm (Prod.swap (e a)) = b
  rw [he]
  exact d.symm_apply_eq.mpr hd.symm

private theorem hcTower (X : Profinite.{0}) :
    ∃ Y : Profinite.{0}, HomogeneousSpace Y ∧
      (∀ (x : X) (y : Y), hcAbsorb x y) ∧
      ∃ f : Y → X, Continuous f ∧ Function.Surjective f := by
  classical
  choose B hb he using hcNext
  let T : ℕ → Profinite.{0} := Nat.rec X (fun _ A => B A)
  let Z : ℕ → Type := fun n => ↥(T n)
  let top : ∀ n, TopologicalSpace (Z n) := fun n => inferInstanceAs (TopologicalSpace ↥(T n))
  let compact : ∀ n, CompactSpace (Z n) := fun n => (T n).is_compact
  let sep : ∀ n, T2Space (Z n) := fun n => (T n).is_hausdorff
  let td : ∀ n, TotallyDisconnectedSpace (Z n) := fun n => (T n).prop
  let P := ∀ n, Z n
  have hs (a b : P) : hcAbsorb a b :=
    hcTowerShift (Z := Z) a b (fun n => he (T n) _ _)
  have aux (U : ℕ → Type) [∀ n, TopologicalSpace (U n)] [∀ n, CompactSpace (U n)] [∀ n, T2Space (U n)]
      [∀ n, TotallyDisconnectedSpace (U n)] : CompactSpace ((n : ℕ) → U n) ∧ T2Space ((n : ℕ) → U n) ∧ TotallyDisconnectedSpace ((n : ℕ) → U n) :=
    ⟨inferInstance,inferInstance,inferInstance⟩
  obtain ⟨cp,tp,dp⟩ := @aux Z top compact sep td
  refine ⟨@Profinite.of (∀ n, Z n) _ cp tp dp,hcTransitive hs,?_,fun y : P => y 0,?_,?_⟩
  · intro x y
    exact hcAtCoord (Y := Z) 1 x y (he X x (y 1))
  · exact continuous_apply 0
  · intro x
    let y : P := fun n => match n with
      | 0 => x
      | n+1 => Classical.choice (hb (T n))
    exact ⟨y,rfl⟩

theorem Opn.homogeneousSpace_exists_surjective :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧ HomogeneousSpace Y ∧
        ∃ f : Y → X, Continuous f ∧ f.Surjective := by
  intro X inst hX cX
  obtain ⟨Y,hy,_,f,hf,hs⟩ := hcTower (Profinite.of (Ultrafilter X))
  refine ⟨↥Y,Y.toTop.str,Y.is_hausdorff,Y.is_compact,hy,
    Ultrafilter.extend (id : X → X) ∘ f,(continuous_ultrafilter_extend id).comp hf,?_⟩
  intro x
  obtain ⟨y,he⟩ := hs (pure x)
  refine ⟨y,?_⟩
  change Ultrafilter.extend (id : X → X) (f y) = x
  rw [he,ultrafilter_extend_pure]
  rfl
