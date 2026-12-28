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
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryAbsoluteGaloisGroup
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Tripling until the seed's digits reappear — imported from google-deepmind/formal-conjectures (FormalConjectures/OEIS/331631.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open OeisA331631

/-
Independent proof for this OPN statement. Earlier Lean work on the same
problem is recorded at https://lefttosolve.com/p/OeisA331631.conjecture .
The construction takes a stable limit of the finite stages. For uniqueness
we show that every sequence obeying the rule, including this limit, has
disjoint blocks and strictly increasing seeds.
-/
/-- A block is finite. A full period of the low decimal positions suffices,
although the first occurrence as a substring can be much earlier. -/
private theorem osStops (seed : ℕ) : ∃ j : ℕ, StopsAt seed j := by
  classical
  let b := 10 ^ (Nat.digits 10 seed).length
  have hs : seed < b := Nat.lt_base_pow_length_digits (by norm_num : 1 < 10)
  have hc : Nat.Coprime 3 b :=
    Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 10)
  have hpos : 0 < b.totient := Nat.totient_pos.mpr (by omega)
  let value := seed * 3 ^ b.totient
  have hmod : value % b = seed := by
    have h := (Nat.ModEq.pow_totient hc).mul_left seed
    change value % b = seed * 1 % b at h
    rwa [mul_one, Nat.mod_eq_of_lt hs] at h
  have hcat : Nat.digits 10 seed ++ Nat.digits 10 (value / b) = Nat.digits 10 value := by
    rw [Nat.digits_append_digits (by norm_num : 0 < 10)]
    change Nat.digits 10 (seed + b * (value / b)) = Nat.digits 10 value
    have ht := Nat.mod_add_div value b
    rw [hmod] at ht
    rw [ht]
  have hex : ∃ j : ℕ, 0 < j ∧ ContainsSeed seed (seed * 3 ^ j) := by
    refine ⟨b.totient, hpos, ?_⟩
    exact ⟨[], Nat.digits 10 (value / b), hcat⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro i hi hlt hvalid
  exact Nat.find_min hex hlt ⟨hi, hvalid⟩

private theorem osLeast (a : ℕ → ℕ) (n : ℕ) : ∃ s, LeastMissingBefore a n s := by
  classical
  have hex : ∃ s, MissingBefore a n s := by
    obtain ⟨b, hb⟩ := Finset.exists_nat_subset_range ((Finset.range n).image a)
    refine ⟨b + 1, by omega, ?_⟩
    intro i hi he
    have hlt := Finset.mem_range.mp (hb (Finset.mem_image_of_mem a (Finset.mem_range.mpr hi)))
    omega
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hs => Nat.find_min' hex hs⟩

/-- A state records a boundary and a total function used only below it. -/
private abbrev osState := ℕ × (ℕ → ℕ)

private abbrev osExtends (u v : osState) (e : ℕ) : Prop :=
  (∀ i < u.1, v.2 i = u.2 i) ∧
  LeastMissingBefore u.2 u.1 (v.2 u.1) ∧
  StopsAt (v.2 u.1) e ∧
  (∀ j ≤ e, v.2 (u.1 + j) = v.2 u.1 * 3 ^ j) ∧
  v.1 = u.1 + e + 1

private theorem osExtend (u : osState) :
    ∃ z : osState × ℕ, osExtends u z.1 z.2 := by
  obtain ⟨s, hs⟩ := osLeast u.2 u.1
  obtain ⟨e, he⟩ := osStops s
  let b : ℕ → ℕ := fun i => if i < u.1 then u.2 i else s * 3 ^ (i - u.1)
  have hstart : b u.1 = s := by simp [b]
  refine ⟨((u.1 + e + 1, b), e), ?_⟩
  change osExtends u (u.1 + e + 1, b) e
  unfold osExtends
  dsimp only
  rw [hstart]
  refine ⟨fun i hi => if_pos hi, hs, he, ?_, rfl⟩
  intro j _
  simp [b]

private theorem osLeastTransport {a b : ℕ → ℕ} {n s : ℕ}
    (h : ∀ i < n, a i = b i) (hm : LeastMissingBefore b n s) :
    LeastMissingBefore a n s := by
  refine ⟨⟨hm.1.1, ?_⟩, ?_⟩
  · intro i hi
    rw [h i hi]
    exact hm.1.2 i hi
  · intro x hx
    apply hm.2 x
    refine ⟨hx.1, ?_⟩
    intro i hi
    rw [← h i hi]
    exact hx.2 i hi

/-- A chain of extending blocks has a common limit agreeing with every prefix. -/
private theorem osStream (u : ℕ → osState) (e : ℕ → ℕ)
    (h : ∀ k, osExtends (u k) (u (k + 1)) (e k)) :
    ∃ a : ℕ → ℕ, ∀ k i, i < (u k).1 → a i = (u k).2 i := by
  have hg : StrictMono (fun k => (u k).1) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [(h k).2.2.2.2]
    omega
  have hcarry {k l : ℕ} (hkl : k ≤ l) {i : ℕ} (hi : i < (u k).1) :
      (u l).2 i = (u k).2 i := by
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | succ l hkl ih =>
      exact ((h l).1 i (hi.trans_le (hg.monotone hkl))).trans ih
  refine ⟨fun i => (u (i + 1)).2 i, ?_⟩
  intro k i hi
  by_cases hk : k ≤ i + 1
  · exact hcarry hk hi
  · have hj : i < (u (i + 1)).1 := (Nat.lt_succ_self i).trans_le (hg.id_le (i + 1))
    exact (hcarry (show i + 1 ≤ k by omega) hj).symm

private theorem oeisExists : ∃ a : ℕ → ℕ, FollowsRule a := by
  classical
  choose step hstep using osExtend
  let u : ℕ → osState :=
    Nat.rec (motive := fun _ => osState) (0, fun _ => 0) (fun _ s => (step s).1)
  let e := fun k => (step (u k)).2
  have h : ∀ k, osExtends (u k) (u (k + 1)) (e k) := fun k => hstep (u k)
  obtain ⟨a, ha⟩ := osStream u e h
  refine ⟨a, (fun k => (u k).1), e, rfl, ?_⟩
  intro k
  obtain ⟨_, hleast, hstop, hvalues, hnext⟩ := h k
  have hstart : a (u k).1 = (u (k + 1)).2 (u k).1 :=
    ha (k + 1) (u k).1 (by omega)
  dsimp only
  rw [hstart]
  refine ⟨osLeastTransport (ha k) hleast, hstop, ?_, hnext⟩
  intro j hj
  exact (ha (k + 1) ((u k).1 + j) (by omega)).trans (hvalues j hj)

/-- The block certificate alone forces uniqueness and coverage. The divisibility
argument for disjointness uses the *first* appearance of each seed. -/
private theorem oaPermutation (a : ℕ → ℕ) (ha : FollowsRule a) :
    Function.Injective a ∧ ∀ k > 0, ∃ i, a i = k := by
  obtain ⟨b,t,hb,h⟩ := ha
  have next (r : ℕ) : b (r+1) = b r + t r + 1 := (h r).2.2.2
  have inside (r u : ℕ) (hu : u ≤ t r) : a (b r + u) = a (b r) * 3 ^ u :=
    (h r).2.2.1 u hu
  have first (r : ℕ) : LeastMissingBefore a (b r) (a (b r)) := (h r).1
  have increasing : StrictMono b := strictMono_nat_of_lt_succ (fun i => by rw [next]; omega)
  have range (n : ℕ) : ∃ r u, n = b r + u ∧ u ≤ t r := by
    induction n with
    | zero => exact ⟨0, 0, by simp [hb], Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨r,u,eq,hu⟩ := ih
      rcases hu.eq_or_lt with e | hlt
      · exact ⟨r+1,0,by rw [next]; omega,Nat.zero_le _⟩
      · exact ⟨r,u+1,by omega,hlt⟩
  have seeds : StrictMono (fun r => a (b r)) := by
    intro i j hij
    have earlier := increasing hij
    obtain ⟨pos, ne⟩ := (first j).1
    exact lt_of_le_of_ne ((first i).2 _ ⟨pos,fun n hn => ne n (hn.trans earlier)⟩)
      (ne _ earlier)
  have separate (r s u v : ℕ) (hrs : r < s) (hu : u ≤ t r) :
      a (b r) * 3 ^ u ≠ a (b s) * 3 ^ v := by
    intro he
    rcases le_total v u with hv | hv
    · have eq : a (b r) * 3 ^ (u-v) = a (b s) := by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < 3^v by positivity)
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv, he]
      have earlier := increasing.monotone (show r+1 ≤ s from hrs)
      rw [next] at earlier
      exact (first s).1.2 (b r + (u-v)) (by omega)
        ((inside r (u-v) (by omega)).trans eq)
    · have lt : a (b r) < a (b s) := seeds hrs
      apply ne_of_lt _ he
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (by positivity))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hv))
  constructor
  · intro i j eq
    obtain ⟨r,u,rfl,hu⟩ := range i
    obtain ⟨s,v,rfl,hv⟩ := range j
    rw [inside r u hu, inside s v hv] at eq
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · exact (separate r s u v hlt hu eq).elim
    · have eq' := Nat.eq_of_mul_eq_mul_left (first r).1.1 eq
      exact congrArg (b r + ·) ((pow_right_strictMono₀ (show (1:ℕ) < 3 by decide)).injective eq')
    · exact (separate s r v u hgt hv eq.symm).elim
  · intro k hk
    have hseed : k < a (b (k+1)) := seeds.id_le (k+1)
    by_contra he
    have hle := (first (k+1)).2 k ⟨hk,fun i _ hi => he ⟨i,hi⟩⟩
    exact hseed.not_ge hle

theorem Opn.conjecture :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ Function.Injective a ∧
      ∀ k > 0, ∃ n, a n = k := by
  obtain ⟨a,ha⟩ := oeisExists
  exact ⟨a,ha,oaPermutation a ha⟩
