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
import Defs.CombinatoricsHypergraphBasic
import Defs.CombinatoricsHypergraphFinite
import Defs.CombinatoricsHypergraphUniform
import Defs.CombinatoricsSetFamilyPropertyB
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.CombinatoricsSimpleGraphDegrees
import Defs.Local

/-! Erdős problem 111: **Erdős Problem 111** (Erdős, Hajnal, Szemerédi [EHS82]): If $G$ is a graph with chromatic number $\aleph_1$, is it true that $h_G(n)/n \to \infty$? — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/111.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Filter Asymptotics Cardinal SimpleGraph Set
open Erdos111

/- Erdős 111. Independent formalization with OpenAI Codex (GPT-6).
Credit for the countable coloring theorem and the layered replication approach
belongs to Plasma AI, https://erdosproblems.ai/wiki/problems/set_theory/E0111/claims/2026_10_19_plasma_ai
including their layered rooted measures argument. See also the packing reduction
in https://www.erdosproblemaday.com/report/111 and the prior Lean proofs at
PALOMAR-2026-10-19-000007 and Left to Solve PR 3694. We used public mathematical
expositions and metadata, without consulting their Lean solution sources.

Here a finite amplification argument inducts on the rank cut. Enough common
earlier neighbors force agreement with each clone in a single coloring. Integer
squared excess bounds the number of sign columns for a finite family. Relative
pair-count thresholds along an ultrafilter yield a sparse partition directly.
The final threshold works simultaneously after excluding any countably
colorable vertex set. No rate of divergence for a given graph is asserted. -/

-- Ordered edges count internal costs twice and crossing costs once.
private def dlEq {V : Type} (c : V → Bool) (x y : V) : ℕ :=
  if c x = c y then 1 else 0

private def dlRow {V : Type} (c : V → Bool) (s : V × Finset V) : ℕ :=
  ∑ u ∈ s.2, dlEq c s.1 u

private def dlRows {V : Type} (c : V → Bool) (L : List (V × Finset V)) : ℕ :=
  (L.map (dlRow c)).sum

private noncomputable def dlEdge {V : Type} (G : SimpleGraph V) (c : V → Bool) (x y : V) : ℕ := by
  classical
  exact if G.Adj x y then dlEq c x y else 0

private noncomputable def dlCost {V : Type} (G : SimpleGraph V) (c : V → Bool)
    (Z X : Finset V) : ℕ := ∑ x ∈ X, ∑ y ∈ Z, dlEdge G c x y

private def dlLinear {V : Type} (G : SimpleGraph V) (C : ℕ) : Prop :=
  ∀ X : Finset V, ∃ c : V → Bool, dlCost G c X X ≤ C * X.card

private def dlTrace {V α : Type} [LinearOrder α] (G : SimpleGraph V)
    (r : V → α) (v : V) : Set V := {u | G.Adj v u ∧ r u < r v}

private def dlStar {V α : Type} [LinearOrder α] (G : SimpleGraph V)
    (r : V → α) (s : V × Finset V) : Prop :=
  (dlTrace G r s.1).Infinite ∧ ∀ u ∈ s.2, u ∈ dlTrace G r s.1

private def dlWins {V : Type} (P : V × Finset V → Prop) (C : ℕ) : Prop :=
  ∀ L : List (V × Finset V), (∀ s ∈ L, P s) → ∃ c : V → Bool, dlRows c L ≤ C * L.length

private theorem dlRowBound {V : Type} (c : V → Bool) (s : V × Finset V) : dlRow c s ≤ s.2.card := by
  apply le_trans (b := ∑ _ ∈ s.2, 1)
  · exact Finset.sum_le_sum fun i _ => by unfold dlEq; split <;> omega
  simp

private theorem dlRowsCons {V : Type} (s : V × Finset V) (L : List (V × Finset V)) (c : V → Bool) :
    dlRows c (s::L) = dlRow c s + dlRows c L := by simp [dlRows]

private theorem dlRowsAppend {V : Type} (c : V → Bool) (L M : List (V × Finset V)) :
    dlRows c (L ++ M) = dlRows c L + dlRows c M := by simp [dlRows]

private theorem dlCostMono {V : Type} (G : SimpleGraph V) (c : V → Bool) {A B X Y : Finset V}
    (h : A ⊆ B) (k : X ⊆ Y) : dlCost G c A X ≤ dlCost G c B Y := by
  exact le_trans (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
    (Finset.sum_le_sum_of_subset_of_nonneg k (fun _ _ _ => Nat.zero_le _))

private theorem dlCostUnion {V : Type} [DecidableEq V] (G : SimpleGraph V) (c : V → Bool)
    (A : Finset V) {X Y : Finset V} (h : Disjoint X Y) :
    dlCost G c A (X ∪ Y) = dlCost G c A X + dlCost G c A Y :=
  Finset.sum_union h

-- An integer potential bound turns a weighted response into finitely many signs.
private theorem dlExpand {V : Type} (S : Finset (V × Finset V)) (w : V × Finset V → ℕ) :
    ∃ L : List (V × Finset V), (∀ s ∈ L, s ∈ S) ∧ L.length = ∑ s ∈ S, w s ∧
      ∀ c : V → Bool, dlRows c L = ∑ s ∈ S, w s * dlRow c s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp [dlRows]⟩
  | @insert s S hs ih =>
    obtain ⟨L,hL,hl,hc⟩ := ih
    refine ⟨List.replicate (w s) s ++ L,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact Finset.mem_insert.mpr (.inl (List.mem_replicate.mp h).2)
      exact Finset.mem_insert_of_mem (hL t h)
    · simp [hl,hs]
    · intro c
      rw [dlRowsAppend,hc,Finset.sum_insert hs]
      simp [dlRows]

private theorem dlRespond {V : Type} {P : V × Finset V → Prop} {C : ℕ}
    (hw : dlWins P C) (S : Finset (V × Finset V)) (hS : ∀ s ∈ S, P s)
    (w : V × Finset V → ℕ) :
    ∃ c : V → Bool, (∑ s ∈ S, w s * dlRow c s) ≤ C * ∑ s ∈ S, w s := by
  obtain ⟨L,hL,hl,he⟩ := dlExpand S w
  obtain ⟨c,hc⟩ := hw L (fun s h => hS s (hL s h))
  exact ⟨c,by rwa [he,hl] at hc⟩

/-- A one-round quadratic bound on squared positive excess. -/
private theorem dlSquare {a b u C q : ℕ} (h : u ≤ q) :
    (a+u-(b+C))^2 + 2*C*(a-b) ≤ (a-b)^2 + 2*((a-b)*u) + (q+C)^2 := by
  have he : a+u-(b+C) ≤ a-b+u-C := by omega
  have hb : (u+C)^2 ≤ (q+C)^2 := by gcongr
  apply le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left he 2) _)
  rcases le_total C (a-b+u) with h₁|h₁
  · have h₂ : ((a-b+u-C:ℕ):ℤ) = ((a-b:ℕ):ℤ) + u - C := by
      rw [Int.natCast_sub h₁,Int.natCast_add]
    zify [h₁] at hb ⊢
    nlinarith [show (0:ℤ) ≤ u*C by positivity]
  · rw [Nat.sub_eq_zero_of_le h₁]
    zify at hb ⊢
    nlinarith [sq_nonneg ((C:ℤ)-((a-b:ℕ):ℤ))]

private def dlTotal {V : Type} (L : List (V → Bool)) (s : V × Finset V) : ℕ :=
  (L.map (fun c => dlRow c s)).sum

private def dlExcess {V : Type} (L : List (V → Bool)) (C : ℕ) (s : V × Finset V) : ℕ :=
  dlTotal L s - C*L.length

private def dlPotential {V : Type} (S : Finset (V × Finset V)) (C : ℕ) : ℕ :=
  ∑ s ∈ S, (s.2.card+C)^2

private theorem dlRounds {V : Type} {P : V × Finset V → Prop} {C : ℕ}
    (hw : dlWins P C) (S : Finset (V × Finset V)) (hS : ∀ s ∈ S, P s)
    (m : ℕ) :
    ∃ L : List (V → Bool), L.length = m ∧
      (∑ s ∈ S, (dlExcess L C s)^2) ≤ m * dlPotential S C := by
  induction m with
  | zero => exact ⟨[],by simp [dlExcess,dlTotal]⟩
  | succ m ih =>
    obtain ⟨L,hL,hb⟩ := ih
    obtain ⟨c,hc⟩ := dlRespond hw S hS (dlExcess L C)
    refine ⟨c::L, by simp [hL], ?_⟩
    have h₁ : ∀ s, (dlExcess (c::L) C s)^2 + 2*C*dlExcess L C s ≤
        (dlExcess L C s)^2 + 2*(dlExcess L C s * dlRow c s) + (s.2.card+C)^2 := by
      intro s
      have he : dlTotal (c::L) s = dlTotal L s + dlRow c s := by simp [dlTotal,add_comm]
      unfold dlExcess
      rw [he,List.length_cons,Nat.mul_succ]
      exact dlSquare (dlRowBound c s)
    have hs := Finset.sum_le_sum (s := S) (fun s _ => h₁ s)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum] at hs
    rw [Nat.succ_mul]
    have hm := Nat.mul_le_mul_left 2 hc
    rw [← mul_assoc] at hm
    unfold dlPotential at *
    omega

private theorem dlSigns {V : Type} {P : V × Finset V → Prop} {C : ℕ}
    (hw : dlWins P C) (S : Finset (V × Finset V)) (hS : ∀ s ∈ S, P s) :
    ∃ L : List (V → Bool), 0 < L.length ∧
      ∀ s ∈ S, dlTotal L s ≤ (C+1)*L.length := by
  obtain ⟨L,hL,hb⟩ := dlRounds hw S hS (dlPotential S C+1)
  refine ⟨L,by omega,fun s hs => ?_⟩
  have hp : (dlExcess L C s)^2 ≤ (dlPotential S C+1)*dlPotential S C :=
    (Finset.single_le_sum (f := fun s => (dlExcess L C s)^2)
      (fun _ _ => Nat.zero_le _) hs).trans hb
  have hh : dlExcess L C s ≤ L.length := by nlinarith
  unfold dlExcess at hh
  rw [Nat.succ_mul]
  omega

-- Avoid vector representations by testing the first non-negligible pair correlation.
private def dlPair {V : Type} (L : List (V → Bool)) (x y : V) : ℕ :=
  (L.map (fun c => dlEq c x y)).sum

private theorem dlDiagonal {V : Type} (L : List (V → Bool)) (x : V) :
    dlPair L x x = L.length := by
  induction L with
  | nil => rfl
  | cons c L ih => simp [dlPair,dlEq,add_comm] at ih ⊢

private theorem dlSymm {V : Type} (L : List (V → Bool)) (x y : V) :
    dlPair L x y = dlPair L y x := by simp [dlPair,dlEq,eq_comm]

private theorem dlTriangle {V : Type} (L : List (V → Bool)) (x y z : V) :
    dlPair L x z + dlPair L y z ≤ L.length + dlPair L x y ∧
    L.length ≤ dlPair L x z + dlPair L y z + dlPair L x y := by
  induction L with
  | nil => simp [dlPair]
  | cons c L ih =>
    have h : dlEq c x z + dlEq c y z ≤ 1 + dlEq c x y ∧
        1 ≤ dlEq c x z + dlEq c y z + dlEq c x y := by
      cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp [dlEq,hx,hy,hz]
    unfold dlPair at *
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

private theorem dlSwap {V : Type} (L : List (V → Bool)) (x : V) (A : Finset V) :
    dlTotal L (x,A) = ∑ u ∈ A, dlPair L x u := by
  induction L with
  | nil => simp [dlTotal,dlPair]
  | cons c L ih =>
    have ha : dlTotal (c::L) (x,A) = dlRow c (x,A) + dlTotal L (x,A) := rfl
    rw [ha,ih]
    unfold dlRow
    rw [← Finset.sum_add_distrib]
    rfl

private def dlMargin (b : Bool) (n m a : ℕ) : Prop :=
  if b then n*m + m ≤ 2*n*a else 2*n*a + m ≤ n*m

private theorem dlClose (b : Bool) (n m a e f : ℕ)
    (h : dlMargin b n m a)
    (g : dlMargin b n m e ∨ ¬ dlMargin (!b) (2*n) m e)
    (ht : a+e ≤ m+f ∧ m ≤ a+e+f) : m ≤ 4*n*f := by
  have h₁ := Nat.mul_le_mul_left (4*n) ht.1
  have h₂ := Nat.mul_le_mul_left (4*n) ht.2
  cases b <;> simp only [dlMargin,Bool.not_true,Bool.not_false,if_true,if_false,
    Bool.false_eq_true] at h g <;> ring_nf at h g h₁ h₂ ⊢ <;> omega

private def dlDetect {V I : Type} (U : Ultrafilter I) (A : I → List (V → Bool)) (x z : V) : Prop :=
  ∃ b n, ∀ᶠ i in U, dlMargin b n (A i).length (dlPair (A i) x z)

/-- Use the first detectable coordinate, its sign and an integer threshold. -/
private theorem dlMarkers {V I : Type} (U : Ultrafilter I) (A : I → List (V → Bool)) :
    ∃ f : V → Bool × ℕ, ∀ x y, f x = f y →
      ∀ᶠ i in U, (A i).length ≤ 4*(f x).2*dlPair (A i) x y := by
  let D : V → Set V := fun x => {z | dlDetect U A x z}
  have hD : ∀ x, (D x).Nonempty := by
    intro x
    refine ⟨x,true,1,Eventually.of_forall fun i => ?_⟩
    rw [dlDiagonal]
    simp [dlMargin,two_mul]
  let wf : WellFounded (@WellOrderingRel V) := WellOrderingRel.isWellOrder.wf
  let z := fun x => wf.min (D x) (hD x)
  have hz : ∀ x, dlDetect U A x (z x) := fun x => wf.min_mem (D x) (hD x)
  unfold dlDetect at hz
  choose b n hb using hz
  let f := fun x => (b x,n x)
  have h₁ : ∀ x y, f x = f y → (WellOrderingRel (z x) (z y) ∨ z x = z y) →
      ∀ᶠ i in U, (A i).length ≤ 4*(f x).2*dlPair (A i) x y := by
    intro x y he h
    have ha : ∀ᶠ i in U,
        dlMargin (b x) (n x) (A i).length (dlPair (A i) y (z x)) ∨
        ¬ dlMargin (!(b x)) (2*n x) (A i).length (dlPair (A i) y (z x)) := by
      rcases h with h|h
      · have hw : z x ∉ D y := WellFounded.notMem_of_lt_min h
        apply Eventually.mono (Ultrafilter.eventually_not.mpr
          (fun hf => hw ⟨!(b x),2*n x,hf⟩))
        exact fun i h₀ => .inr h₀
      · obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        rw [h,h₁,h₂]
        exact (hb y).mono fun i h₀ => .inl h₀
    exact ((hb x).and ha).mono fun i hg => dlClose _ _ _ _ _ _ hg.1 hg.2
      (dlTriangle (A i) x y (z x))
  refine ⟨f,fun x y he => ?_⟩
  rcases trichotomous_of WellOrderingRel (z x) (z y) with h|h|h
  · exact h₁ x y he (.inl h)
  · exact h₁ x y he (.inr h)
  · exact (h₁ y x he.symm (.inl h)).mono fun i h' => by rwa [he,dlSymm]

-- A cofinal ultrafilter uses only integer thresholds. A height colors each sparse class.
private theorem dlClasses {V α : Type} [LinearOrder α] {G : SimpleGraph V} {C : ℕ}
    {r : V → α} (hw : dlWins (dlStar G r) C) :
    ∃ f : V → Bool × ℕ, ∀ x, {y | y ∈ dlTrace G r x ∧ f x = f y}.Finite := by
  classical
  let P := dlStar G r
  let I := Finset (V × Finset V)
  let U : Ultrafilter I := Ultrafilter.of atTop
  have hS : ∀ S : I, ∃ L : List (V → Bool), 0 < L.length ∧
      ∀ s ∈ S.filter P, dlTotal L s ≤ (C+1)*L.length :=
    fun S => dlSigns hw _ (fun _ h => (Finset.mem_filter.mp h).2)
  choose A hA ha using hS
  obtain ⟨f,hf⟩ := dlMarkers U A
  refine ⟨f,fun x => ?_⟩
  by_contra h
  have hin : {y | y ∈ dlTrace G r x ∧ f x = f y}.Infinite := h
  have ht : (dlTrace G r x).Infinite := hin.mono fun y hy => hy.1
  let k := 4 * (f x).2
  obtain ⟨B,hB,hc⟩ := hin.exists_subset_card_eq (k * (C+1) + 1)
  have bh : ∀ y ∈ B, y ∈ dlTrace G r x ∧ f x = f y := fun y hy => hB hy
  have h₁ : ∀ᶠ (i : I) in (U : Filter I), (x,B) ∈ i :=
    (eventually_finset_mem_atTop (x,B)).filter_mono (Ultrafilter.of_le _)
  have h₂ : ∀ᶠ (i : I) in (U : Filter I), ∀ y ∈ B, (A i).length ≤ k*dlPair (A i) x y :=
    (eventually_all_finset B).mpr (fun y hy => hf x y (bh _ hy).2)
  obtain ⟨i,hi,hj⟩ := (h₁.and h₂).exists
  have hz : P (x,B) := ⟨ht,fun y hy => (bh y hy).1⟩
  have hb := ha i (x,B) (Finset.mem_filter.mpr ⟨hi,hz⟩)
  rw [dlSwap] at hb
  have hs := Finset.sum_le_sum hj
  rw [Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at hs
  have he := hs.trans (Nat.mul_le_mul_left k hb)
  rw [← mul_assoc] at he
  have := Nat.le_of_mul_le_mul_right he (hA i)
  omega

/-- Assign a height strictly above the finitely many predecessor heights. -/
private theorem dlHeights {V : Type} (D : V → Set V) (hf : ∀ v, (D v).Finite)
    (hw : WellFounded (fun u v => u ∈ D v)) :
    ∃ f : V → ℕ, ∀ v u, u ∈ D v → f u < f v := by
  classical
  let F := fun (v : V) (g : ∀ u, u ∈ D v → ℕ) =>
    (hf v).toFinset.attach.sup (fun u => g u.val ((hf v).mem_toFinset.mp u.property)) + 1
  let f : V → ℕ := hw.fix (C := fun _ => ℕ) F
  refine ⟨f,fun v u hu => ?_⟩
  have he : f v = F v (fun x _ => f x) := hw.fix_eq F v
  rw [he]
  apply Nat.lt_succ_of_le
  exact Finset.le_sup (f := fun x : ↥(hf v).toFinset => f x.val)
    (Finset.mem_attach _ ⟨u,(hf v).mem_toFinset.mpr hu⟩)

private def dlColor {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → ℕ, ∀ x y, G.Adj x y → c x ≠ c y

private theorem dlAssemble {V α : Type} [LinearOrder α] [WellFoundedLT α]
    {G : SimpleGraph V} {C : ℕ} {r : V → α}
    (hw : dlWins (dlStar G r) C)
    (hh : ∀ i : α, dlColor (G.induce {x | r x = i})) : dlColor G := by
  obtain ⟨f,hf⟩ := dlClasses hw
  let D := fun x => {y | y ∈ dlTrace G r x ∧ f x = f y}
  have hD : WellFounded (fun y x => y ∈ D x) :=
    Subrelation.wf (fun h => h.1.2) (InvImage.wf r wellFounded_lt)
  obtain ⟨g,hg⟩ := dlHeights D hf hD
  unfold dlColor at hh
  choose h hh' using hh
  have hmove : ∀ y i (hi : r y = i), h (r y) ⟨y,rfl⟩ = h i ⟨y,hi⟩ := by
    rintro y _ rfl
    rfl
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat ((Bool × ℕ) × ℕ × ℕ)
  refine ⟨fun x => j (f x,g x,h (r x) ⟨x,rfl⟩),fun x y he hc => ?_⟩
  obtain ⟨hf',hgg⟩ := Prod.mk.inj (hj hc)
  obtain ⟨hg',hh₁⟩ := Prod.mk.inj hgg
  rcases lt_trichotomy (r x) (r y) with h₁|h₁|h₁
  · exact (hg y x ⟨⟨he.symm,h₁⟩,hf'.symm⟩).ne hg'
  · have h₂ := hmove y (r x) h₁.symm
    exact hh' (r x) ⟨x,rfl⟩ ⟨y,h₁.symm⟩ he (hh₁.trans h₂)
  · exact (hg x y ⟨⟨he,h₁⟩,hf'⟩).ne hg'.symm

-- Countable closure under bounded additions over finite roots.
private theorem dlUnionSmall {V : Type} {κ : Cardinal} (hk : ℵ₀ ≤ κ)
    {A B : Set V} (ha : (Cardinal.mk A) ≤ κ) (hb : (Cardinal.mk B) ≤ κ) : (Cardinal.mk (A ∪ B : Set V)) ≤ κ :=
  (Cardinal.mk_union_le A B).trans ((add_le_add ha hb).trans_eq (Cardinal.add_eq_self hk))

private theorem dlFamilySmall {V I : Type} {κ : Cardinal} (hk : ℵ₀ ≤ κ)
    (hi : (Cardinal.mk I) ≤ κ) (f : I → Set V) (hf : ∀ i, (Cardinal.mk (f i)) ≤ κ) :
    (Cardinal.mk (⋃ i, f i)) ≤ κ := by
  have hh : (⨆ i, (Cardinal.mk (f i))) ≤ κ := ciSup_le' hf
  exact (Cardinal.mk_iUnion_le f).trans
    ((mul_le_mul' hi hh).trans_eq (Cardinal.mul_eq_self hk))

private theorem dlRootsSmall {V : Type} {κ : Cardinal} (hk : ℵ₀ ≤ κ)
    {S : Set V} (hs : (Cardinal.mk S) ≤ κ) : (Cardinal.mk {R : Finset V | (R : Set V) ⊆ S}) ≤ κ := by
  classical
  have ht : (Cardinal.mk (Finset S)) ≤ κ := by
    cases finite_or_infinite S
    · exact Cardinal.mk_le_aleph0.trans hk
    rwa [Cardinal.mk_finset_of_infinite]
  let p : Finset S → Finset V := fun R => R.image Subtype.val
  have hm : {R : Finset V | (R : Set V) ⊆ S} ⊆ Set.range p := by
    intro R hR
    have hr : ∀ v ∈ R, v ∈ S := fun v hv => hR hv
    let T : Finset S := R.attach.image (fun x => ⟨x.val,hr x.val x.property⟩)
    refine ⟨T,?_⟩
    ext v
    simp [p,T]
    exact hr v
  exact (Cardinal.mk_monotone hm).trans (Cardinal.mk_range_le.trans ht)

private def dlStep {V : Type} (F : Finset V → Set V) (S : Set V) : Set V :=
  S ∪ ⋃ R : {R : Finset V | (R : Set V) ⊆ S}, F R.val

private theorem dlStepMono {V : Type} {F F' : Finset V → Set V} {S S' : Set V}
    (hf : ∀ R, F R ⊆ F' R) (hs : S ⊆ S') :
    dlStep F S ⊆ dlStep F' S' := by
  rintro v (h|h)
  · exact .inl (hs h)
  obtain ⟨R,hR⟩ := Set.mem_iUnion.mp h
  exact .inr (Set.mem_iUnion.mpr ⟨⟨R.val,R.property.trans hs⟩,hf _ hR⟩)

private def dlHull {V : Type} (F : Finset V → Set V) (S : Set V) : Set V :=
  ⋃ n : ℕ, (dlStep F)^[n] S

private theorem dlHullMono {V : Type} {F F' : Finset V → Set V} {S S' : Set V}
    (hf : ∀ R, F R ⊆ F' R) (hs : S ⊆ S') :
    dlHull F S ⊆ dlHull F' S' := by
  apply iUnion_mono
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact dlStepMono hf ih

private theorem dlHullSize {V : Type} {κ : Cardinal} (hk : ℵ₀ ≤ κ)
    (F : Finset V → Set V) (hf : ∀ R, (Cardinal.mk (F R)) ≤ κ) {S : Set V} (hs : (Cardinal.mk S) ≤ κ) :
    (Cardinal.mk (dlHull F S)) ≤ κ := by
  apply dlFamilySmall hk (Cardinal.mk_le_aleph0.trans hk)
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact dlUnionSmall hk ih (dlFamilySmall hk (dlRootsSmall hk ih) _ (fun _ => hf _))

private theorem dlHullClosed {V : Type} (F : Finset V → Set V) (S : Set V)
    {R : Finset V} (h : (R : Set V) ⊆ dlHull F S) : F R ⊆ dlHull F S := by
  classical
  let A := fun n : ℕ => (dlStep F)^[n] S
  have hm : Monotone A := by
    apply monotone_nat_of_le_succ
    intro n v hv
    unfold A
    rw [Function.iterate_succ_apply']
    exact .inl hv
  have hu : ∃ n, (R : Set V) ⊆ A n := by
    induction R using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x R _ ih =>
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h (Finset.mem_insert_self x R))
      obtain ⟨j,hj⟩ := ih (fun _ hv => h (Finset.mem_insert_of_mem hv))
      refine ⟨max i j, fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact hm (le_max_left _ _) hi
      exact hm (le_max_right _ _) (hj hv)
  obtain ⟨n,hn⟩ := hu
  refine fun v hv => Set.mem_iUnion.mpr ⟨n+1,?_⟩
  rw [Function.iterate_succ_apply']
  exact .inr (Set.mem_iUnion.mpr ⟨⟨R,hn⟩,hv⟩)

-- Small transversals of realizations yield the required system of ranks.
/-- A uniform choice of one least-cardinality blocker if it fits the budget. -/
private noncomputable def dlBlock {V : Type} (κ : Cardinal) (P : Set (Set V)) : Set V := by
  classical
  exact if h : P.Nonempty then
    let U := Function.argminOn (fun B : Set V => (Cardinal.mk B)) P h
    if (Cardinal.mk U) ≤ κ then U else ∅
  else ∅

private theorem dlBlockSize {V : Type} (κ : Cardinal) (P : Set (Set V)) : (Cardinal.mk (dlBlock κ P)) ≤ κ := by
  classical
  unfold dlBlock
  split
  · dsimp only
    split
    · assumption
    · simp
  simp

private theorem dlBlockMono {V : Type} {κ μ : Cardinal} (h : κ ≤ μ) (P : Set (Set V)) :
    dlBlock κ P ⊆ dlBlock μ P := by
  classical
  unfold dlBlock
  split
  · dsimp only
    split
    · rename_i hu
      rw [if_pos (hu.trans h)]
    exact Set.empty_subset _
  exact Set.Subset.rfl

private theorem dlBlockHits {V : Type} {κ : Cardinal} {P : Set (Set V)}
    {A : Set V} (h : A ∈ P) (ha : (Cardinal.mk A) ≤ κ) : dlBlock κ P ∈ P := by
  classical
  rw [dlBlock,dif_pos (show P.Nonempty from ⟨A,h⟩)]
  dsimp only
  rw [if_pos ((Function.argminOn_le (fun B : Set V => (Cardinal.mk B)) P h).trans ha)]
  exact Function.argminOn_mem _ _ _

/-- Block a finite diagram by excluding every realization of the new labels. -/
private def dlBlockers {V : Type} (G : SimpleGraph V) (R : Finset V) (n : ℕ)
    (q : Set (Fin n × (Fin n ⊕ ↥R))) : Set (Set V) :=
  {A | ¬∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∉ A) ∧
       ∀ i j, (i,j) ∈ q → G.Adj (f i) (Sum.elim f Subtype.val j)}

private noncomputable def dlRules {V : Type} (G : SimpleGraph V) (κ : Cardinal) (R : Finset V) :
    Set V := ⋃ (n : ℕ) (q : Set (Fin n × (Fin n ⊕ ↥R))),
      dlBlock κ (dlBlockers G R n q)

private theorem dlRulesSmall {V : Type} (G : SimpleGraph V) {κ : Cardinal} (hk : ℵ₀ ≤ κ)
    (R : Finset V) : (Cardinal.mk (dlRules G κ R)) ≤ κ := by
  classical
  exact dlFamilySmall hk (Cardinal.mk_le_aleph0.trans hk) _ fun _ =>
    dlFamilySmall hk (Cardinal.mk_le_aleph0.trans hk) _ fun _ => dlBlockSize _ _

private theorem dlRulesMono {V : Type} (G : SimpleGraph V) {κ μ : Cardinal} (h : κ ≤ μ)
    (R : Finset V) : dlRules G κ R ⊆ dlRules G μ R :=
  Set.iUnion_mono fun _ => Set.iUnion_mono fun _ => dlBlockMono h _

private def dlFree {V : Type} (G : SimpleGraph V) (B : Set V) : Prop :=
  ∀ R X D : Finset V, (R : Set V) ⊆ B → (∀ x ∈ X, x ∉ B) →
    ∃ f : V → V, (X : Set V).InjOn f ∧ (∀ x ∈ X, f x ∉ B ∧ f x ∉ D) ∧
      (∀ z ∉ X, f z = z) ∧
      ∀ x ∈ X, ∀ y, (y ∈ X ∨ y ∈ R) → G.Adj x y → G.Adj (f x) (f y)

private theorem dlFreedom {V : Type} (G : SimpleGraph V) {κ : Cardinal} (hk : ℵ₀ ≤ κ)
    {B : Set V} (hb : (Cardinal.mk B) ≤ κ) (hh : ∀ R : Finset V, (R : Set V) ⊆ B → dlRules G κ R ⊆ B) :
    dlFree G B := by
  classical
  intro R X D hR hX
  let n := Fintype.card ↥X
  let e : Fin n ≃ ↥X := (Fintype.equivFin ↥X).symm
  let x : Fin n → V := fun i => (e i).val
  let q : Set (Fin n × (Fin n ⊕ ↥R)) :=
    {p | G.Adj (x p.1) (Sum.elim x Subtype.val p.2)}
  let P := dlBlockers G R n q
  have hm : dlBlock κ P ⊆ B := by
    intro v hv
    exact hh R hR (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨q,hv⟩⟩)
  have hn : B ∪ (D : Set V) ∉ P := by
    intro hp
    have hd : (Cardinal.mk (D : Set V)) ≤ κ := Cardinal.mk_le_aleph0.trans hk
    have h₁ := dlBlockHits hp (dlUnionSmall hk hb hd)
    exact h₁ ⟨x,Subtype.val_injective.comp e.injective,
      fun i hi => hX _ (e i).property (hm hi),fun _ _ h => h⟩
  unfold P dlBlockers at hn
  simp only [Set.mem_ofPred_eq,not_not] at hn
  obtain ⟨a,ha,hv,hg⟩ := hn
  let f : V → V := fun z => if h : z ∈ X then a (e.symm ⟨z,h⟩) else z
  have he : ∀ i, f (x i) = a i := by
    intro i
    simp [f,x,(e i).property]
  have hz : ∀ z ∈ X, ∃ i, x i = z := by
    intro z h
    exact ⟨e.symm ⟨z,h⟩,by simp [x]⟩
  have hr : ∀ z ∉ X, f z = z := fun z h => dif_neg h
  refine ⟨f,?_,?_,hr,?_⟩
  · intro v h₁ w h₂ hf
    obtain ⟨i,rfl⟩ := hz v h₁
    obtain ⟨j,rfl⟩ := hz w h₂
    rw [he,he] at hf
    exact congrArg x (ha hf)
  · intro v h₁
    obtain ⟨i,rfl⟩ := hz v h₁
    rw [he]
    exact ⟨fun h => hv i (.inl h), fun h => hv i (.inr h)⟩
  intro v h₁ z h h'
  obtain ⟨i,rfl⟩ := hz v h₁
  rw [he]
  rcases h with h|h
  · obtain ⟨j,rfl⟩ := hz z h
    rw [he]
    exact hg i (.inl j) h'
  rw [hr z (fun hz' => hX _ hz' (hR h))]
  exact hg i (.inr ⟨z,h⟩) h'

private theorem dlRank {V α : Type} [LinearOrder α] [WellFoundedLT α] (B : α → Set V)
    (hm : Monotone B) (h : ∀ v, ∃ i, v ∈ B i) :
    ∃ r : V → α, ∀ i, {v | r v ≤ i} = B i := by
  let r := fun v => wellFounded_lt.min {i | v ∈ B i} (h v)
  refine ⟨r,fun i => ?_⟩
  ext v
  exact ⟨fun hi => hm (show r v ≤ i from hi) (wellFounded_lt.min_mem _ (h v)),
    fun hv => le_of_not_gt (wellFounded_lt.not_lt_min {j | v ∈ B j} hv)⟩

private theorem dlHierarchy {V : Type} (G : SimpleGraph V) (hv : ℵ₀ < (Cardinal.mk V)) :
    ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α) (r : V → α),
      (∀ i, (Cardinal.mk {v | r v = i}) < (Cardinal.mk V)) ∧ (∀ i, dlFree G {v | r v ≤ i}) := by
  let α := ((Cardinal.mk V)).ord.ToType
  have ha : (Cardinal.mk α) = (Cardinal.mk V) := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp ha
  let κ := fun i : α => max ℵ₀ (Cardinal.mk (Set.Iic i))
  have hk : ∀ i, ℵ₀ ≤ κ i := fun i => le_max_left _ _
  have ht : ∀ i, κ i < (Cardinal.mk V) := by
    intro i
    have hi : (Cardinal.mk (Set.Iic i)) < (Cardinal.mk α) :=
      Cardinal.mk_Iic_lt i (by unfold α;simp) (hv.le.trans_eq ha.symm)
    exact max_lt hv (hi.trans_eq ha)
  let B := fun i : α => dlHull (dlRules G (κ i)) (e '' Set.Iic i)
  have hb : ∀ i, (Cardinal.mk (B i)) ≤ κ i := fun i =>
    dlHullSize (hk i) _ (dlRulesSmall G (hk i))
      (Cardinal.mk_image_le.trans (le_max_right _ _))
  have hm : Monotone B := by
    intro i j hij
    have hs : Set.Iic i ⊆ Set.Iic j := Set.Iic_subset_Iic.mpr hij
    exact dlHullMono (dlRulesMono G (max_le_max le_rfl (Cardinal.mk_monotone hs)))
      (Set.image_mono hs)
  have hf : ∀ v, ∃ i, v ∈ B i := by
    intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    exact ⟨i, Set.mem_iUnion.mpr ⟨0,Set.mem_image_of_mem e (Set.mem_Iic.mpr le_rfl)⟩⟩
  obtain ⟨r,hr⟩ := dlRank B hm hf
  refine ⟨α,inferInstance,inferInstance,r,?_,?_⟩
  · intro i
    have hs : {v | r v = i} ⊆ B i := by
      rw [← hr]
      exact fun _ h => le_of_eq h
    exact (Cardinal.mk_monotone hs).trans_lt ((hb i).trans_lt (ht i))
  intro i
  rw [hr]
  exact dlFreedom G (hk i) (hb i) fun _ => dlHullClosed _ _

-- Replicate a rooted pattern, with a one-time charge for its roots.
private theorem dlEmbed {V W : Type} [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {Z X : Finset V} (hx : X ⊆ Z) (f : V → W) (hi : (Z : Set V).InjOn f)
    (he : ∀ x ∈ X, ∀ y ∈ Z, G.Adj x y → H.Adj (f x) (f y)) (c : W → Bool) :
    dlCost G (c ∘ f) Z X ≤ dlCost H c (Z.image f) (X.image f) := by
  classical
  unfold dlCost
  rw [Finset.sum_image (hi.mono (show (X : Set V) ⊆ Z from hx))]
  apply Finset.sum_le_sum
  intro x h
  rw [Finset.sum_image hi]
  apply Finset.sum_le_sum
  intro y hy
  unfold dlEdge
  by_cases ha : G.Adj x y
  · rw [if_pos ha,if_pos (he x h y hy ha)]
    exact le_rfl
  rw [if_neg ha]
  exact Nat.zero_le _

private theorem dlInherit {V : Type} {G : SimpleGraph V} {C : ℕ} (h : dlLinear G C)
    (S : Set V) : dlLinear (G.induce S) C := by
  classical
  intro X
  obtain ⟨c,hc⟩ := h (X.image Subtype.val)
  refine ⟨c ∘ Subtype.val,?_⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  exact (dlEmbed (Finset.Subset.refl X) Subtype.val Subtype.val_injective.injOn
    (fun _ _ _ _ h => h) c).trans hc

private theorem dlCopy {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Set V} (hf : dlFree G B)
    (R X D : Finset V) (hr : (R : Set V) ⊆ B) (hx : ∀ x ∈ X, x ∉ B) :
    ∃ Z : Finset V, (∀ z ∈ Z, z ∉ B ∧ z ∉ D) ∧ Z.card = X.card ∧
      ∀ c : V → Bool, ∃ a : V → Bool, (∀ v ∈ B, a v = c v) ∧
        dlCost G a (X ∪ R) X ≤ dlCost G c (Z ∪ R) Z := by
  obtain ⟨f,hi,ho,he,hg⟩ := hf R X D hr hx
  have hb : ∀ v ∈ B, f v = v := fun v h => he v (fun hv => hx v hv h)
  have ht : ((X ∪ R : Finset V) : Set V).InjOn f := by
    intro x h₁ y h₂ h
    rcases Finset.mem_union.mp h₁ with h₁|h₁ <;> rcases Finset.mem_union.mp h₂ with h₂|h₂
    · exact hi h₁ h₂ h
    · rw [hb y (hr h₂)] at h
      exact ((ho x h₁).1 (h.symm ▸ hr h₂)).elim
    · rw [hb x (hr h₁)] at h
      exact ((ho y h₂).1 (h ▸ hr h₁)).elim
    rw [hb x (hr h₁),hb y (hr h₂)] at h
    exact h
  have hp : R.image f = R := by
    have hg' : R.image f = R.image id := Finset.image_congr (fun v hv => hb v (hr hv))
    rw [hg',Finset.image_id]
  refine ⟨X.image f,?_,Finset.card_image_of_injOn hi,fun c => ⟨c ∘ f,?_,?_⟩⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact ho v hv
  · intro v hv
    simp only [Function.comp_apply,hb v hv]
  have hl := dlEmbed (G := G) (H := G) (Finset.subset_union_left (s₁ := X) (s₂ := R))
    f ht (fun x h y hy => hg x h y (Finset.mem_union.mp hy)) c
  rwa [Finset.image_union,hp] at hl

private theorem dlCopies {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Set V} (hf : dlFree G B)
    (R X : Finset V) (hr : (R : Set V) ⊆ B) (hx : ∀ x ∈ X, x ∉ B) (k : ℕ) :
    ∃ Y : Finset V, (∀ y ∈ Y, y ∉ B) ∧ Y.card = k*X.card ∧
      ∀ c : V → Bool, ∃ a : V → Bool, (∀ v ∈ B, a v = c v) ∧
        k*dlCost G a (X ∪ R) X ≤ dlCost G c (Y ∪ R) Y := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp,fun c => ⟨c,by simp⟩⟩
  | succ k ih =>
    obtain ⟨Y,hy,hm,hc⟩ := ih
    obtain ⟨Z,hz,hn,ha⟩ := dlCopy hf R X Y hr hx
    have hd : Disjoint Y Z := Finset.disjoint_left.mpr fun w h h' => (hz w h').2 h
    refine ⟨Y ∪ Z,?_,?_,fun c => ?_⟩
    · intro w hw
      exact (Finset.mem_union.mp hw).elim (hy w) (fun h => (hz w h).1)
    · rw [Finset.card_union_of_disjoint hd,hm,hn,Nat.succ_mul]
    obtain ⟨a,hab,h₁⟩ := hc c
    obtain ⟨b,hbb,h₂⟩ := ha c
    have h₃ := add_le_add h₁ h₂
    have h₄ : dlCost G c (Y ∪ R) Y + dlCost G c (Z ∪ R) Z ≤
        dlCost G c (Y ∪ Z ∪ R) (Y ∪ Z) := by
      rw [dlCostUnion G c _ hd]
      exact add_le_add
        (dlCostMono _ _ (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _))
          (Finset.Subset.refl _))
        (dlCostMono _ _ (Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _))
          (Finset.Subset.refl _))
    rcases le_total (dlCost G a (X ∪ R) X) (dlCost G b (X ∪ R) X) with h|h
    · refine ⟨a,hab,?_⟩
      rw [Nat.succ_mul]
      exact (add_le_add le_rfl h).trans (h₃.trans h₄)
    refine ⟨b,hbb,?_⟩
    rw [Nat.succ_mul]
    exact (add_le_add (Nat.mul_le_mul_left k h) le_rfl).trans (h₃.trans h₄)

private theorem dlBare {V : Type} [DecidableEq V] {G : SimpleGraph V} {C : ℕ} {B : Set V}
    (hl : dlLinear G C) (hf : dlFree G B)
    (R X : Finset V) (hr : (R : Set V) ⊆ B) (hx : ∀ x ∈ X, x ∉ B) :
    ∃ a : V → Bool, dlCost G a (X ∪ R) X ≤ C*X.card := by
  let k := C * R.card + 1
  obtain ⟨Y,_,hy,hc⟩ := dlCopies hf R X hr hx k
  obtain ⟨c,h⟩ := hl (Y ∪ R)
  obtain ⟨a,_,ha⟩ := hc c
  have hb := ha.trans ((dlCostMono G c (Finset.Subset.refl _) Finset.subset_union_left).trans h)
  have hp := hb.trans (Nat.mul_le_mul_left _ (Finset.card_union_le Y R))
  rw [hy,Nat.mul_add,mul_left_comm C] at hp
  refine ⟨a,le_of_not_gt fun hn => ?_⟩
  have hg := Nat.mul_le_mul_left k hn
  rw [Nat.mul_succ] at hg
  have ht : C*R.card < k := by unfold k;omega
  omega

-- Many common neighbors force agreement. This substitutes for a limiting star law.
/-- If two labels differ, every common neighbor charges at least one of the two. -/
private theorem dlAgree {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {D X U : Finset V} {c : V → Bool} {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) (hu : U ⊆ D)
    (ha : ∀ u ∈ U, G.Adj x u ∧ G.Adj y u)
    (hc : dlCost G c D X < U.card) : c x = c y := by
  classical
  by_contra h
  have hn : x ≠ y := fun e => h (congrArg c e)
  have hd : Disjoint ({x} : Finset V) {y} := by simp [hn]
  have h₁ : ({x} : Finset V) ∪ {y} ⊆ X := Finset.union_subset
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_subset_iff.mpr hy)
  have hh := (dlCostMono G c hu h₁).trans_lt hc
  rw [dlCostUnion G c _ hd] at hh
  have hp : U.card ≤ dlCost G c U {x} + dlCost G c U {y} := by
    unfold dlCost
    rw [Finset.sum_singleton,Finset.sum_singleton,← Finset.sum_add_distrib]
    apply le_trans (b := ∑ _ ∈ U, 1) (by simp)
    refine Finset.sum_le_sum fun u h' => ?_
    unfold dlEdge
    rw [if_pos (ha u h').1,if_pos (ha u h').2]
    unfold dlEq
    cases ex : c x <;> cases ey : c y <;> cases ez : c u <;> simp [ex,ey] at h ⊢
  exact (not_lt_of_ge hp) hh

private theorem dlOne {V : Type} {G : SimpleGraph V} {B : Set V}
    (hf : dlFree G B) (D F : Finset V) (hd : (D : Set V) ⊆ B)
    (x : V) (hx : x ∉ B) (U : Finset V) (hu : U ⊆ D)
    (ha : ∀ u ∈ U, G.Adj x u) :
    ∃ y, y ∉ B ∧ y ∉ F ∧ ∀ u ∈ U, G.Adj y u := by
  classical
  obtain ⟨f,_,ho,he,hg⟩ := hf D {x} F hd (by simp [hx])
  obtain ⟨hy,hf'⟩ := ho x (Finset.mem_singleton_self _)
  refine ⟨f x,hy,hf',fun u h => ?_⟩
  have ht := hg x (Finset.mem_singleton_self _) u (.inr (hu h)) (ha u h)
  have hn : u ≠ x := by rintro rfl;exact hx (hd (hu h))
  rwa [he u (by simpa using hn)] at ht

private theorem dlCharge {V : Type} {G : SimpleGraph V} {D A : Finset V} {x y : V}
    {c : V → Bool} (he : c x = c y) (ha : A ⊆ D) (hg : ∀ u ∈ A, G.Adj y u) :
    dlRow c (x,A) ≤ ∑ u ∈ D, dlEdge G c y u := by
  classical
  have hh : dlRow c (x,A) = ∑ u ∈ A, dlEdge G c y u := by
    apply Finset.sum_congr rfl
    intro u h
    simp [dlEq,dlEdge,hg _ h,he]
  rw [hh]
  exact Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _)

private theorem dlClones {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Set V}
    (hf : dlFree G B) (D F E : Finset V) (hd : (D : Set V) ⊆ B)
    (T : ℕ) (K : List (V × Finset V))
    (hk : ∀ s ∈ K, s.1 ∈ E ∧ s.1 ∉ B ∧ s.2 ⊆ D ∧
      (∀ u ∈ s.2, G.Adj s.1 u) ∧
      ∃ U ⊆ D, T < U.card ∧ ∀ u ∈ U, G.Adj s.1 u) :
    ∃ Z : Finset V, Z.card = K.length ∧ (∀ z ∈ Z, z ∉ B ∧ z ∉ F) ∧
      ∀ c : V → Bool, ∀ X : Finset V, E ⊆ X → Z ⊆ X →
        dlCost G c D X ≤ T → dlRows c K ≤ dlCost G c D Z := by
  induction K with
  | nil => exact ⟨∅,by simp [dlRows]⟩
  | cons s K ih =>
    obtain ⟨Z,hz,ho,hc⟩ := ih (fun t h => hk _ (List.mem_cons_of_mem _ h))
    obtain ⟨he,hb,ha,hg,U,hu,ht,hi⟩ := hk s (List.mem_cons_self)
    obtain ⟨y,hy,hn,hv⟩ := dlOne hf D (F ∪ Z) hd _ hb (s.2 ∪ U)
      (Finset.union_subset ha hu) (fun u h => (Finset.mem_union.mp h).elim (hg u) (hi u))
    obtain ⟨h₁,h₂⟩ := not_or.mp (fun h => hn (Finset.mem_union.mpr h))
    refine ⟨insert y Z,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem h₂,hz,List.length_cons]
    · intro z h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨hy,h₁⟩
      exact ho z h
    intro c X hE hZ hT
    have hq : c s.1 = c y := dlAgree (hE he) (hZ (Finset.mem_insert_self _ _))
      hu (fun u h => ⟨hi u h,hv u (Finset.mem_union_right _ h)⟩) (hT.trans_lt ht)
    have hp := dlCharge hq ha (fun u h => hv u (Finset.mem_union_left _ h))
    rw [dlRowsCons]
    unfold dlCost
    rw [Finset.sum_insert h₂]
    exact add_le_add hp (hc c X hE ((Finset.subset_insert _ _).trans hZ) hT)

-- Bookkeeping for row multiplicities and rank cuts.
private def dlRep {A : Type} (k : ℕ) (L : List A) : List A :=
  (List.replicate k L).flatten

private theorem dlRepMem {A : Type} {k : ℕ} {L : List A} {x : A} (h : x ∈ dlRep k L) : x ∈ L := by
  obtain ⟨T,ht,hx⟩ := List.mem_flatten.mp h
  exact (List.mem_replicate.mp ht).2 ▸ hx

private theorem dlRepLen {A : Type} (k : ℕ) (L : List A) :
    (dlRep k L).length = k * L.length := by
  induction k with
  | zero => simp [dlRep]
  | succ k ih =>
    have h : dlRep (k+1) L = L ++ dlRep k L := by simp [dlRep,List.replicate_succ]
    rw [h,List.length_append,ih,Nat.succ_mul,add_comm]

private theorem dlRepRows {V : Type} (c : V → Bool) (k : ℕ) (L : List (V × Finset V)) :
    dlRows c (dlRep k L) = k * dlRows c L := by
  induction k with
  | zero => simp [dlRep,dlRows]
  | succ k ih =>
    have h : dlRep (k+1) L = L ++ dlRep k L := by simp [dlRep,List.replicate_succ]
    rw [h,dlRowsAppend,ih,Nat.succ_mul,add_comm]

private theorem dlSplit {V : Type} (L : List (V × Finset V)) (P : V × Finset V → Prop) :
    ∃ H A : List (V × Finset V),
      (∀ s ∈ H, s ∈ L ∧ P s) ∧ (∀ s ∈ A, s ∈ L ∧ ¬ P s) ∧
      L.length = H.length+A.length ∧ ∀ c, dlRows c L = dlRows c H + dlRows c A := by
  induction L with
  | nil => exact ⟨[],[],by simp [dlRows]⟩
  | cons s L ih =>
    obtain ⟨H,A,hH,hA,hn,he⟩ := ih
    by_cases h : P s
    · refine ⟨s::H,A,?_,?_,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact ⟨List.mem_cons_self,h⟩
        exact ⟨List.mem_cons_of_mem _ (hH _ ht).1,(hH _ ht).2⟩
      · exact fun _ ht => ⟨List.mem_cons_of_mem _ (hA _ ht).1,(hA _ ht).2⟩
      · simp only [List.length_cons];omega
      · intro c
        rw [dlRowsCons,dlRowsCons,he];omega
    refine ⟨H,s::A,?_,?_,?_,?_⟩
    · exact fun _ ht => ⟨List.mem_cons_of_mem _ (hH _ ht).1,(hH _ ht).2⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨List.mem_cons_self,h⟩
      exact ⟨List.mem_cons_of_mem _ (hA _ ht).1,(hA _ ht).2⟩
    · simp only [List.length_cons];omega
    intro c
    rw [dlRowsCons,dlRowsCons,he];omega

private theorem dlRowsAgree {V α : Type} [LinearOrder α] {G : SimpleGraph V} {r : V → α}
    {i : α} {L : List (V × Finset V)}
    (hl : ∀ s ∈ L, dlStar G r s ∧ r s.1 ≤ i)
    {a c : V → Bool} (hc : ∀ v, r v ≤ i → a v = c v) :
    dlRows a L = dlRows c L := by
  unfold dlRows
  congr 1
  apply List.map_congr_left
  intro s h
  obtain ⟨hs,hi⟩ := hl s h
  apply Finset.sum_congr rfl
  intro u hu
  unfold dlEq
  rw [hc _ hi,hc _ ((hs.2 u hu).2.le.trans hi)]

private theorem dlEarlier {V α : Type} [LinearOrder α] {r : V → α}
    {i : α} (h : ∃ j, j < i) (S : Finset V) (hs : ∀ v ∈ S, r v < i) :
    ∃ j < i, ∀ v ∈ S, r v ≤ j := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · exact ⟨_,h.choose_spec,by simp⟩
  obtain ⟨v,hv,hm⟩ := S.exists_max_image r hn
  exact ⟨r v,hs v hv,hm⟩

-- A finite set of earlier ranks suffices at each step, including limit ranks.
/-- Collect finitely many lower anchors before choosing the smaller rank cut. -/
private theorem dlLower {V α : Type} [LinearOrder α] [DecidableEq V]
    {G : SimpleGraph V} {r : V → α} {i : α} (hh : ∃ j, j < i)
    (P : Finset V) (hp : ∀ v ∈ P, r v ≤ i)
    (H : List (V × Finset V)) (hs : ∀ s ∈ H, s.1 ∈ P ∧ dlStar G r s ∧ r s.1 = i)
    (T : ℕ) :
    ∃ j < i, ∃ D F : Finset V, (∀ v ∈ D, r v ≤ j) ∧
      (∀ v ∈ F, r v = i) ∧ F.card ≤ P.card ∧ P ⊆ F ∪ D ∧
      ∀ s ∈ H, s.1 ∈ F ∧ s.1 ∉ {v | r v ≤ j} ∧ s.2 ⊆ D ∧
        (∀ u ∈ s.2, G.Adj s.1 u) ∧
        ∃ U ⊆ D, T < U.card ∧ ∀ u ∈ U, G.Adj s.1 u := by
  classical
  have he : ∀ s ∈ H, ∃ A : Finset V, T < A.card ∧
      ∀ v ∈ A, G.Adj s.1 v ∧ r v < i := by
    intro s h
    obtain ⟨_,ha,hb⟩ := hs s h
    obtain ⟨A,hA,hc⟩ := ha.1.exists_subset_card_eq (T+1)
    exact ⟨A,by omega,fun v hv => ⟨(hA hv).1,(hA hv).2.trans_eq hb⟩⟩
  choose! A ha hb using he
  let F := P.filter (fun v => r v = i)
  let Z := H.toFinset.biUnion (fun s => s.2 ∪ A s)
  let D := P.filter (fun v => r v < i) ∪ Z
  have hd : ∀ v ∈ D, r v < i := by
    intro v h
    rcases Finset.mem_union.mp h with h|h
    · exact (Finset.mem_filter.mp h).2
    obtain ⟨s,hs',hv⟩ := Finset.mem_biUnion.mp h
    have h₁ := List.mem_toFinset.mp hs'
    obtain ⟨_,h₂,h₃⟩ := hs s h₁
    rcases Finset.mem_union.mp hv with hv|hv
    · exact (h₂.2 v hv).2.trans_eq h₃
    exact (hb s h₁ v hv).2
  obtain ⟨j,hj,hd'⟩ := dlEarlier hh D hd
  refine ⟨j,hj,D,F,hd',fun v h => (Finset.mem_filter.mp h).2,Finset.card_filter_le _ _,?_,?_⟩
  · intro v hv
    rcases (hp v hv).eq_or_lt with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,h⟩))
  intro s h
  obtain ⟨h₁,h₂,h₃⟩ := hs s h
  have hz : s.2 ∪ A s ⊆ D := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,List.mem_toFinset.mpr h,hv⟩)
  exact ⟨Finset.mem_filter.mpr ⟨h₁,h₃⟩,not_le.mpr (hj.trans_eq h₃.symm),
    Finset.subset_union_left.trans hz,fun v hv => (h₂.2 v hv).1,
    A s,Finset.subset_union_right.trans hz,ha s h,fun v hv => (hb s h v hv).1⟩

private theorem dlCombine {V : Type} [DecidableEq V] (G : SimpleGraph V) (c : V → Bool)
    {D F R Y Z : Finset V} (hr : R ⊆ F ∪ D) (hy : Disjoint Y Z) :
    dlCost G c (Y ∪ R) Y + dlCost G c D Z ≤
      dlCost G c ((Y ∪ Z ∪ F) ∪ D) (Y ∪ Z ∪ F) := by
  let M := Y ∪ Z ∪ F ∪ D
  have h₁ : Y ∪ R ⊆ M := by
    unfold M
    rw [Finset.union_assoc]
    exact Finset.union_subset_union Finset.subset_union_left hr
  have h₂ : D ⊆ M := Finset.subset_union_right
  apply le_trans (b := dlCost G c M (Y ∪ Z))
  · rw [dlCostUnion G c M hy]
    exact add_le_add (dlCostMono _ _ h₁ (Finset.Subset.refl _))
      (dlCostMono _ _ h₂ (Finset.Subset.refl _))
  exact dlCostMono _ _ (Finset.Subset.refl _) Finset.subset_union_left

private theorem dlAbsorb {k C w n : ℕ} (p : ℕ) (hk : C*p < k)
    (h : k*w ≤ C*(k*n+p)) : w ≤ C*n := by
  rw [Nat.mul_add,mul_left_comm C] at h
  apply le_of_not_gt
  intro hn
  have hg := Nat.mul_le_mul_left k hn
  rw [Nat.mul_succ] at hg
  omega

private def dlClaim {V α : Type} [LinearOrder α] [DecidableEq V] (G : SimpleGraph V)
    (r : V → α) (C : ℕ) (i : α) : Prop :=
  ∀ (L : List (V × Finset V)), (∀ s ∈ L, dlStar G r s ∧ r s.1 ≤ i) →
    ∀ R X : Finset V, (∀ v ∈ R, r v ≤ i) → (∀ v ∈ X, i < r v) →
    ∃ c : V → Bool, dlCost G c (X ∪ R) X + dlRows c L ≤ C*(X.card + L.length)

-- Induction on the rank cut with one pattern and a finite list of earlier stars.
/-- Amplify both the upper rows and the old pattern. The original upper roots
cost only once. Common earlier anchors force the clones to have the same sign. -/
private theorem dlAmplify {V α : Type} [LinearOrder α] [DecidableEq V]
    {G : SimpleGraph V} {r : V → α} {C : ℕ} {i : α}
    (hf : ∀ j, dlFree G {v | r v ≤ j})
    (ih : ∀ j < i, dlClaim G r C j)
    (L : List (V × Finset V)) (hl : ∀ s ∈ L, dlStar G r s ∧ r s.1 ≤ i)
    (hh : ∃ j, j < i)
    (R X : Finset V) (hr : ∀ v ∈ R, r v ≤ i) (hx : ∀ v ∈ X, i < r v) :
    ∃ a : V → Bool, dlCost G a (X ∪ R) X + dlRows a L ≤ C*(X.card+L.length) := by
  obtain ⟨H,A,hH,hA,hn,hs⟩ := dlSplit L (fun s => r s.1 = i)
  let P := R ∪ (L.map Prod.fst).toFinset
  have hp : ∀ v ∈ P, r v ≤ i := by
    intro v h
    rcases Finset.mem_union.mp h with h|h
    · exact hr _ h
    obtain ⟨s,ho,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact (hl s ho).2
  have hc : ∀ s ∈ L, s.1 ∈ P := fun s h =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,h,rfl⟩))
  let k := C*P.card+1
  let T := C*(k*(X.card+L.length)+P.card)
  have ht : ∀ s ∈ H, s.1 ∈ P ∧ dlStar G r s ∧ r s.1 = i := by
    intro s h
    obtain ⟨h₁,h₂⟩ := hH s h
    exact ⟨hc s h₁,(hl s h₁).1,h₂⟩
  obtain ⟨j,hj,D,F,hd,he,hf',hp',hhigh⟩ := dlLower hh P hp H ht T
  have hlower : ∀ s ∈ dlRep k A, dlStar G r s ∧ r s.1 ≤ j := by
    intro s h
    obtain ⟨h₁,h₂⟩ := hA s (dlRepMem h)
    refine ⟨(hl s h₁).1,?_⟩
    rcases Finset.mem_union.mp (hp' (hc s h₁)) with h|h
    · exact (h₂ (he _ h)).elim
    exact hd _ h
  obtain ⟨Y,hy,hy',hcopy⟩ := dlCopies (hf i) R X (fun _ h => hr _ h)
    (fun v h => not_le.mpr (hx v h)) k
  obtain ⟨Z,hz,ho,hcharge⟩ := dlClones (hf j) D Y F (fun _ h => hd _ h)
    T (dlRep k H) (fun _ h => hhigh _ (dlRepMem h))
  let W := Y ∪ Z ∪ F
  have hw : ∀ v ∈ W, j < r v := by
    intro v h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact hj.trans (lt_of_not_ge (hy v h))
      exact lt_of_not_ge (ho v h).1
    exact hj.trans_eq (he _ h).symm
  have hw' : W.card + (dlRep k A).length ≤ k*(X.card+L.length)+P.card := by
    have h₁ := Finset.card_union_le (Y ∪ Z) F
    have h₂ := Finset.card_union_le Y Z
    rw [dlRepLen] at hz ⊢
    rw [hn,Nat.mul_add,Nat.mul_add]
    unfold W
    omega
  obtain ⟨c,hc'⟩ := ih j hj _ hlower D W hd hw
  have hb : dlCost G c (W ∪ D) W + dlRows c (dlRep k A) ≤ T :=
    hc'.trans (Nat.mul_le_mul_left C hw')
  have hb' : dlCost G c D W ≤ T :=
    (dlCostMono G c Finset.subset_union_right (Finset.Subset.refl W)).trans
      ((Nat.le_add_right _ _).trans hb)
  have h₁ := hcharge c W Finset.subset_union_right
    (Finset.subset_union_right.trans Finset.subset_union_left) hb'
  rw [dlRepRows] at h₁ hb
  obtain ⟨a,ha,ha'⟩ := hcopy c
  have h₂ : Disjoint Y Z := Finset.disjoint_left.mpr fun z h₁ h₂ => (ho z h₂).2 h₁
  have h₃ := dlCombine G c (Finset.subset_union_left.trans hp') h₂
  refine ⟨a,dlAbsorb P.card (show C*P.card < k from Nat.lt_succ_self _) ?_⟩
  rw [dlRowsAgree hl ha,hs,Nat.mul_add,Nat.mul_add,← add_assoc]
  exact (add_le_add_left ((add_le_add ha' h₁).trans h₃) _).trans hb

private theorem dlWin {V α : Type} [LinearOrder α] [WellFoundedLT α]
    {G : SimpleGraph V} {r : V → α} {C : ℕ}
    (hl : dlLinear G C) (hf : ∀ i, dlFree G {v | r v ≤ i}) : dlWins (dlStar G r) C := by
  classical
  have hall : ∀ i, dlClaim G r C i := by
    intro i
    induction i using (wellFounded_lt : WellFounded (fun i j : α => i < j)).induction with
    | h i ih =>
      intro L h R X hr hx
      cases L with
      | nil =>
        obtain ⟨a,ha⟩ := dlBare hl (hf i) R X (fun _ h => hr _ h)
          (fun v h => not_le.mpr (hx _ h))
        exact ⟨a, by simpa [dlRows] using ha⟩
      | cons s L =>
        obtain ⟨hs,hq⟩ := h s List.mem_cons_self
        obtain ⟨v,hv⟩ := hs.1.nonempty
        exact dlAmplify hf ih _ h ⟨r v,hv.2.trans_le hq⟩ R X hr hx
  intro L h
  rcases L with _|⟨s,L⟩
  · exact ⟨fun _ => false, by simp [dlRows]⟩
  let Q := (s::L).toFinset
  have hQ : Q.Nonempty := ⟨s,List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨t,_,hm⟩ := Q.exists_max_image (fun s => r s.1) hQ
  obtain ⟨a,ha⟩ := hall (r t.1) (s::L)
    (fun q hq => ⟨h _ hq,hm _ (List.mem_toFinset.mpr hq)⟩) ∅ ∅ (by simp) (by simp)
  exact ⟨a,by simpa [dlCost] using ha⟩

-- Induction on vertex cardinality. A countably colorable set is a removable exception.
private theorem dlCount {C : ℕ} (V : Type) (G : SimpleGraph V) (hl : dlLinear G C) : dlColor G := by
  suffices ∀ κ : Cardinal.{0}, ∀ (W : Type) (H : SimpleGraph W),
      (Cardinal.mk W) = κ → dlLinear H C → dlColor H from this _ V G rfl hl
  intro κ
  induction κ using (wellFounded_lt : WellFounded (fun a b : Cardinal.{0} => a < b)).induction with
  | h κ ih =>
    intro W H he hh
    rcases le_or_gt (Cardinal.mk W) ℵ₀ with h|h
    · have : Countable W := Cardinal.mk_le_aleph0_iff.mp h
      obtain ⟨c,hc⟩ := Countable.exists_injective_nat W
      exact ⟨c,fun x y h e => h.ne (hc e)⟩
    obtain ⟨α,ho,hw,r,hb,hf⟩ := dlHierarchy H h
    exact dlAssemble (dlWin hh hf) (fun i =>
      ih _ ((hb i).trans_eq he) _ _ rfl (dlInherit hh _))

/-- A forbidden set may itself be uncountable if its induced graph is countably colorable. -/
private def dlThin {V : Type} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∃ c : V → ℕ, ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c x ≠ c y

private theorem dlEmpty {V : Type} (G : SimpleGraph V) : dlThin G ∅ :=
  ⟨fun _ => 0,by simp⟩

private theorem dlThinUnion {V : Type} {G : SimpleGraph V} {D : ℕ → Set V}
    (h : ∀ k, dlThin G (D k)) : dlThin G (⋃ k, D k) := by
  classical
  unfold dlThin at h
  choose c hc using h
  have hh : ∀ x ∈ ⋃ k, D k, ∃ k, x ∈ D k := fun _ h => Set.mem_iUnion.mp h
  choose! j hj using hh
  obtain ⟨p,hp⟩ := Countable.exists_injective_nat (ℕ × ℕ)
  refine ⟨fun x => p (j x,c (j x) x),fun x hx y hy h he => ?_⟩
  obtain ⟨ha,hb⟩ := Prod.mk.inj (hp he)
  have hl := hj x hx
  rw [ha] at hb hl
  exact hc _ x hl y (hj y hy) h hb

private theorem dlThinAdd {V : Type} {G : SimpleGraph V} {D : Set V} (hd : dlThin G D)
    (X : Finset V) : dlThin G (D ∪ X) := by
  classical
  obtain ⟨c,hc⟩ := hd
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat ↥X
  obtain ⟨p,hp⟩ := Countable.exists_injective_nat (Bool × ℕ)
  let f : V → Bool × ℕ := fun v => if h : v ∈ X then (true,g ⟨v,h⟩) else (false,c v)
  refine ⟨p ∘ f, fun x hx y hy h he => ?_⟩
  have hxy := hp he
  unfold f at hxy
  split at hxy <;> split at hxy
  · exact h.ne (congrArg Subtype.val (hg (Prod.mk.inj hxy).2))
  · simp at hxy
  · simp at hxy
  rename_i h₁ h₂
  exact hc x (hx.resolve_right h₁) y (hy.resolve_right h₂) h (Prod.mk.inj hxy).2

private theorem dlLiftColors {V : Type} {G : SimpleGraph V} {D : Set V} (hd : dlThin G D)
    (h : dlColor (G.induce Dᶜ)) : dlColor G := by
  classical
  obtain ⟨c,hc⟩ := h
  obtain ⟨g,hg⟩ := hd
  obtain ⟨p,hp⟩ := Countable.exists_injective_nat (Bool × ℕ)
  let f : V → Bool × ℕ := fun v => if h : v ∈ D then (true,g v) else (false,c ⟨v,h⟩)
  refine ⟨p ∘ f, fun x y h he => ?_⟩
  have hxy := hp he
  unfold f at hxy
  split at hxy <;> split at hxy
  · rename_i hx hy
    exact hg x hx y hy h (Prod.mk.inj hxy).2
  · simp at hxy
  · simp at hxy
  rename_i hx hy
  exact hc ⟨x,hx⟩ ⟨y,hy⟩ h (Prod.mk.inj hxy).2

private theorem dlUncolorable {V : Type} {G : SimpleGraph V} (h : G.chromaticCardinal = ℵ_ 1) :
    ¬ dlColor G := by
  rintro ⟨c,hc⟩
  have h₀ : G.chromaticCardinal ≤ (Cardinal.mk ℕ) :=
    csInf_le' ⟨ℕ,rfl,⟨SimpleGraph.Coloring.mk c (fun {x y} e => hc x y e)⟩⟩
  rw [h,Cardinal.mk_nat] at h₀
  exact aleph0_lt_aleph_one.not_ge h₀

/-- One fixed size works outside every countably colorable forbidden set. -/
private theorem dlUniform {V : Type} {G : SimpleGraph V} (h : ¬ dlColor G) (C : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ D : Set V, dlThin G D →
      ∃ X : Finset V, X.card = k ∧ (∀ v ∈ X, v ∉ D) ∧
        ∀ c : V → Bool, C*k < dlCost G c X X := by
  classical
  by_contra! hn
  have hs : ∀ k : ℕ, ∃ D : Set V, dlThin G D ∧
      ∀ X : Finset V, X.card = k → (∀ v ∈ X, v ∉ D) →
        ∃ c : V → Bool, dlCost G c X X ≤ C*k := by
    intro k
    rcases k with _|k
    · refine ⟨∅,dlEmpty G,fun X hx _ => ⟨fun _ => false,?_⟩⟩
      simp [dlCost,Finset.card_eq_zero.mp hx]
    exact hn _ (Nat.succ_pos k)
  choose D hd hg using hs
  apply h
  apply dlLiftColors (dlThinUnion hd)
  apply dlCount (C := C)
  intro X
  let Y : Finset V := X.image Subtype.val
  have he : Y.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hy : ∀ v ∈ Y, v ∉ D X.card := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact fun hm => x.property (Set.mem_iUnion.mpr ⟨_,hm⟩)
  obtain ⟨c,hc⟩ := hg _ Y he hy
  exact ⟨c ∘ Subtype.val, (dlEmbed (Finset.Subset.refl X) Subtype.val
    Subtype.val_injective.injOn (fun _ _ _ _ h => h) c).trans hc⟩

-- Compare the directed costs with the minimum and supremum in the OPN definitions.
private theorem dlMin {V : Type} (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeSet \ H.edgeSet).ncard = bipartiteDistance G := by
  let A := {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    (G.edgeSet \ H.edgeSet).ncard = k}
  have hn : A.Nonempty := by
    have hh : (⊥ : SimpleGraph V).IsBipartite :=
      ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (fun {_ _} h => h.elim)⟩
    exact ⟨_,⊥,bot_le,hh,rfl⟩
  exact csInf_mem hn

private theorem dlHG {V : Type} (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    {S : Set V} (hs : S.ncard = n) :
    bipartiteDistance (G.induce S) ≤ hG G n := by
  unfold hG
  refine le_csSup ?_ ⟨S,hs,rfl⟩
  refine ⟨Nat.choose (n+1) 2,?_⟩
  rintro _ ⟨T,ht,rfl⟩
  have : Finite T := (Set.finite_of_ncard_pos (ht.symm ▸ hn)).to_subtype
  obtain ⟨H,_,_,he⟩ := dlMin (G.induce T)
  rw [← he]
  exact (Set.ncard_le_card _).trans_eq (by rw [Sym2.natCard,Nat.card_coe_set_eq,ht])

private theorem dlFiber {V : Type} [DecidableEq V] (T : Finset (V × V)) (e : Sym2 V) :
    (T.filter (fun p => s(p.1,p.2) = e)).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have ht : T.filter (fun p => s(p.1,p.2) = s(x,y)) ⊆ {(x,y),(y,x)} := by
      rintro ⟨a,b⟩ h
      have hh := Sym2.eq_iff.mp (Finset.mem_filter.mp h).2
      simpa only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] using hh
    exact (Finset.card_le_card ht).trans
      ((Finset.card_insert_le _ _).trans (by simp))

private theorem dlErase {V : Type} [DecidableEq V] (G : SimpleGraph V) (c : V → Bool)
    (X : Finset V) (M : Finset (Sym2 V))
    (hm : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → c x = c y → s(x,y) ∈ M) :
    dlCost G c X X ≤ 2*M.card := by
  classical
  let T := (X ×ˢ X).filter fun p => G.Adj p.1 p.2 ∧ c p.1 = c p.2
  have he : dlCost G c X X = T.card := by
    unfold T
    rw [Finset.card_filter,Finset.sum_product]
    simp only [dlCost,dlEdge,dlEq,ite_and]
  have hf : (T : Set (V × V)).MapsTo (fun p => s(p.1,p.2)) M := by
    intro p hp
    obtain ⟨h,ha,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    exact hm _ h₁ _ h₂ ha hb
  rw [he,Finset.card_eq_sum_card_fiberwise hf]
  exact (Finset.sum_le_sum fun e _ => dlFiber T e).trans (by simp [mul_comm])

private theorem dlCut {V : Type} (G : SimpleGraph V) (X : Finset V) :
    ∃ c : V → Bool, dlCost G c X X ≤ 2*bipartiteDistance (G.induce (X : Set V)) := by
  classical
  obtain ⟨H,_,⟨g⟩,he⟩ := dlMin (G.induce (X : Set V))
  let S := (G.induce (X : Set V)).edgeSet \ H.edgeSet
  have hs : S.Finite := Set.toFinite _
  let M := hs.toFinset.image (Sym2.map Subtype.val)
  have hm : M.card ≤ bipartiteDistance (G.induce (X : Set V)) := by
    apply Finset.card_image_le.trans
    rw [← Set.ncard_eq_toFinset_card S hs,he]
  let c := fun v : V => if h : v ∈ X then finTwoEquiv (g ⟨v,h⟩) else false
  refine ⟨c,(dlErase G c X M ?_).trans (Nat.mul_le_mul_left 2 hm)⟩
  intro x hx y hy h e
  unfold c at e
  rw [dif_pos hx,dif_pos hy] at e
  have h₁ : ¬ H.Adj ⟨x,hx⟩ ⟨y,hy⟩ := fun ha => g.valid ha (finTwoEquiv.injective e)
  have h₂ : s((⟨x,hx⟩ : ↥(X : Set V)),⟨y,hy⟩) ∈ S := ⟨h,h₁⟩
  exact Finset.mem_image.mpr ⟨_,hs.mem_toFinset.mpr h₂,rfl⟩

-- One size works uniformly outside every countably colorable set. Pad to exact size.
/-- Disjoint copies need only share a lower cost guarantee, not an isomorphism type. -/
private theorem dlPack {V : Type} {G : SimpleGraph V} {k C : ℕ}
    (hs : ∀ D : Set V, dlThin G D →
      ∃ X : Finset V, X.card = k ∧ (∀ v ∈ X, v ∉ D) ∧
        ∀ c : V → Bool, C*k < dlCost G c X X)
    {D : Set V} (hd : dlThin G D) (q : ℕ) :
    ∃ Y : Finset V, Y.card = q*k ∧ (∀ v ∈ Y, v ∉ D) ∧
      ∀ c : V → Bool, C*(q*k) ≤ dlCost G c Y Y := by
  classical
  induction q with
  | zero => exact ⟨∅,by simp⟩
  | succ q ih =>
    obtain ⟨Y,hy,hv,hw⟩ := ih
    obtain ⟨X,hx,ho,hb⟩ := hs _ (dlThinAdd hd Y)
    have ht : Disjoint Y X :=
      Finset.disjoint_left.mpr fun v h₁ h₂ => ho _ h₂ (.inr h₁)
    refine ⟨Y ∪ X,?_,?_,fun c => ?_⟩
    · rw [Finset.card_union_of_disjoint ht,hy,hx,Nat.succ_mul]
    · intro v h
      exact (Finset.mem_union.mp h).elim (hv v) (fun h h' => ho v h (.inl h'))
    rw [Nat.succ_mul,Nat.mul_add,dlCostUnion G c _ ht]
    exact add_le_add ((hw c).trans
      (dlCostMono _ _ Finset.subset_union_left (Finset.Subset.refl _)))
      ((hb c).le.trans (dlCostMono _ _ Finset.subset_union_right (Finset.Subset.refl _)))

/-- The threshold is independent of the countably colorable forbidden subgraph. -/
private theorem dlResilient {V : Type} {G : SimpleGraph V} (h : ¬ dlColor G) (C : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ n ≥ k, ∀ D : Set V, dlThin G D →
      ∃ X : Finset V, X.card = n ∧ (∀ v ∈ X, v ∉ D) ∧
        C*n ≤ bipartiteDistance (G.induce (X : Set V)) := by
  classical
  obtain ⟨k,hk,hs⟩ := dlUniform h (4*C)
  refine ⟨k,hk,fun n hn D hd => ?_⟩
  obtain ⟨Y,hy,hv,hw⟩ := dlPack hs hd (n/k)
  obtain ⟨P,hp,ho,_⟩ := hs _ (dlThinAdd hd Y)
  have hm := Nat.mod_lt n hk
  obtain ⟨Z,hz,hz'⟩ := Finset.exists_subset_card_eq (hm.le.trans_eq hp.symm)
  have ht : Disjoint Y Z :=
    Finset.disjoint_left.mpr fun v h₁ h₂ => ho v (hz h₂) (.inr h₁)
  refine ⟨Y ∪ Z,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint ht,hy,hz',Nat.div_add_mod']
  · intro v h
    exact (Finset.mem_union.mp h).elim (hv v) (fun h h' => ho v (hz h) (.inl h'))
  obtain ⟨c,hc⟩ := dlCut G (Y ∪ Z)
  have hq := Nat.mul_le_mul_right k (Nat.div_pos hn hk)
  have hr : n ≤ 2*(n/k*k) := by
    have he := Nat.div_add_mod' n k
    omega
  have h₁ := (hw c).trans ((dlCostMono _ _ Finset.subset_union_left
    Finset.subset_union_left).trans hc)
  have h₂ : 2*(C*n) ≤ 4*C*(n/k*k) := calc
    _ ≤ 2*(C*(2*(n/k*k))) := by gcongr
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left (h₂.trans h₁) (by decide)

private theorem dlTendsto {V : Type} {G : SimpleGraph V} (h : ¬ dlColor G) :
    Tendsto (fun n : ℕ => (hG G n : ℝ) / n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨C,hc⟩ := exists_nat_gt b
  obtain ⟨k,hk,h₁⟩ := dlResilient h C
  filter_upwards [eventually_ge_atTop k] with n hn
  have hp := hk.trans_le hn
  obtain ⟨X,hx,_,he⟩ := h₁ n hn ∅ (dlEmpty G)
  have hh : C*n ≤ hG G n :=
    he.trans (dlHG G hp ((Set.ncard_coe_finset X).trans hx))
  refine hc.le.trans ((le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < n)).mpr ?_)
  exact_mod_cast hh

theorem Opn.erdos_111 :
    ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      Filter.Tendsto (fun n : ℕ => (hG G n : ℝ) / n) Filter.atTop Filter.atTop := by
  exact fun _ _ h => dlTendsto (dlUncolorable h)
