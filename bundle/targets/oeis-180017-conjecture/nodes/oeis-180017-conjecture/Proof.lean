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
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Difference of digit sums in base 3 and base 2 — imported from google-deepmind/formal-conjectures (FormalConjectures/OEIS/180017.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open OeisA180017

/- OEIS A180017. Independent formalization with OpenAI Codex (GPT-6).
See Spiegelhofer, Collisions of digit sums in bases 2 and 3, Sections 2.2 and 2.3,
https://arxiv.org/abs/2105.11173 . A prior Lean solution by MrSeizy is Left to Solve
PR 14336, https://lefttosolve.com/p/OeisA180017.conjecture . Its public description
suggests doubling the correction range by prescribing carries on fresh blocks.
We did not consult that proof source. The explicit complement blocks, integer
budgets, finite injections and doubled second moments below are derived here. -/

-- Elementary digit identities. dgComp complements all digits in a fixed-length word.
private def dgS (b x : ℕ) := (Nat.digits b x).sum

private theorem dgStep {b : ℕ} (hb : 1 < b) (x y : ℕ) (hx : x < b) :
    dgS b (x+b*y) = x + dgS b y := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · simp only [dgS,Nat.digits_add b hb x y hx h,List.sum_cons]
  push Not at h
  simp [h.1,h.2]

private theorem dgLow {b : ℕ} (hb : 1 < b) (n : ℕ) :
    dgS b n = n%b + dgS b (n/b) := by
  have h := dgStep hb (n%b) (n/b) (Nat.mod_lt n (by omega))
  rwa [Nat.mod_add_div] at h

private theorem dgCat {b k x : ℕ} (hb : 1 < b) (hx : x < b^k) (y : ℕ) :
    dgS b (x+b^k*y) = dgS b x + dgS b y := by
  induction k generalizing x with
  | zero =>
    have h : x=0 := by simp only [pow_zero] at hx;omega
    simp [h,dgS]
  | succ k ih =>
    rw [pow_succ'] at hx ⊢
    have hd : x/b < b^k := (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
      (by rwa [mul_comm])
    rw [show x+b*b^k*y = x%b+b*(x/b+b^k*y) by
      rw [Nat.mul_add,← add_assoc,Nat.mod_add_div,mul_assoc],
      dgStep hb _ _ (Nat.mod_lt x (by omega)),ih hd,← add_assoc,← dgLow hb x]

private theorem dgSplit {b : ℕ} (hb : 1 < b) (k x : ℕ) :
    dgS b x = dgS b (x%b^k) + dgS b (x/b^k) := by
  rw [← dgCat hb (Nat.mod_lt _ (by positivity : 0<b^k)),Nat.mod_add_div]

private theorem dgMax {b k x : ℕ} (hb : 1 < b) (hx : x < b^k) :
    dgS b x ≤ (b-1)*k := by
  induction k generalizing x with
  | zero =>
    have h : x=0 := by simp only [pow_zero] at hx;omega
    simp [h,dgS]
  | succ k ih =>
    rw [pow_succ] at hx
    have h := ih ((Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr hx)
    have hu := Nat.mod_lt x (by omega : 0 < b)
    rw [dgLow hb x,Nat.mul_succ]
    omega

private theorem dgComp {b k x : ℕ} (hb : 1 < b) (hx : x < b^k) :
    dgS b (b^k-1-x) + dgS b x = (b-1)*k := by
  induction k generalizing x with
  | zero =>
    have h : x=0 := by simp only [pow_zero] at hx;omega
    simp [h,dgS]
  | succ k ih =>
    rw [pow_succ] at hx ⊢
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr hx
    have hu := Nat.mod_lt x (by omega : 0 < b)
    have hh : b^k*b-1-x=(b-1-x%b) + b*(b^k-1-x/b) := by
      rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_comm b (b^k)]
      have := Nat.mod_add_div x b
      have := Nat.mul_le_mul_left b (show x/b+1≤b^k by omega)
      rw [Nat.mul_add,mul_one,mul_comm b (b^k)] at this
      omega
    rw [hh,dgStep hb _ _ (by omega),dgLow hb x,Nat.mul_succ]
    have := ih h
    omega

-- Two fresh blocks give either a zero shift or the next power-of-two correction.
private def dgPlan (N B C R : ℕ) : Prop :=
  ∃ u v : ℕ, N < u ∧ u < 2^B ∧ v < 3^C ∧
    ∀ d < R, ∃ s : ℕ, u+s < 2^B ∧ v+s < 3^C ∧
      dgS 3 (v+s)+dgS 2 u = dgS 3 v + dgS 2 (u+s) + d

private theorem dgPack {b x B y K : ℕ} (hx : x < b^B) (hy : b^B*(y+1) ≤ b^K) :
    x+b^B*y < b^K := by rw [Nat.mul_succ] at hy;omega

private theorem dgJoin {N B C R F G : ℕ} (hp : dgPlan N B C R) (x y : ℕ)
    (hX : 2^B*(x+3^C+1) ≤ 2^F) (hY : 3^C*(y+2^B+1) ≤ 3^G)
    (h : dgS 3 (y+2^B) + dgS 2 x = dgS 3 y + dgS 2 (x+3^C) + R) :
    dgPlan N F G (2*R) := by
  obtain ⟨u,v,hn,hu,hv,hp⟩ := hp
  have hX' : 2^B*(x+1) ≤ 2^F := le_trans (Nat.mul_le_mul_left _ (by omega)) hX
  have hY' : 3^C*(y+1) ≤ 3^G := le_trans (Nat.mul_le_mul_left _ (by omega)) hY
  refine ⟨u+2^B*x,v+3^C*y,by omega,dgPack hu hX',dgPack hv hY',?_⟩
  intro d hd
  by_cases hh : d<R
  · obtain ⟨s,hs,ht,he⟩ := hp d hh
    refine ⟨s,?_⟩
    rw [add_right_comm u,add_right_comm v]
    refine ⟨dgPack hs hX',dgPack ht hY',?_⟩
    rw [dgCat (by decide) ht,dgCat (by decide) hu,dgCat (by decide) hv,dgCat (by decide) hs]
    omega
  obtain ⟨s,hs,ht,he⟩ := hp (d-R) (by omega)
  refine ⟨s+2^B*3^C,?_⟩
  rw [show u+2^B*x+(s+2^B*3^C)=u+s+2^B*(x+3^C) by ring,
      show v+3^C*y+(s+2^B*3^C)=v+s+3^C*(y+2^B) by ring]
  refine ⟨dgPack hs hX,dgPack ht hY,?_⟩
  rw [dgCat (by decide) ht,dgCat (by decide) hu,dgCat (by decide) hv,dgCat (by decide) hs]
  omega

private theorem dgPow {b : ℕ} (hb : 1 < b) (t : ℕ) :
    dgS b (b^t) = 1 := by
  have he := dgCat hb (show 0<b^t by positivity) 1
  simp [dgS,Nat.digits_of_lt b 1 (by decide) hb] at he
  exact he

private theorem dgPad {b i t : ℕ} (hb : 1 < b) (hi : 0 < i) (h : i ≤ b^t) :
    dgS b (b^t-i)+dgS b (i-1) = (b-1)*t := by
  have hc := dgComp hb (show i-1<b^t by omega)
  rwa [show b^t-1-(i-1)=b^t-i by omega] at hc

private theorem dgCeil {b t k K : ℕ} (hb : 1 < b) (h : k+(t+1) ≤ K) :
    b^k*(b^t+1) ≤ b^K := by
  have ht : 0 < b^t := by positivity
  have h' : b^t+1 ≤ b^(t+1) := by rw [pow_succ]; nlinarith
  exact le_trans (Nat.mul_le_mul_left _ h')
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) h)

private theorem dgGrow {N T R : ℕ} (ht : 4 ≤ T) (hr : R ≤ T)
    (hp : dgPlan N (24*T) (12*T) R) :
    dgPlan N (24*(3*T+T/2)) (12*(3*T+T/2)) (2*R) := by
  let p := 3^(12*T)
  let q := 2^(24*T)
  have h₁ : p ≤ 2^(20*T) := by
    unfold p
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h₂ : q ≤ 3^(16*T) := by
    unfold q
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h₃ : 0<p := by unfold p; positivity
  have h₄ : 0<q := by unfold q; positivity
  have hx := dgMax (by decide : 1 < 2) (show p-1 < 2^(20*T) by omega)
  have hy := dgMax (by decide : 1 < 3) (show q-1 < 3^(16*T) by omega)
  let e := max (16*T) (10*T+1+dgS 3 (q-1)/2)
  let c := 2*e + dgS 2 (p-1) + R - dgS 3 (q-1)
  have he : 16*T ≤ e ∧ e ≤ 26*T+1 := by unfold e; omega
  have hc : 20*T ≤ c ∧ c ≤ 53*T ∧
      c + dgS 3 (q-1) = 2*e+dgS 2 (p-1)+R := by unfold c e; omega
  have hP := le_trans h₁ (Nat.pow_le_pow_right (by decide : 0 < 2) hc.1)
  have hQ := le_trans h₂ (Nat.pow_le_pow_right (by decide : 0 < 3) he.1)
  have hX : 2^c-p+3^(12*T) = 2^c := Nat.sub_add_cancel hP
  have hY : 3^e-q+2^(24*T) = 3^e := Nat.sub_add_cancel hQ
  apply dgJoin hp (2^c-p) (3^e-q)
  · rw [hX]; exact dgCeil (by decide) (by omega)
  · rw [hY]; exact dgCeil (by decide) (by omega)
  · rw [hX,hY,dgPow (by decide),dgPow (by decide)]
    have := dgPad (by decide) h₃ hP
    have := dgPad (by decide) h₄ hQ
    omega

-- The block budget grows at most by 7/2 per step and the squared correction range by 4.
private theorem dgAmplify {N T R : ℕ} (ht : 4 ≤ T) (hr : R ≤ T)
    (hp : dgPlan N (24*T) (12*T) R) (i : ℕ) :
    ∃ U V : ℕ, T ≤ U ∧ V ≤ U ∧
      (i+7)*U*R^2 ≤ 7*T*V^2 ∧ dgPlan N (24*U) (12*U) V := by
  induction i with
  | zero => exact ⟨T,R,le_rfl,hr,le_rfl,hp⟩
  | succ i ih =>
    obtain ⟨U,V,hU,hV,hq,hh⟩ := ih
    refine ⟨3*U+U/2,2*V,by omega,by omega,?_,dgGrow (by omega) hV hh⟩
    have h₁ : 2*(3*U+U/2) ≤ 7*U := by omega
    have h₂ : 7*(i+1+7) ≤ 8*(i+7) := by omega
    have h₃ : (i+1+7)*(3*U+U/2) ≤ 4*((i+7)*U) := by
      have h₄ := Nat.mul_le_mul_left (i+1+7) h₁
      have h₅ := Nat.mul_le_mul_right U h₂
      nlinarith
    exact le_trans (Nat.mul_le_mul_right _ h₃)
      (by nlinarith only [Nat.mul_le_mul_left 4 hq])

private theorem dgBuild (N Z : ℕ) :
    ∃ T R : ℕ, 4 ≤ T ∧ Z ≤ T ∧ R ≤ T ∧
      10000000*T < R^2 ∧ dgPlan N (24*T) (12*T) R := by
  let t := N+Z+4
  have ht : 4 ≤ t := by unfold t;omega
  have hx : N+1 < 2^(24*t) := by
    have := Nat.lt_two_pow_self (n:=24*t)
    have : N+1 ≤ 24*t := by unfold t;omega
    omega
  have h0 : dgPlan N (24*t) (12*t) 1 := by
    have hy : 0 < 3^(12*t) := by positivity
    exact ⟨N+1,0,by omega,hx,hy,by
      intro d hd
      rw [show d=0 by omega]
      exact ⟨0,hx,hy,by simp⟩⟩
  obtain ⟨T,R,hT,hR,hq,hp⟩ := dgAmplify ht (by omega) h0 (7*t*10000000)
  refine ⟨T,R,by omega,by unfold t at hT;omega,hR,?_,hp⟩
  by_contra! he
  have hh := Nat.mul_le_mul_left (7*t) he
  have hT' : 0 < T := by omega
  simp only [one_pow,mul_one] at hq
  nlinarith

-- Doubled centered digit counts have a linear second moment under complete blocks.
private def dgErr (b k x : ℕ) : ℤ := 2*(dgS b x:ℤ) - (b-1:ℤ)*k

private theorem dgPair (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), f i) = ∑ i ∈ Finset.range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,add_assoc]

private theorem dgTriple (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range (3*n), f i) =
      ∑ i ∈ Finset.range n, (f (3*i)+f (3*i+1)+f (3*i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ring

private theorem dgErrorStep (b k i x : ℕ) (hb : 1<b) (hx : x < b) :
    dgErr b (k+1) (b*i+x)=dgErr b k i + (2*x:ℤ) - (b-1) := by
  unfold dgErr
  rw [add_comm (b*i),dgStep hb _ _ hx]
  push_cast
  ring

private theorem dgSecond2 (k : ℕ) :
    (∑ i ∈ Finset.range (2^k), dgErr 2 k i ^2) ≤ 4*(k:ℤ)*(2:ℤ)^k := by
  induction k with
  | zero => simp [dgErr,dgS]
  | succ k ih =>
    have h (i : ℕ) : dgErr 2 (k+1) (2*i)^2 + dgErr 2 (k+1) (2*i+1)^2 =
        2*dgErr 2 k i ^2 + 2 := by
      rw [dgErrorStep 2 k i 1 (by decide) (by decide)]
      have hz := dgErrorStep 2 k i 0 (by decide) (by decide)
      simp only [Nat.add_zero] at hz
      rw [hz]
      push_cast
      ring
    rw [pow_succ',dgPair]
    simp_rw [h]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,pow_succ]
    push_cast
    linarith [show 0 < (2:ℤ)^k by positivity]

private theorem dgSecond3 (k : ℕ) :
    (∑ i ∈ Finset.range (3^k), dgErr 3 k i ^2) ≤ 4*(k:ℤ)*(3:ℤ)^k := by
  induction k with
  | zero => simp [dgErr,dgS]
  | succ k ih =>
    have h (i : ℕ) : dgErr 3 (k+1) (3*i)^2 + dgErr 3 (k+1) (3*i+1)^2 +
        dgErr 3 (k+1) (3*i+2)^2 = 3*dgErr 3 k i ^2 + 8 := by
      rw [dgErrorStep 3 k i 1 (by decide) (by decide),
        dgErrorStep 3 k i 2 (by decide) (by decide)]
      have hz := dgErrorStep 3 k i 0 (by decide) (by decide)
      simp only [Nat.add_zero] at hz
      rw [hz]
      push_cast
      ring
    rw [pow_succ',dgTriple]
    simp_rw [h]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,pow_succ]
    push_cast
    linarith [show 0 < (3:ℤ)^k by positivity]

-- Use two finite injections to bound the multiplicities of low and high blocks separately.
private theorem dgCount {M K H : ℕ} (f g : ℕ → ℕ)
    (hf : ∀ i < H, f i < M) (hg : ∀ i < H, g i < K)
    (hi : ∀ i j, f i = f j → g i = g j → i = j)
    (e : ℕ → ℤ) :
    (∑ j ∈ Finset.range H, (e (f j))^2) ≤ K * (∑ k ∈ Finset.range M, e k ^ 2) := by
  let p := fun i => (f i,g i)
  have h : Function.Injective p := by
    intro i j h
    exact hi i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hsub : (Finset.range H).image p ⊆ Finset.range M ×ˢ Finset.range K := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hx := Finset.mem_range.mp hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hf _ hx),Finset.mem_range.mpr (hg _ hx)⟩
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ × ℕ => (e z.1)^2)
    hsub (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image h.injOn,Finset.sum_product] at ht
  simpa only [p,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] using ht

private theorem dgCountLow {L H p : ℕ} (x : ℕ)
    (hl : 0 < L) (hd : L ∣ H) (hc : Nat.Coprime L p)
    (e : ℕ → ℤ) :
    (∑ j ∈ Finset.range H, (e ((x+p*j)%L))^2) ≤
      (H/L:ℕ) * (∑ i ∈ Finset.range L, e i ^2) := by
  refine dgCount (fun j => (x+p*j)%L) (fun j => j/L) (fun _ _ => Nat.mod_lt _ hl) ?_ ?_ e
  · intro i hi
    rw [Nat.div_lt_iff_lt_mul hl,Nat.div_mul_cancel hd]
    exact hi
  intro i j h₁ h₂
  have h : i%L=j%L := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' x h₁)
  calc
    i = i%L+L*(i/L) := (Nat.mod_add_div i L).symm
    _ = j := by rw [h,h₂,Nat.mod_add_div]

private theorem dgCountHigh {L H p Z x : ℕ}
    (hl : 0 < L) (hp : 0 < p) (hx : x < p) (hz : p*H = Z*L)
    (e : ℕ → ℤ) :
    (∑ j ∈ Finset.range H, (e ((x+p*j)/L))^2) ≤
      (L/p+1:ℕ) * (∑ i ∈ Finset.range Z, e i ^2) := by
  refine dgCount (fun j => (x+p*j)/L) (fun j => ((x+p*j)%L)/p) ?_ ?_ ?_ e
  · intro i hi
    rw [Nat.div_lt_iff_lt_mul hl,← hz]
    have h := Nat.mul_le_mul_left p hi
    rw [Nat.mul_succ] at h
    omega
  · exact fun i _ => Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt _ hl).le)
  intro i j h₁ h₂
  have ht : (x+p*i)%L = (x+p*j)%L := by
    have hm : (x+p*i)%L ≡ (x+p*j)%L [MOD p] := by
      apply Nat.ModEq.add_right_cancel' (L*((x+p*i)/L))
      conv => rhs; arg 2; rw [h₁]
      rw [Nat.mod_add_div,Nat.mod_add_div]
      simp [Nat.ModEq,Nat.add_mul_mod_self_left]
    calc
      _ = (x+p*i)%L%p+p*((x+p*i)%L/p) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [show (x+p*i)%L%p=(x+p*j)%L%p from hm,h₂,Nat.mod_add_div]
  have h : x+p*i=x+p*j := by
    calc
      _ = (x+p*i)%L+L*((x+p*i)/L) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [ht,h₁,Nat.mod_add_div]
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)

-- The second moment estimate transfers to a progression without an independence assumption.
private theorem dgWidth {L H p Z M : ℕ} (hp : 0 < p) (hle : p ≤ L)
    (hz : p*H = Z*L) (hm : M ≤ 3*Z) :
    (L/p+1)*M ≤ 6*H := by
  have h : (L/p+1)*p ≤ 2*L := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self L p
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (L/p+1)*p*M := by ring
    _ ≤ (2*L)*(3*Z) := Nat.mul_le_mul h hm
    _ = 6*(Z*L) := by ring
    _ = _ := by rw [← hz];ring

private def dgCost (b l k x : ℕ) : ℤ :=
  dgErr b l (x % b^l)^2 + dgErr b k (x / b^l)^2

private theorem dgBound {b l k p H x Z : ℕ} (hb : 1 < b) (hp : 0 < p) (hx : x < p)
    (hc : Nat.Coprime (b^l) p) (hd : b^l ∣ H)
    (hle : p ≤ b^l) (hz : p*H=Z*b^l) (hg : Z ≤ b^k) (hm : b^k ≤ 3*Z)
    (hv : ∀ j : ℕ, (∑ i ∈ Finset.range (b^j), dgErr b j i ^ 2) ≤ 4*(j:ℤ)*(b:ℤ)^j) :
    (∑ i ∈ Finset.range H, dgCost b l k (x+p*i)) ≤ (4*(l:ℤ)+24*k)*H := by
  have hl : 0 < b^l := by positivity
  have he := dgCountLow x hl hd hc (dgErr b l)
  have hu := dgCountHigh hl hp hx hz (dgErr b k)
  have hh : (∑ i ∈ Finset.range Z, dgErr b k i ^2) ≤ 4*(k:ℤ)*(b:ℤ)^k :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hg)
      (fun _ _ _ => sq_nonneg _)) (hv k)
  unfold dgCost
  rw [Finset.sum_add_distrib,add_mul]
  apply add_le_add
  · refine le_trans he ?_
    refine le_trans (mul_le_mul_of_nonneg_left (hv l) (by positivity)) ?_
    have hl' : ((H/b^l:ℕ):ℤ)*(b:ℤ)^l = H := by exact_mod_cast Nat.div_mul_cancel hd
    rw [mul_left_comm,hl']
  · refine le_trans hu ?_
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
    have hw : ((b^l/p+1:ℕ):ℤ)*(b:ℤ)^k ≤ 6*(H:ℤ) := by
      exact_mod_cast dgWidth hp hle hz hm
    rw [mul_left_comm]
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*(k:ℤ) by positivity)]

private theorem dgEstimate (b l k x : ℕ) (hb : 1 < b) :
    2*(dgS b x:ℤ) - (b-1:ℤ)*(l+k) =
      dgErr b l (x%b^l) + dgErr b k (x/b^l) := by
  unfold dgErr
  rw [dgSplit hb l x]
  push_cast
  ring

-- Control the digit lengths by integer powers. A one-place change in base three costs at most two binary places.
private def dgLen (b m : ℕ) : ℕ := Nat.log b m + 1
private def dgA (T : ℕ) := 2^(1944*T)
private def dgB (T e : ℕ) := 3^(e+960*T)

private theorem dgLength {b m : ℕ} (hb : 1 < b) (hm : 0 < m) :
    m ≤ b^(dgLen b m) ∧ b^(dgLen b m) ≤ b*m := by
  unfold dgLen
  exact ⟨(Nat.lt_pow_succ_log_self hb m).le,
    by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hm.ne')⟩

private theorem dgLower {b l r m : ℕ} (hb : 1 < b) (hl : b^l ≤ m) (hr : m < b^r) :
    l < dgLen b m ∧ dgLen b m ≤ r := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hl
  unfold dgLen
  exact ⟨Nat.lt_succ_of_le (Nat.le_log_of_pow_le hb hl),
    Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hm.ne' hr)⟩

private theorem dgQLen {T : ℕ} (ht : 0 < T) :
    972*T < dgLen 3 (dgA T) ∧ dgLen 3 (dgA T) ≤ 1296*T := by
  apply dgLower (by decide)
  · unfold dgA
    rw [show 1944*T = 2*(972*T) by ring,pow_mul 2 2]
    exact Nat.pow_le_pow_left (by decide) _
  · unfold dgA
    rw [show 1944*T=3*(648*T) by ring,show 1296*T=2*(648*T) by ring,pow_mul 2 3,pow_mul 3 2]
    exact Nat.pow_lt_pow_left (by decide) (by omega)

private theorem dgSmall {T : ℕ} (ht : 0 < T) :
    dgLen 2 (dgB T (12*T)) ≤ 1620*T := by
  have h : dgB T (12*T) < 2^(1620*T) := by
    unfold dgB
    rw [show 12*T+960*T=3*(324*T) by ring,show 1620*T=5*(324*T) by ring,pow_mul 3 3,pow_mul 2 5]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  refine Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow ?_ h)
  unfold dgB
  positivity

private theorem dgLarge (T : ℕ) :
    2880*T < dgLen 2 (dgB T (960*T)) := by
  unfold dgB dgLen
  apply Nat.lt_succ_of_le
  apply Nat.le_log_of_pow_le (by decide)
  rw [show 2880*T=3*(960*T) by ring,show 960*T+960*T=2*(960*T) by ring,pow_mul 2 3,pow_mul 3 2]
  exact Nat.pow_le_pow_left (by decide) _

private theorem dgJump (T e : ℕ) :
    dgLen 2 (dgB T (e+1)) ≤ dgLen 2 (dgB T e)+2 := by
  have h : dgB T (e+1) < 2^(dgLen 2 (dgB T e)+2) := by
    have h₀ : dgB T (e+1) = dgB T e * 3 := by
      unfold dgB
      rw [add_right_comm e,pow_succ]
    have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (dgB T e)
    rw [h₀,pow_add]
    unfold dgLen
    norm_num
    omega
  refine Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow ?_ h)
  unfold dgB
  positivity

private theorem dgCross {T : ℕ} {Y : ℤ} (ht : 0 < T)
    (hlo : 1620*T < Y) (hhi : Y ≤ 2880*T) :
    ∃ e : ℕ, 12*T ≤ e ∧ e ≤ 960*T ∧
      Y ≤ dgLen 2 (dgB T e) ∧ (dgLen 2 (dgB T e):ℤ) ≤ Y+1 := by
  have he : ∃ e : ℕ, 12*T ≤ e ∧ Y ≤ dgLen 2 (dgB T e) :=
    ⟨960*T,by omega,by have := dgLarge T;omega⟩
  let e := Nat.find he
  have hs : 12*T ≤ e ∧ Y ≤ dgLen 2 (dgB T e) := Nat.find_spec he
  have hlt : 12*T < e := by
    have hh := dgSmall ht
    by_contra! hn
    rw [show e=12*T by omega] at hs
    omega
  refine ⟨e,hs.1,Nat.find_min' he (show 12*T ≤ 960*T ∧ Y ≤ dgLen 2 (dgB T (960*T))
    from ⟨by omega,by have := dgLarge T;omega⟩),hs.2,?_⟩
  have hh := Nat.find_min he (m:=e-1) (show e-1 < e by omega)
  have hj := dgJump T (e-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ e)] at hj
  omega

-- Choose the progression and one index with a small sum of four squared errors.
private def dgH (T : ℕ) : ℕ := 2^(1920*T)*3^(960*T)

private theorem dgMean {H : ℕ} (hp : 0 < H) (f : ℕ → ℤ) (M : ℤ)
    (h : (∑ i ∈ Finset.range H, f i) ≤ M*H) :
    ∃ i < H, f i ≤ M := by
  by_contra! he
  have hh : (∑ _ ∈ Finset.range H, M) < ∑ i ∈ Finset.range H, f i :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.ne')
      (fun i hi => he i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm] at hh
  omega

private theorem dgBound2 {T e x : ℕ} (he : e ≤ 960*T) (hx : x < 3^e) :
    (∑ j ∈ Finset.range (dgH T),
      dgCost 2 (1920*T) (dgLen 2 (dgB T e)) (x+3^e*j)) ≤
    (4*(1920*T:ℤ)+24*dgLen 2 (dgB T e))*(dgH T:ℤ) := by
  have hp : 0 < 3^e := by positivity
  have hc := ((by decide : Nat.Coprime 2 3).pow_left (1920*T)).pow_right e
  have hd : 2^(1920*T) ∣ dgH T := dvd_mul_right _ _
  have h₁ : 3^e ≤ 2^(1920*T) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) he
    rw [show 1920*T = 2*(960*T) by ring,pow_mul 2 2]
    exact le_trans h (Nat.pow_le_pow_left (by decide) _)
  have hz : 3^e*dgH T = dgB T e*2^(1920*T) := by
    unfold dgH dgB
    rw [pow_add]
    ring
  have hh := dgLength (by decide : 1<2) (show 0<dgB T e by unfold dgB;positivity)
  have hm : 2^dgLen 2 (dgB T e) ≤ 3*dgB T e := by omega
  have h := dgBound (by decide) hp hx hc hd h₁ hz hh.1 hm dgSecond2
  push_cast at h
  exact h

private theorem dgBound3 {T y : ℕ} (hy : y < 2^(24*T)) :
    (∑ j ∈ Finset.range (dgH T),
      dgCost 3 (960*T) (dgLen 3 (dgA T)) (y+2^(24*T)*j)) ≤
    (4*(960*T:ℤ)+24*dgLen 3 (dgA T))*(dgH T:ℤ) := by
  have hp : 0 < 2^(24*T) := by positivity
  have hc := ((by decide : Nat.Coprime 3 2).pow_left (960*T)).pow_right (24*T)
  have hd : 3^(960*T) ∣ dgH T := dvd_mul_left _ _
  have h₁ : 2^(24*T) ≤ 3^(960*T) :=
    le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hz : 2^(24*T)*dgH T = dgA T*3^(960*T) := by
    unfold dgH dgA
    rw [← mul_assoc,← pow_add,show 24*T+1920*T = 1944*T by omega]
  have hh := dgLength (by decide : 1<3) (show 0<dgA T by unfold dgA;positivity)
  have h := dgBound (by decide) hp hy hc hd h₁ hz hh.1 hh.2 dgSecond3
  push_cast at h
  exact h

private theorem dgPick {T e x y : ℕ} (ht : 4 ≤ T) (he : e ≤ 960*T)
    (hx : x < 3^e) (hy : y < 2^(24*T)) (hB : dgLen 2 (dgB T e) ≤ 2880*T+1) :
    ∃ j < dgH T, dgCost 2 (1920*T) (dgLen 2 (dgB T e)) (x+3^e*j) +
      dgCost 3 (960*T) (dgLen 3 (dgA T)) (y+2^(24*T)*j) ≤ 200000*(T:ℤ) := by
  apply dgMean (by unfold dgH;positivity)
  rw [Finset.sum_add_distrib]
  refine le_trans (add_le_add (dgBound2 he hx) (dgBound3 hy)) ?_
  rw [← add_mul]
  have h := dgQLen (show 0 < T by omega)
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

private theorem dgCenter {T R u v : ℕ} {z : ℤ}
    (ht : 4 ≤ T) (hz : z.natAbs ≤ T) (hr : R ≤ T)
    (hu : u < 2^(24*T)) (hv : v < 3^(12*T)) :
    ∃ e : ℕ, 12*T ≤ e ∧ e ≤ 960*T ∧ dgLen 2 (dgB T e) ≤ 2880*T+1 ∧
      let Y := 2*((dgS 3 v : ℤ)-dgS 2 u+dgLen 3 (dgA T)-z)+R
      Y ≤ dgLen 2 (dgB T e) ∧ (dgLen 2 (dgB T e):ℤ) ≤ Y+1 := by
  have h₁ := dgMax (by decide) hu
  have h₂ := dgMax (by decide) hv
  have h₃ := dgQLen (show 0<T by omega)
  let Y := 2*((dgS 3 v : ℤ)-dgS 2 u+dgLen 3 (dgA T)-z)+R
  have h₄ : 1620*T < Y := by unfold Y;omega
  have h₅ : Y ≤ 2880*T := by unfold Y;omega
  obtain ⟨e,hl,he,hy,hy'⟩ := dgCross (by omega) h₄ h₅
  exact ⟨e,hl,he,by omega,hy,hy'⟩

-- Resolve the difference to within the previously prepared correction range.
private theorem dgFour {u v w x T R : ℤ}
    (hc : u^2+v^2+(w^2+x^2) ≤ 200000*T)
    (hr : 10000000*T < R^2) (hp : 0 ≤ R) :
    -R ≤ 2*(w+x-(u+v)) ∧ 2*(w+x-(u+v)) ≤ R := by
  have he : (w+x-(u+v))^2 ≤ 4*(u^2+v^2+(w^2+x^2)) := by
    nlinarith only [sq_nonneg (u-v),sq_nonneg (w-x),sq_nonneg (u+v+w+x)]
  have ht : 0 ≤ T := by nlinarith [sq_nonneg u,sq_nonneg v,sq_nonneg w,sq_nonneg x]
  have hh : (2*(w+x-(u+v)))^2 < R^2 := by linarith
  constructor
  · by_contra! h
    nlinarith only [hh,h,hp]
  · by_contra! h
    nlinarith only [hh,h,hp]

private theorem dgInterval {u v T R P Q x y : ℕ} {z : ℤ}
    (ht : 4 ≤ T) (hr : 10000000*T < R^2)
    (h : let Y := 2*((dgS 3 v:ℤ)-dgS 2 u+Q-z)+R
         Y ≤ P ∧ (P:ℤ) ≤ Y+1)
    (hc : dgCost 2 (1920*T) P x + dgCost 3 (960*T) Q y ≤ 200000*(T:ℤ)) :
    ∃ d < R, ((dgS 3 v:ℤ)-dgS 2 u)+(dgS 3 y:ℤ)-dgS 2 x+d = z := by
  have hh := dgFour (u:=dgErr 2 (1920*T) (x%2^(1920*T)))
    (v:=dgErr 2 P (x/2^(1920*T))) (w:=dgErr 3 (960*T) (y%3^(960*T)))
    (x:=dgErr 3 Q (y/3^(960*T))) hc (R:=R) (by exact_mod_cast hr) (by positivity)
  rw [← dgEstimate 3 _ _ _ (by decide),← dgEstimate 2 _ _ _ (by decide)] at hh
  have hR : 3 ≤ R := by nlinarith
  dsimp only at h
  norm_num at hh
  let D := z-(((dgS 3 v:ℤ)-dgS 2 u)+(dgS 3 y:ℤ)-dgS 2 x)
  have hd : 0 ≤ D ∧ D < R := by unfold D;omega
  exact ⟨D.toNat,by omega,by unfold D at *;omega⟩

-- Synchronize the two low blocks, make one correction and retain the strict lower bound.
private theorem dgCombine {u v B e : ℕ} (hu : u < 2^B) (hv : v < 3^e) :
    ∃ x < 3^e, ∃ y < 2^B, u+2^B*x=v+3^e*y := by
  have h₂ : 0 < 2^B := by positivity
  have h₃ : 0 < 3^e := by positivity
  have h := ((by decide : Nat.Coprime 2 3).pow_left B).pow_right e
  let r := Nat.chineseRemainder h u v
  have hr : r.val < 2^B*3^e := Nat.chineseRemainder_lt_mul h u v h₂.ne' h₃.ne'
  have hr₂ : r.val % 2^B = u := Eq.trans r.prop.1 (Nat.mod_eq_of_lt hu)
  have hr₃ : r.val % 3^e = v := Eq.trans r.prop.2 (Nat.mod_eq_of_lt hv)
  refine ⟨r.val/2^B,(Nat.div_lt_iff_lt_mul h₂).mpr (by rwa [mul_comm]),r.val/3^e,
    (Nat.div_lt_iff_lt_mul h₃).mpr hr,?_⟩
  calc
    _ = r.val := by simpa only [hr₂] using Nat.mod_add_div r.val (2^B)
    _ = _ := by simpa only [hr₃] using (Nat.mod_add_div r.val (3^e)).symm

private theorem dgFinish {N u v B e x y d s : ℕ} {z : ℤ}
    (hN : N<u) (he : u+2^B*x = v+3^e*y)
    (hu : u+s < 2^B) (hv : v+s < 3^e)
    (hs : dgS 3 (v+s)+dgS 2 u = dgS 3 v + dgS 2 (u+s) + d)
    (hz : ((dgS 3 v:ℤ)-dgS 2 u)+(dgS 3 y:ℤ)-dgS 2 x+d = z) :
    ∃ n > N, a n = z := by
  let n := u+2^B*x+s
  have hx : dgS 2 n = dgS 2 (u+s) + dgS 2 x := by
    unfold n
    rw [add_right_comm,dgCat (by decide) hu]
  have hy : dgS 3 n = dgS 3 (v+s) + dgS 3 y := by
    unfold n
    rw [he,add_right_comm,dgCat (by decide) hv]
  refine ⟨n,by unfold n;omega,?_⟩
  change (dgS 3 n : ℤ) - dgS 2 n = z
  omega

private theorem dgFar (z : ℤ) (N : ℕ) : ∃ n > N, a n = z := by
  obtain ⟨T,R,ht,hz,hR,hr,u,v,hN,hu,hv,hp⟩ := dgBuild N z.natAbs
  obtain ⟨e,hl,he,hB,hc⟩ := dgCenter ht hz hR hu hv
  have hmv := Nat.pow_le_pow_right (by decide : 0 < 3) hl
  obtain ⟨x,hx,y,hy,hxy⟩ := dgCombine hu (lt_of_lt_of_le hv hmv)
  obtain ⟨j,-,hj⟩ := dgPick ht he hx hy hB
  obtain ⟨d,hd,hd'⟩ := dgInterval ht hr hc hj
  obtain ⟨s,hs,ht',huv⟩ := hp d hd
  have heq : u+2^(24*T)*(x+3^e*j)=v+3^e*(y+2^(24*T)*j) := by
    rw [Nat.mul_add,Nat.mul_add,← Nat.add_assoc,← Nat.add_assoc,hxy,
      mul_left_comm (2^(24*T))]
  exact dgFinish hN heq hs (lt_of_lt_of_le ht' hmv) huv hd'

theorem Opn.conjecture (z : ℤ) :
    Set.Infinite {n : ℕ | a n = z} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n,hn,ha⟩ := dgFar z N
  exact ⟨n,ha,hn⟩
