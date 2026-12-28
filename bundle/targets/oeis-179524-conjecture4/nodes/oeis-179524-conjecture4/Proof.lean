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
import Defs.Local

/-! Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ — imported from google-deepmind/formal-conjectures (FormalConjectures/OEIS/179524.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open OeisA179524

/- Zhi-Wei Sun, OEIS A179524. Independent proof with OpenAI Codex (GPT-6).
Prior Lean result by TaifengYi, Left to Solve PR 2401, https://lefttosolve.com/p/OeisA179524.conjecture4 .
We used the public description for context and did not consult that implementation.
Our finite WZ step is based on the second transformed pair on p. 5 of Guo and Zudilin,
Ramanujan-type formulae for 1/π, q-analogues, https://arxiv.org/abs/1802.04616 .
The mixed Gaussian deformation below also treats the even orders directly. -/

-- The boundary term for the weight 2x-r+1 is (r+1) times the shifted binomial square.
private theorem coHockey (n r : ℕ) :
    (∑ x ∈ Finset.range n, (x.choose r : ℤ)) = n.choose (r+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

private theorem coPoint (x r : ℕ) :
    (2*(x : ℤ)-r+1)*(x.choose r : ℤ)^2 =
      ((r : ℤ)+1)*((x+1).choose (r+1) : ℤ)^2 -
      ((r : ℤ)+1)*(x.choose (r+1) : ℤ)^2 := by
  rw [Nat.choose_succ_succ]
  push_cast
  by_cases h : r ≤ x
  · have hv := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq x r)
    push_cast [h] at hv
    linear_combination -2 * (x.choose r : ℤ) * hv
  · simp [Nat.choose_eq_zero_of_lt (show x < r from by omega)]

private theorem coTail (n r : ℕ) :
    (n : ℤ) ∣ ∑ x ∈ Finset.range n, (2*(x : ℤ)-r+1)*(x.choose r : ℤ)^2 := by
  simp_rw [coPoint]
  rw [Finset.sum_range_sub (fun x : ℕ => ((r : ℤ)+1)*(x.choose (r+1) : ℤ)^2)]
  cases n with
  | zero => simp
  | succ n =>
    refine ⟨(n.choose r : ℤ)*((n+1).choose (r+1) : ℤ), ?_⟩
    have hv := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n r)
    push_cast at hv
    simp only [Nat.choose_zero_succ, Nat.cast_zero, Nat.cast_succ]
    linear_combination -((n+1).choose (r+1) : ℤ)*hv

private theorem coSquare (x r n : ℕ) (hx : x < n) :
    (x.choose r : ℤ)^2 =
      ∑ s ∈ Finset.range n, (x.choose s : ℤ)*s.choose r*r.choose (s-r) := by
  suffices h : (x.choose r)^2 =
      ∑ s ∈ Finset.range n, x.choose s*s.choose r*r.choose (s-r) by exact_mod_cast h
  by_cases hr : r ≤ x
  · have hv := Nat.add_choose_eq (x-r) r r
    rw [Nat.sub_add_cancel hr, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    simp only at hv
    have hv' : x.choose r = ∑ t ∈ Finset.range (r+1), (x-r).choose t * r.choose t := by
      rw [hv]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Nat.choose_symm (show t ≤ r from Nat.le_of_lt_succ (Finset.mem_range.mp ht))]
    rw [sq, show x.choose r * x.choose r =
        x.choose r * (∑ t ∈ Finset.range (r+1), (x-r).choose t * r.choose t) from
        congrArg (x.choose r * ·) hv', Finset.mul_sum]
    have hzero (s : ℕ) (hs : n ≤ s) : x.choose s*s.choose r*r.choose (s-r) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (hx.trans_le hs), zero_mul, zero_mul]
    let f := fun s : ℕ => x.choose s*s.choose r*r.choose (s-r)
    have extend : ∑ s ∈ Finset.range n, f s = ∑ s ∈ Finset.range (r+(r+1)), f s := by
      by_cases h : n ≤ r+(r+1)
      · apply Finset.sum_subset (Finset.range_mono h)
        intro s _ hs
        exact hzero s (Nat.ge_of_not_lt fun l => hs (Finset.mem_range.mpr l))
      · symm
        apply Finset.sum_subset (Finset.range_mono (le_of_not_ge h))
        intro s _ hs
        simp only [Finset.mem_range] at hs
        dsimp [f]
        rw [Nat.choose_eq_zero_of_lt (show r < s-r from by omega), mul_zero]
    change _ = ∑ s ∈ Finset.range n, f s
    rw [extend, Finset.sum_range_add f r (r+1)]
    have h0 : ∑ s ∈ Finset.range r, f s = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs)]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [f]
    rw [Nat.choose_mul (show r ≤ r+t by omega), Nat.add_sub_cancel_left, mul_assoc]
  · rw [Nat.choose_eq_zero_of_lt (by omega : x < r), show (0:ℕ)^2=0 by decide]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases lt_or_ge s r with h | h
    · rw [Nat.choose_eq_zero_of_lt h, mul_zero, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega : x < s), zero_mul, zero_mul]

private def coC (k : ℕ) : ℤ := (-4)^k*((2*k).choose k : ℤ)^2

private def coM (s k : ℕ) : ℤ :=
    (20 * (k : ℤ)+7) * coC k * s.choose (2*k) * (2*k).choose (s-2*k)

private theorem coSplit (x n : ℕ) (hx : x < n) :
    a x = ∑ k ∈ Finset.range n, coC k * (x.choose (2*k) : ℤ)^2 := by
  unfold a
  rw [Finset.sum_subset (Finset.range_mono (show x+1 ≤ n from hx)) (by
    intro k _ hk
    simp only [Finset.mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : x < k)])]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hv := congrArg (Nat.cast : ℕ → ℤ)
    (Nat.choose_mul (n:=x) (show k ≤ 2*k by omega))
  rw [show 2*k-k = k by omega] at hv
  push_cast at hv
  unfold coC
  calc
    _ = (-4:ℤ)^k * ((x.choose k : ℤ)*(x-k).choose k)^2 := by ring
    _ = _ := by rw [← hv];ring

private theorem coResidual (k n : ℕ) :
    (∑ x ∈ Finset.range n, (20 * (x:ℤ) + 17) * (coC k * (x.choose (2*k):ℤ)^2)) =
      10 * coC k * (∑ x ∈ Finset.range n, (2*(x : ℤ)- (↑(2*k : ℕ):ℤ)+1)*(x.choose (2*k) : ℤ)^2) +
      ∑ s ∈ Finset.range n, (n.choose (s+1) : ℤ) * coM s k := by
  simp_rw [← coHockey, Finset.sum_mul]
  rw [Finset.sum_comm,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := coSquare x (2*k) n (Finset.mem_range.mp hx)
  rw [h]
  simp only [Finset.mul_sum, coM]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  push_cast
  ring

private theorem coReduce (h : ∀ s : ℕ, ((s : ℤ)+1) ∣ ∑ k ∈ Finset.range (s+1), coM s k)
    (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ x ∈ Finset.range n, (20*(x : ℤ)+17) * a x := by
  have h1 : (∑ x ∈ Finset.range n, (20*(x : ℤ)+17)*a x) =
      ∑ x ∈ Finset.range n, ∑ k ∈ Finset.range n, (20*(x : ℤ)+17)*(coC k * (x.choose (2*k):ℤ)^2) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [coSplit x n (Finset.mem_range.mp hx), Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  simp_rw [coResidual]
  rw [Finset.sum_add_distrib]
  apply dvd_add
  · apply Finset.dvd_sum
    intro k _
    exact dvd_mul_of_dvd_right (coTail n (2*k)) _
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro s hs
  rw [← Finset.mul_sum]
  have h0 : s+1 ≤ n := Finset.mem_range.mp hs
  rw [← Finset.sum_subset (Finset.range_mono h0) (f:=fun k => coM s k) (by
    intro k _ hk
    simp only [Finset.mem_range] at hk
    simp [coM, Nat.choose_eq_zero_of_lt (by omega : s < 2*k)])]
  obtain ⟨u, hu⟩ := h s
  rw [hu, ← mul_assoc]
  cases n with
  | zero => omega
  | succ n =>
    have hv := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n s)
    push_cast at hv
    rw [← hv]
    push_cast
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

-- Gaussian binomials by Pascal recurrence. A single carry forces a zero.
private def coQ {R : Type} [CommRing R] (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => coQ q n k + q^(k+1)*coQ q n (k+1)

private theorem coQone (n k : ℕ) : coQ (1:ℤ) n k = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [coQ]
  | succ n ih =>
    cases k with
    | zero => simp [coQ]
    | succ k => simp [coQ, Nat.choose_succ_succ, ih]

private theorem coQmap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R)
    (n k : ℕ) : f (coQ q n k) = coQ (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [coQ]
  | succ n ih =>
    cases k with
    | zero => simp [coQ]
    | succ k => simp [coQ, ih]

private theorem coQzero (q : ℂ) {n k : ℕ} (h : n < k) : coQ q n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [coQ, ih (by omega : n < k), ih (by omega : n < k+1)]
      ring

private theorem coQleft (q : ℂ) (n k : ℕ) :
    (1-q^(k+1))*coQ q (n+1) (k+1) = (1-q^(n+1))*coQ q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [coQ]
    | succ k => simp [coQ]
  | succ n ih =>
    rw [coQ]
    cases k with
    | zero =>
      have hw := ih 0
      simp only [coQ] at hw ⊢
      linear_combination q*hw
    | succ k =>
      have h0 := ih k
      have h1 := ih (k+1)
      rw [coQ] at h0 ⊢
      linear_combination q*h0 + q^(k+1+1)*h1

private theorem coQdown (q : ℂ) (n k : ℕ) :
    q^k*(1-q^(n+1))*coQ q n k = (q^k-q^(n+1))*coQ q (n+1) k := by
  cases k with
  | zero => simp [coQ]
  | succ k =>
    have h := coQleft q n k
    rw [coQ] at h ⊢
    linear_combination h

private theorem coQright (q : ℂ) (n k : ℕ) :
    q^(k+1)*(1-q^(k+1))*coQ q n (k+1) = (q^(k+1)-q^(n+1))*coQ q n k := by
  have h := coQleft q n k
  rw [coQ] at h
  linear_combination h

private theorem coQvanish {d : ℕ} {q : ℂ} (hd : 0 < d) (hq : IsPrimitiveRoot q d)
    (n k b i : ℕ) (hn : q^n = q^b) (hk : q^k = q^i)
    (hbi : b < i) (hi : i < d) : coQ q n k = 0 := by
  have hnq := hq.ne_zero hd.ne'
  induction i generalizing k with
  | zero => omega
  | succ i ih =>
    have hiq : 1-q^(i+1) ≠ 0 := sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) hi).symm
    cases k with
    | zero =>
      rw [pow_zero] at hk
      exact (hiq (sub_eq_zero.mpr hk)).elim
    | succ k =>
      have h := coQright q n k
      rw [hk, pow_succ q n, hn] at h
      have hz : (q^(i+1)-q^b*q)*coQ q n k = 0 := by
        rcases lt_or_eq_of_le (show b ≤ i by omega) with hb | hb
        · have hv : q^k = q^i := mul_right_cancel₀ hnq (by simpa only [pow_succ] using hk)
          rw [ih k hv hb (by omega), mul_zero]
        · rw [hb, pow_succ, sub_self, zero_mul]
      exact (mul_eq_zero.mp (h.trans hz)).resolve_left
        (mul_ne_zero (pow_ne_zero _ hnq) hiq)

-- The deformation uses bases q, q^2 and q^4. A roots-of-unity average gives integrality.
private def coE {R : Type} [CommRing R] (q : R) (s k : ℕ) : R :=
  2 * ((-1)^k * q^(2*k^2) *
    (∏ i ∈ Finset.range k, (1+q^(2*i+1))^2) *
    coQ (q^2) (2*k) k * coQ (q^4) (2*k-1) k *
    coQ q s (2*k) * coQ q (2*k) (s-2*k)) *
      ((1+q^(4*k))*(∑ i ∈ Finset.range (8*k+3), q^i) +
        q^(4*k+1)*(∑ i ∈ Finset.range (4*k+1), q^i))

private theorem coEmap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R)
    (s k : ℕ) : f (coE q s k) = coE (f q) s k := by
  simp only [coE, map_mul, map_ofNat, map_neg, map_one, map_pow, map_prod, map_sum, map_add, coQmap]

private theorem coHalf (k : ℕ) (hk : 0 < k) :
    (2*k).choose k = 2 * (2*k-1).choose k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [show 2*l.succ = (2*l+1)+1 by omega, Nat.choose_succ_succ]
  have h : (2*l+1).choose l.succ = (2*l+1).choose l := by
    convert Nat.choose_symm (show l ≤ 2*l+1 by omega) using 2; omega
  rw [Nat.add_sub_cancel, h, two_mul ((2*l+1).choose l)]

private theorem coEone (s k : ℕ) (hs : 0 < s) : coE (1:ℤ) s k = coM s k := by
  by_cases h : k = 0
  · subst k
    simp [coM, coE, coQone, Nat.choose_eq_zero_of_lt hs]
  have hh := congrArg (Nat.cast : ℕ → ℤ) (coHalf k (Nat.pos_of_ne_zero h))
  push_cast at hh
  simp only [coM, coE, coC, one_pow, coQone, Finset.sum_const, Finset.prod_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [hh, show (-4:ℤ)=(-1)*4 by decide, mul_pow]
  ring

private theorem coAverage (P : Polynomial ℤ) (n : ℕ) (q : ℂ) (hq : q^n = 1) :
    ∃ z : ℤ, (∑ i ∈ Finset.range n, Polynomial.eval₂ (Int.castRingHom ℂ) (q^i) P) =
      (n : ℂ)*z := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hr
    refine ⟨a+b, ?_⟩
    simp only [Polynomial.eval₂_add, Finset.sum_add_distrib, ha, hb, Int.cast_add, mul_add]
  | monomial j c =>
    have hs : (∑ i ∈ Finset.range n, Polynomial.eval₂ (Int.castRingHom ℂ) (q^i)
        (Polynomial.monomial j c)) = c * ∑ i ∈ Finset.range n, (q^j)^i := by
      simp only [Finset.mul_sum, Polynomial.eval₂_monomial, Int.coe_castRingHom]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_comm i j, pow_mul]
    rw [hs]
    by_cases hj : q^j = 1
    · refine ⟨c, ?_⟩
      simp [hj, mul_comm]
    · refine ⟨0, ?_⟩
      have hm := geom_sum_mul (q^j) n
      rw [← pow_mul, mul_comm j n, pow_mul, hq, one_pow, sub_self] at hm
      rw [(mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hj)]
      simp

private theorem coLift (s : ℕ) (hs : 0 < s)
    (h : ∀ q : ℂ, q^(s+1) = 1 → q ≠ 1 → ∑ k ∈ Finset.range (s+1), coE q s k = 0) :
    ((s : ℤ)+1) ∣ ∑ k ∈ Finset.range (s+1), coM s k := by
  let P := ∑ k ∈ Finset.range (s+1), coE (Polynomial.X : Polynomial ℤ) s k
  obtain ⟨q,hq⟩ : ∃ q : ℂ, IsPrimitiveRoot q (s+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp (s+1) (by omega)⟩
  have hp (u : ℂ) : Polynomial.eval₂ (Int.castRingHom ℂ) u P =
      ∑ k ∈ Finset.range (s+1), coE u s k := by
    let f := Polynomial.eval₂RingHom (Int.castRingHom ℂ) u
    have hx : f Polynomial.X = u := Polynomial.eval₂_X _ _
    change f (∑ k ∈ Finset.range (s+1), coE (Polynomial.X : Polynomial ℤ) s k) = _
    simp only [map_sum, coEmap, hx]
  obtain ⟨z, hz⟩ := coAverage P _ q hq.pow_eq_one
  simp_rw [hp] at hz
  rw [Finset.sum_eq_single_of_mem 0 (by simp) (by
    intro i hi hi0
    exact h _ (by rw [← pow_mul, mul_comm i (s+1), pow_mul, hq.pow_eq_one, one_pow])
      (hq.pow_ne_one_of_pos_of_lt hi0 (Finset.mem_range.mp hi))), pow_zero] at hz
  have h1 (k : ℕ) : coE (1:ℂ) s k = (coM s k : ℂ) := by
    rw [← coEone s k hs]
    simpa using (coEmap (Int.castRingHom ℂ) 1 s k).symm
  simp_rw [h1] at hz
  refine ⟨z, ?_⟩
  exact_mod_cast hz

-- If the order is even, every summand vanishes separately.
private theorem coPow {q : ℂ}
    (a b : ℕ) (ha : q^a = q^b) : q^(2*a) = q^(2*b) := by
  rw [mul_comm 2 a, mul_comm 2 b, pow_mul, pow_mul, ha]

private theorem coOddSquare {q : ℂ} {h : ℕ} (hq : IsPrimitiveRoot q (2*h+1)) :
    IsPrimitiveRoot (q^2) (2*h+1) :=
  hq.pow_of_coprime 2 ((show Odd (2*h+1) from ⟨h,rfl⟩).coprime_two_left)

private theorem coOddPlus {q : ℂ} {h : ℕ} (hq : IsPrimitiveRoot q (2*h+1)) (a : ℕ) :
    1 + q^a ≠ 0 := by
  intro he
  have hx : q^a = -1 := by linear_combination he
  have hy : (q^2)^a = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx];norm_num
  have h1 := (hq.pow_eq_one_iff_dvd a).mpr (((coOddSquare hq).pow_eq_one_iff_dvd a).mp hy)
  rw [h1] at he
  norm_num at he

private theorem coLow {q : ℂ} {d : ℕ} (hd : 0 < d) (hq : IsPrimitiveRoot q d)
    {s k i : ℕ} (hs : q^(s+1) = 1) (hki : q^(2*k) = q^(2*i))
    (hi : 4*i+1 < d) : coE q s k = 0 := by
  by_cases h : s < 2*k
  · simp [coE, coQzero q h]
  · have hk : q^(s-2*k) = q^(d-1-2*i) := by
      apply mul_right_cancel₀ (pow_ne_zero (2*k+1) (hq.ne_zero hd.ne'))
      rw [← pow_add, show s-2*k+(2*k+1) = s+1 by omega, hs, pow_succ q (2*k),
        hki, ← pow_succ, ← pow_add, show d-1-2*i+(2*i+1) = d by omega, hq.pow_eq_one]
    have hz := coQvanish hd hq _ _ _ _ hki hk (by omega) (by omega)
    simp [coE, hz]

private theorem coHigh {q : ℂ} {e : ℕ} (he : 0 < e) (hq : IsPrimitiveRoot (q^2) e)
    {s k i : ℕ} (hki : (q^2)^k = (q^2)^i)
    (hi : i < e) (h : e ≤ 2*i) : coE q s k = 0 := by
  have hc : (q^2)^(2*k) = (q^2)^(2*i-e) := by
    rw [coPow k i hki]
    calc
      _ = (q^2)^(2*i-e+e) := by rw [Nat.sub_add_cancel h]
      _ = _ := by rw [pow_add, hq.pow_eq_one, mul_one]
  have hz := coQvanish he hq _ _ _ _ hc hki (by omega) hi
  simp [coE, hz]

private theorem coEven {q : ℂ} {e : ℕ} (he : 0 < e) (hq : IsPrimitiveRoot q (2*e))
    {s : ℕ} (hs : q^(s+1) = 1) (k : ℕ) : coE q s k = 0 := by
  let i := k%e
  have h : i < e := Nat.mod_lt _ he
  have hq' : IsPrimitiveRoot (q^2) e := IsPrimitiveRoot.pow (by omega) hq rfl
  have hk : (q^2)^k = (q^2)^i := by
    calc
      _ = (q^2)^(i+e*(k/e)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hq'.pow_eq_one, one_pow, mul_one]
  by_cases hb : e ≤ 2*i
  · exact coHigh he hq' hk h hb
  exact coLow (by omega) hq hs (by rw [pow_mul, pow_mul];exact hk : q^(2*k)=q^(2*i)) (by omega)

private theorem coBlocks (f : ℕ → ℂ) (d : ℕ) {m : ℕ} (hm : d ∣ m)
    (h : ∀ b, d ∣ b → ∑ i ∈ Finset.range d, f (b+i) = 0) :
    ∑ k ∈ Finset.range m, f k = 0 := by
  obtain ⟨u, rfl⟩ := hm
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, h _ (dvd_mul_right _ _), add_zero]

private theorem coOddReduce {q : ℂ} {h : ℕ} (hq : IsPrimitiveRoot q (2*h+1))
    (s b : ℕ) (hb : q^b = 1) :
    (∑ i ∈ Finset.range (2*h+1), coE q s (b+i)) =
      ∑ j ∈ Finset.range (h+1), coE q s (b+(h-j)) := by
  have hv := Finset.sum_range_reflect (fun i => coE q s (b+i)) (h+1)
  rw [Nat.add_sub_cancel] at hv
  rw [hv]
  symm
  refine Finset.sum_subset (Finset.range_mono (show h+1 ≤ 2*h+1 by omega)) ?_
  intro i hi hl
  simp only [Finset.mem_range] at hi hl
  exact coHigh (by omega) (coOddSquare hq) (by rw [pow_add, ← pow_mul, mul_comm 2 b,
    pow_mul, hb, one_pow, one_mul]) hi (by omega)

private theorem coByOrder (s : ℕ)
    (hodd : ∀ (q : ℂ) (h b : ℕ), 0 < h → IsPrimitiveRoot q (2*h+1) →
      q^(s+1) = 1 → q^b = 1 →
      ∑ j ∈ Finset.range (h+1), coE q s (b+(h-j)) = 0)
    (q : ℂ) (hs : q^(s+1) = 1) (hq : q ≠ 1) :
    ∑ k ∈ Finset.range (s+1), coE q s k = 0 := by
  obtain ⟨d,hd,hprim⟩ : ∃ d : ℕ, d ∣ s+1 ∧ IsPrimitiveRoot q d :=
    ⟨orderOf q, orderOf_dvd_of_pow_eq_one hs, IsPrimitiveRoot.orderOf q⟩
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨h,rfl|rfl⟩ : ∃ h, d = 2*h ∨ d = 2*h+1 := ⟨d/2,by omega⟩
  · exact Finset.sum_eq_zero (fun i _ => coEven (by omega) hprim hs i)
  refine coBlocks _ _ hd ?_
  intro b hb
  rw [coOddReduce hprim s b ((hprim.pow_eq_one_iff_dvd b).mpr hb)]
  refine hodd q h b ?_ hprim hs ((hprim.pow_eq_one_iff_dvd b).mpr hb)
  by_contra! hn
  have hx : h = 0 := by omega
  subst h
  exact hq (by simpa using hprim.pow_eq_one)

-- Finite specialization of the Guo–Zudilin pair. The two directions are coT and coD.
private def coT {R : Type} [Field R] (r x z : R) : R :=
  (1-x*z)*(1-x*z^2) / ((1-r*x^2*z^2)*(1-z))

private def coD {R : Type} [Field R] (r x z : R) : R :=
  -r*x*(1-r*x)*(1-x*z)*(1-r*x*z)*(1-x*z^2) /
    ((1-r^2*x)^2*(1-r*x^2*z^2)*(1-r^3*x^2*z^2))

private def coH {R : Type} [Field R] (r x z : R) : R :=
  1-x^2*z + x*z*(1-r*x)*(1-x*z)/(1-r*x^2*z^2)

private def coG {R : Type} [Field R] (x z : R) : R :=
  -(1-x)^2*z/(1-z)

private theorem coCommute (r x z : ℂ) :
    coD r x z * coT r (r^2*x) z = coT r x z * coD r x (r*z) := by
  simp only [coD,coT,div_mul_div_comm]
  congr 1 <;> ring

private theorem coWZ (r x z : ℂ)
    (h0 : 1-z ≠ 0) (h1 : 1-r^2*x ≠ 0)
    (h2 : 1-r*x^2*z^2 ≠ 0) (h3 : 1-r^3*x^2*z^2 ≠ 0) :
    coT r x z * coH r x (r*z) - coH r x z =
      coD r x z * coG (r^2*x) z - coG x z := by
  have hx : 1-r*x^2*(r*z)^2 = 1-r^3*x^2*z^2 := by ring
  unfold coT coD coH coG
  rw [hx]
  generalize hu : 1-r*x^2*z^2 = u at h2 ⊢
  generalize hv : 1-r^3*x^2*z^2 = v at h3 ⊢
  generalize hw : 1-r^2*x = w at h1 ⊢
  field_simp
  subst u v w
  ring

private theorem coEnd (q : ℂ) (hq : q ≠ 0) (hm : 1-q^2 ≠ 0) :
    coH (q^2) 1 ((q^2)⁻¹) = 0 := by
  unfold coH
  have hv : 1-q^2*1^2*((q^2)⁻¹)^2 = -(1-q^2) / q^2 := by
    field_simp
    ring
  rw [hv]
  field_simp
  ring

-- Follow the moving support 2j+t ≤ h, stopping at t = h-1 to avoid the pole.
private theorem coOddFourth {q : ℂ} {h : ℕ} (hq : IsPrimitiveRoot q (2*h+1)) :
    IsPrimitiveRoot (q^4) (2*h+1) := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  exact coOddSquare (coOddSquare hq)

private theorem coSafe {q : ℂ} {h : ℕ} (hq : IsPrimitiveRoot q (2*h+1)) {i : ℕ}
    (hi : 0 < i) (hx : i < 2*h+1) : 1 - q^i ≠ 0 :=
  sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt hi.ne' hx).symm

private theorem coStep {q : ℂ} {h : ℕ} (hq : IsPrimitiveRoot q (2*h+1))
    {j t : ℕ} (ht : t+1 < h) (hj : 2*j+t ≤ h) :
    let r := q^2
    let x := q^(4*j)
    let z := q^(2*t+1)
    coT r x z * coH r x (r*z) - coH r x z =
      coD r x z * coG (r^2*x) z - coG x z := by
  dsimp only
  apply coWZ
  · exact coSafe hq (by omega) (by omega)
  · rw [show (q^2)^2*q^(4*j) = (q^4)^(j+1) by ring]
    exact coSafe (coOddFourth hq) (by omega) (by omega)
  · rw [show q^2*(q^(4*j))^2*(q^(2*t+1))^2 = (q^4)^(2*j+t+1) by ring]
    exact coSafe (coOddFourth hq) (by omega) (by omega)
  · rw [show (q^2)^3*(q^(4*j))^2*(q^(2*t+1))^2 = (q^4)^(2*j+t+2) by ring]
    exact coSafe (coOddFourth hq) (by omega) (by omega)

private theorem coPath {q : ℂ} {h : ℕ} (hq : IsPrimitiveRoot q (2*h+1))
    (l t : ℕ) (hl : t+l+1 = h) (Y : ℕ → ℂ)
    (hv : ∀ j, h < 2*j+t → Y j = 0)
    (hr : ∀ j, Y (j+1) = Y j * coD (q^2) (q^(4*j)) (q^(2*t+1))) :
    ∑ j ∈ Finset.range (h+1), Y j * coH (q^2) (q^(4*j)) (q^(2*t+1)) = 0 := by
  induction l generalizing t Y with
  | zero =>
    have hb : q^(2*t+1) = (q^2)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, show 2*t+1+2 = 2*h+1 by omega, hq.pow_eq_one]
    rw [Finset.sum_eq_single_of_mem 0 (by simp) (by
      intro j _ hj
      rw [hv j (by omega), zero_mul]), Nat.mul_zero, pow_zero, hb,
      coEnd q (hq.ne_zero (by omega)) (coSafe hq (by omega) (by omega)), mul_zero]
  | succ l ih =>
    let r := q^2
    let z := q^(2*t+1)
    let x := fun j : ℕ => q^(4*j)
    let U := fun j : ℕ => Y j * coT r (x j) z
    have hz : q^(2*(t+1)+1) = r*z := by dsimp [r,z]; ring
    have hx (j : ℕ) : x (j+1) = r^2*x j := by dsimp [x,r]; ring
    have hv' : ∀ j, h < 2*j+(t+1) → U j = 0 := by
      intro j hj
      dsimp only [U]
      by_cases he : 2*j+t = h
      · have hh : x j * z = 1 := by
          dsimp [x,z]
          rw [← pow_add, show 4*j+(2*t+1) = 2*h+1 by omega, hq.pow_eq_one]
        simp [coT, hh]
      · rw [hv j (by omega), zero_mul]
    have hr' (j : ℕ) :
        U (j+1) = U j * coD (q^2) (q^(4*j)) (q^(2*(t+1)+1)) := by
      dsimp only [U]
      rw [hz, hx j, hr j]
      change Y j * coD r (x j) z * coT r (r^2*x j) z =
        Y j * coT r (x j) z * coD r (x j) (r*z)
      rw [mul_assoc, coCommute, ← mul_assoc]
    have hs := ih (t+1) (by omega) U hv' hr'
    let V := fun j : ℕ => Y j * coG (x j) z
    have hid (j : ℕ) :
        U j * coH (q^2) (q^(4*j)) (q^(2*(t+1)+1)) -
          Y j * coH (q^2) (q^(4*j)) (q^(2*t+1)) = V (j+1) - V j := by
      dsimp only [V,U]
      rw [hz,hx j,hr j]
      by_cases hj : h < 2*j+t
      · simp [hv j hj]
      · have hw := coStep hq (j:=j) (t:=t) (by omega) (by omega)
        change Y j * coT r (x j) z * coH r (x j) (r*z) - Y j * coH r (x j) z =
          Y j * coD r (x j) z * coG (r^2*x j) z - Y j * coG (x j) z
        rw [mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, hw]
    have hw := Finset.sum_congr (s₁:=Finset.range (h+1)) rfl (fun j _ => hid j)
    rw [Finset.sum_sub_distrib, hs, Finset.sum_range_sub V] at hw
    have h0 : V 0 = 0 := by simp [V,coG,x]
    have he : V (h+1) = 0 := by simp [V,hv (h+1) (by omega)]
    rw [h0, he, sub_zero, zero_sub, neg_eq_zero] at hw
    exact hw

-- Reversing the last two Gaussian coefficients as one product removes a spurious pole.
private theorem coMid (p : ℂ) (hp : p ≠ 0) (l : ℕ) (hx : 1-p^(l+1) ≠ 0) :
    (1+p^(l+1))*coQ p (2*l+1) (l+1) = coQ p (2*(l+1)) (l+1) := by
  have h := coQdown p (2*l+1) (l+1)
  rw [show 2*(l+1) = 2*l+1+1 by omega]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (l+1) hp) hx)
  linear_combination h

private theorem coCenter (p : ℂ) (hp : p ≠ 0) (l : ℕ) (hx : 1-p^(l+1) ≠ 0)
    (hplus : 1+p^(l+1) ≠ 0) (hy : 1-p^(2*l+1) ≠ 0) :
    coQ p (2*l) l =
      (1-p^(l+1))/((1+p^(l+1))*(1-p^(2*l+1))) * coQ p (2*(l+1)) (l+1) := by
  rw [← coMid p hp l hx, div_mul_eq_mul_div]
  rw [eq_div_iff (mul_ne_zero hplus hy)]
  linear_combination -(1+p^(l+1)) * coQleft p (2*l) l

private def coV {R : Type} [CommRing R] (q : R) (s t : ℕ) : R :=
  coQ q s t * coQ q t (s-t)

private theorem coVstep (q : ℂ) (s t : ℕ) (hs : q^(s+1) = 1) (hx : 1-q^(t+1) ≠ 0) :
    coV q s t =
      ((q^(t+1))^2*(1+q^(t+1))*(1-q*(q^(t+1))^2)/(1-q^(t+1))) * coV q s (t+1) := by
  have hh : coQ q s t = -q^(t+1)*coQ q s (t+1) := by
    have hf := coQright q s t
    rw [hs] at hf
    apply mul_left_cancel₀ hx
    linear_combination hf
  unfold coV
  rw [hh]
  by_cases hst : t+1 ≤ s
  · let j := s-(t+1)
    have hj : q^(t+1) * q^(j+1) = 1 := by
      rw [← pow_add, show t+1+(j+1) = s+1 by dsimp [j];omega, hs]
    have hd := coQdown q t (j+1)
    have hl : coQ q t (j+1) = (1+q^(t+1))*coQ q (t+1) (j+1) := by
      apply mul_left_cancel₀ hx
      linear_combination q^(t+1)*hd - ((1-q^(t+1))*coQ q t (j+1) -
        coQ q (t+1) (j+1))*hj
    have hr := coQright q (t+1) j
    have ht : (1-q^(t+1))*coQ q (t+1) (j+1) =
        -q^(t+1)*(1-q*(q^(t+1))^2)*coQ q (t+1) j := by
      linear_combination -q^(t+1)*q^(t+1)*hr +
        ((q^(t+1)-(q^(t+1)*q^(j+1)+1))*coQ q (t+1) (j+1) -
        q^(t+1)*coQ q (t+1) j)*hj
    rw [show s-t = j+1 by dsimp [j];omega, hl, div_mul_eq_mul_div, eq_div_iff hx]
    change _ = _ * (coQ q s (t+1)*coQ q (t+1) j)
    linear_combination -q^(t+1)*(1+q^(t+1))*coQ q s (t+1) * ht
  · simp [coQzero q (show s < t+1 by omega)]

private def coW {R : Type} [CommRing R] (q : R) (k : ℕ) : R :=
  (-1)^k * q^(2*k^2 + 8*k) * (∏ i ∈ Finset.range k, (1+q^(2*i+1))^2)

private def coB {R : Type} [CommRing R] (q : R) (s k : ℕ) : R :=
  coW q k * coQ (q^2) (2*k) k * coQ (q^4) (2*k) k * coV q s (2*k)

private theorem coWstep (q : ℂ) (l : ℕ) :
    coW q (l+1) = -(q^8 * (q^(2*l+1))^2 * (1+q^(2*l+1))^2) * coW q l := by
  unfold coW
  rw [Finset.prod_range_succ]
  ring

-- Match the horizontal ratio after reflecting the half-block.
private theorem coDscale (q a : ℂ) (hq : q ≠ 0) (ha : a ≠ 0) :
    coD (q^2) ((q^4*a^2)⁻¹) q =
      (-a^2 * (1-(q*a)^2)^2 * (1-q*(q*a)^2) * (1-q*a^2)) /
      (q^6 * (1-a^2)^2 * (1-(q*a)^4) * (1-a^4)) := by
  unfold coD
  rw [← mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 10 hq) (pow_ne_zero 12 ha))]
  congr 1 <;> field_simp <;> ring

private theorem coProduct (a x q : ℂ) (hq : q ≠ 0) (ha : a ≠ 0) (hx : x = q*a)
    (ha1 : 1-a ≠ 0) (hx1 : 1-x ≠ 0)
    (ha2 : 1-a^2 ≠ 0) (ha4 : 1-a^4 ≠ 0)
    (hx4 : 1-x^4 ≠ 0) (hp1 : 1+x ≠ 0) (hp2 : 1+x^2 ≠ 0) :
    (1-x)/((1+x)*(1-a^2)) * ((1-x^2)/((1+x^2)*(1-a^4))) *
      (a^2*(1+a)*(1-q*a^2)/(1-a)) * (x^2*(1+x)*(1-q*x^2)/(1-x)) =
      -(q^8*a^2*(1+a)^2) * coD (q^2) ((q^4*a^2)⁻¹) q := by
  rw [coDscale q a hq ha, ← hx, div_mul_div_comm, div_mul_div_comm,
    div_mul_div_comm, ← mul_div_assoc]
  apply (div_eq_div_iff _ _).mpr
  · subst x
    ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp1 ha2)
      (mul_ne_zero hp2 ha4)) ha1) hx1
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq)
      (pow_ne_zero _ ha2)) hx4) ha4

private theorem coBpair (q : ℂ) (s l : ℕ) (hs : q^(s+1) = 1) (hnz : q ≠ 0)
    (ha1 : 1-q^(2*l+1) ≠ 0) (hx1 : 1-q^(2*l+2) ≠ 0)
    (ha2 : 1-(q^(2*l+1))^2 ≠ 0) (ha4 : 1-(q^(2*l+1))^4 ≠ 0)
    (hx2 : 1-(q^(2*l+2))^2 ≠ 0) (hx4 : 1-(q^(2*l+2))^4 ≠ 0)
    (hp1 : 1+q^(2*l+2) ≠ 0) (hp2 : 1+(q^(2*l+2))^2 ≠ 0) :
    coB q s l = coB q s (l+1) * coD (q^2) ((q^4*(q^(2*l+1))^2)⁻¹) q := by
  have he : (q^2)^(l+1) = q^(2*l+2) := by ring
  have hf : (q^4)^(l+1) = (q^(2*l+2))^2 := by ring
  have hg : (q^2)^(2*l+1) = (q^(2*l+1))^2 := by ring
  have hi : (q^4)^(2*l+1) = (q^(2*l+1))^4 := by ring
  have h2 := coCenter (q^2) (pow_ne_zero _ hnz) l
    (by rw [he]; exact hx1) (by rw [he]; exact hp1) (by rw [hg]; exact ha2)
  have h4 := coCenter (q^4) (pow_ne_zero _ hnz) l
    (by rw [hf]; exact hx2) (by rw [hf]; exact hp2) (by rw [hi]; exact ha4)
  rw [he,hg] at h2
  rw [hf,hi] at h4
  have hu : coV q s (2*l+1) =
      ((q^(2*l+2))^2*(1+q^(2*l+2))*(1-q*(q^(2*l+2))^2)/(1-q^(2*l+2))) *
      coV q s (2*(l+1)) := by
    rw [show 2*(l+1) = 2*l+1+1 by omega]
    exact coVstep q s _ hs hx1
  have ht := coProduct _ _ _ hnz (pow_ne_zero _ hnz) (by ring) ha1 hx1 ha2 ha4 hx4 hp1 hp2
  unfold coB
  rw [h2, h4, coVstep q s (2*l) hs ha1, hu, coWstep]
  convert congrArg (fun z : ℂ => z * (coW q l * coQ (q^2) (2*(l+1)) (l+1) *
    coQ (q^4) (2*(l+1)) (l+1) * coV q s (2*(l+1)))) ht using 1 <;> ring

-- Transform the weight and account for the missing factor two in the half-column.
private theorem coScaleH (q w : ℂ) (hnq : q ≠ 0) (hnw : w ≠ 0) (h : w^2-1 ≠ 0) :
    (1+w)*(1-q^3*w^2) + q*w*(1-q*w) =
      -q^3 * w^2 * (1+w) * coH (q^2) ((q^2*w)⁻¹) q := by
  have h1 : 1-q^2*((q^2*w)⁻¹)^2*q^2 = (w^2-1)/w^2 := by
    field_simp
  unfold coH
  rw [h1]
  generalize ha : w^2-1 = b at h ⊢
  field_simp
  subst b
  ring

private theorem coScaleE (q : ℂ) (s k : ℕ) (hk : 0 < k)
    (hnq : q ≠ 0) (hp : 1+q^(4*k) ≠ 0) (hm : 1-q^(4*k) ≠ 0) :
    (1-q)*coE q s k = (-2*q^3) * (coB q s k * coH (q^2) ((q^2*q^(4*k))⁻¹) q) := by
  have hw : (q^(4*k))^2-1 ≠ 0 := by
    rw [show (q^(4*k))^2-1 = -(1+q^(4*k))*(1-q^(4*k)) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr hp) hm
  have hmid : coQ (q^4) (2*k) k = (1+q^(4*k))*coQ (q^4) (2*k-1) k := by
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_mul] at hm ⊢
      have ht := coMid (q^4) (pow_ne_zero _ hnq) k hm
      rw [show 2*k.succ-1 = 2*k+1 by omega]
      exact ht.symm
  have hg (n : ℕ) : (1-q)*(∑ i ∈ Finset.range n, q^i) = 1-q^n := by
    linear_combination -(mul_geom_sum q n)
  have hv : (1-q)*((1+q^(4*k))*(∑ i ∈ Finset.range (8*k+3), q^i) +
        q^(4*k+1)*(∑ i ∈ Finset.range (4*k+1), q^i)) =
      -q^3 * (q^(4*k))^2 * (1+q^(4*k)) * coH (q^2) ((q^2*q^(4*k))⁻¹) q := by
    rw [← coScaleH q _ hnq (pow_ne_zero _ hnq) hw]
    linear_combination (1+q^(4*k)) * hg (8*k+3) + q^(4*k+1) * hg (4*k+1)
  unfold coE coB coW coV
  rw [hmid, mul_left_comm, hv]
  ring

private theorem coMoveBase {q : ℂ} {h b : ℕ} (hq : IsPrimitiveRoot q (2*h+1)) (hb : q^b = 1)
    {l i : ℕ} (he : l = b+i) (hi : i < h) :
    (1-q^(2*l+1) ≠ 0) ∧ (1-q^(2*l+2) ≠ 0) ∧
    (1-(q^(2*l+1))^2 ≠ 0) ∧ (1-(q^(2*l+1))^4 ≠ 0) ∧
    (1-(q^(2*l+2))^2 ≠ 0) ∧ (1-(q^(2*l+2))^4 ≠ 0) := by
  have h1 : q^(2*l+1) = q^(2*i+1) := by
    rw [he, show 2*(b+i)+1 = b*2+(2*i+1) by omega, pow_add, pow_mul, hb, one_pow, one_mul]
  have h2 : q^(2*l+2) = q^(2*i+2) := by
    rw [he, show 2*(b+i)+2 = b*2+(2*i+2) by omega, pow_add, pow_mul, hb, one_pow, one_mul]
  rw [h1,h2, ← pow_mul, mul_comm (2*i+1) 2, pow_mul,
    ← pow_mul q (2*i+1) 4, mul_comm (2*i+1) 4, pow_mul q 4 (2*i+1),
    ← pow_mul q (2*i+2) 2, mul_comm (2*i+2) 2, pow_mul q 2 (2*i+2),
    ← pow_mul q (2*i+2) 4, mul_comm (2*i+2) 4, pow_mul q 4 (2*i+2)]
  exact ⟨coSafe hq (by omega) (by omega), coSafe hq (by omega) (by omega),
    coSafe (coOddSquare hq) (by omega) (by omega), coSafe (coOddFourth hq) (by omega) (by omega),
    coSafe (coOddSquare hq) (by omega) (by omega), coSafe (coOddFourth hq) (by omega) (by omega)⟩

private theorem coSmall {q : ℂ} {s h b : ℕ} (hh : 0 < h) (hq : IsPrimitiveRoot q (2*h+1))
    (hs : q^(s+1) = 1) (hb : q^b = 1) (j : ℕ) (hj : h < 2*j) :
    coB q s (b+(h-j)) = 0 ∧ coE q s (b+(h-j)) = 0 := by
  let i := h-j
  let k := b+i
  have hk : q^(2*k) = q^(2*i) := coPow k i (by dsimp [k];rw [pow_add,hb,one_mul])
  have hi : 4*i+1 < 2*h+1 := by dsimp [i];omega
  refine ⟨?_, coLow (by omega) hq hs hk hi⟩
  change coB q s k = 0
  unfold coB coV
  by_cases hu : s < 2*k
  · simp [coQzero q hu]
  · have ht : q^(s-2*k) = q^(2*h-2*i) := by
      apply mul_right_cancel₀ (pow_ne_zero (2*k+1) (hq.ne_zero (by omega)))
      rw [← pow_add, show s-2*k+(2*k+1) = s+1 by omega, hs, pow_succ q (2*k),
        hk, ← pow_succ, ← pow_add, show 2*h-2*i+(2*i+1) = 2*h+1 by omega, hq.pow_eq_one]
    have hz := coQvanish (by omega) hq _ _ _ _ hk ht (by omega) (by omega)
    simp [hz]

-- Each complete odd-order block contributes zero.
private theorem coOddStep {q : ℂ} {s h b : ℕ} (hh : 0 < h) (hq : IsPrimitiveRoot q (2*h+1))
    (hs : q^(s+1) = 1) (hb : q^b = 1) (j : ℕ) :
    coB q s (b+(h-(j+1))) = coB q s (b+(h-j)) * coD (q^2) (q^(4*j)) q := by
  by_cases hj : j < h
  · let l := b+(h-(j+1))
    have he : b+(h-j) = l+1 := by dsimp [l]; omega
    obtain ⟨ha1,hx1,ha2,ha4,hx2,hx4⟩ :=
      coMoveBase hq hb (l:=l) (i:=h-(j+1)) rfl (by omega)
    have hinv : (q^4*(q^(2*l+1))^2)⁻¹ = q^(4*j) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_mul, ← pow_add, ← pow_add,
        show 4*j+(4+(2*l+1)*2) = b*4+(2*h+1)*2 by dsimp [l];omega,
        pow_add, pow_mul, pow_mul, hb, hq.pow_eq_one, one_pow, one_pow, mul_one]
    have hp2 : 1+(q^(2*l+2))^2 ≠ 0 := by rw [← pow_mul]; exact coOddPlus hq _
    have hv := coBpair q s l hs (hq.ne_zero (by omega))
      ha1 hx1 ha2 ha4 hx2 hx4 (coOddPlus hq _) hp2
    rw [hinv, ← he] at hv
    exact hv
  · rw [(coSmall hh hq hs hb (j+1) (by omega)).1, (coSmall hh hq hs hb j (by omega)).1,
      zero_mul]

private theorem coOddWeight {q : ℂ} {s h b : ℕ} (hh : 0 < h) (hq : IsPrimitiveRoot q (2*h+1))
    (hs : q^(s+1) = 1) (hb : q^b = 1) (j : ℕ) :
    (1-q)*coE q s (b+(h-j)) =
      (-2*q^3) * (coB q s (b+(h-j)) * coH (q^2) (q^(4*j)) q) := by
  by_cases hj : j < h
  · let k := b+(h-j)
    have hm : 1-q^(4*k) ≠ 0 := by
      rw [pow_mul, show (q^4)^k = (q^4)^(h-j) by
        dsimp only [k]; rw [pow_add, ← pow_mul, mul_comm 4 b, pow_mul, hb, one_pow, one_mul]]
      exact coSafe (coOddFourth hq) (by omega) (by omega)
    have hinv : (q^2*q^(4*k))⁻¹ = q^(4*j) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← pow_add,
        show 4*j+(2+4*k) = b*4+(2*h+1)*2 by dsimp [k];omega,
        pow_add, pow_mul, pow_mul, hb, hq.pow_eq_one, one_pow, one_pow, mul_one]
    have hv := coScaleE q s k (by dsimp [k];omega)
      (hq.ne_zero (by omega)) (coOddPlus hq _) hm
    rw [hinv] at hv
    exact hv
  · obtain ⟨h1,h2⟩ := coSmall hh hq hs hb j (by omega)
    rw [h1,h2, zero_mul, mul_zero,mul_zero]

private theorem coOdd (s : ℕ) (q : ℂ) (h b : ℕ) (hh : 0 < h) (hq : IsPrimitiveRoot q (2*h+1))
    (hs : q^(s+1) = 1) (hb : q^b = 1) :
    ∑ j ∈ Finset.range (h+1), coE q s (b+(h-j)) = 0 := by
  have hq1 : 1-q ≠ 0 := by simpa using coSafe hq (i:=1) (by omega) (by omega)
  have ht := coPath hq (h-1) 0 (by omega) (fun j => coB q s (b+(h-j)))
    (fun j hj => (coSmall hh hq hs hb j (by omega)).1)
    (fun j => by simpa only [Nat.mul_zero,zero_add,pow_one] using coOddStep hh hq hs hb j)
  simp only [Nat.mul_zero,zero_add,pow_one] at ht
  apply mul_left_cancel₀ hq1
  rw [Finset.mul_sum]
  simp_rw [coOddWeight hh hq hs hb]
  rw [← Finset.mul_sum, ht, mul_zero,mul_zero]

theorem Opn.conjecture4 (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * a k) := by
  apply coReduce _ n hn
  intro s
  by_cases hs : s = 0
  · simp [hs]
  exact coLift s (Nat.pos_of_ne_zero hs) (coByOrder s (coOdd s))
