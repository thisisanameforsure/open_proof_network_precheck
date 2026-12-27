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

/-! Conjectures associated with A100800 — imported from google-deepmind/formal-conjectures (FormalConjectures/OEIS/100800.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Nat Function
open Classical
open OeisA100800

private theorem dsRec (x : ℕ) :
    sumDigits x = sumDigits (x / 10) + x % 10 := by
  by_cases h : x = 0
  · simp [h, sumDigits]
  · unfold sumDigits
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons, add_comm]

private theorem dsPos (x : ℕ) (hx : 0 < x) : 0 < sumDigits x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [dsRec]
    by_cases h : x / 10 = 0
    · omega
    · have := ih (x / 10) (by omega) (by omega)
      omega

private theorem dsBound (k x : ℕ) (hx : x < 10 ^ k) : sumDigits x ≤ 9 * k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x = 0 by omega, sumDigits]
  | succ k ih =>
    rw [pow_succ] at hx
    have := ih (x / 10) (by omega)
    rw [dsRec]
    omega

private theorem dsConcat (H k r : ℕ) (hr : r < 10 ^ k) :
    sumDigits (H * 10 ^ k + r) = sumDigits H + sumDigits r := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hr
    simp [show r = 0 by omega, sumDigits]
  | succ k ih =>
    rw [pow_succ] at hr ⊢
    rw [← mul_assoc, dsRec, show (H * 10 ^ k * 10 + r) / 10 =
      H * 10 ^ k + r / 10 by omega, show (H * 10 ^ k * 10 + r) % 10 = r % 10 by omega,
      ih (r / 10) (by omega), dsRec r, add_assoc]

private theorem dsNines (k : ℕ) : sumDigits (10 ^ k - 1) = 9 * k := by
  induction k with
  | zero => simp [sumDigits]
  | succ k ih =>
    have hp : 0 < (10 : ℕ) ^ k := by positivity
    rw [dsRec, pow_succ, show (10 ^ k * 10 - 1) / 10 = 10 ^ k - 1 by omega,
      show (10 ^ k * 10 - 1) % 10 = 9 by omega, ih]
    omega

private theorem dsPower (k : ℕ) : sumDigits (10 ^ k) = 1 := by
  have h := dsConcat 1 k 0 (by positivity)
  have h1 : sumDigits 1 = 1 := by decide
  simpa [h1, show sumDigits 0 = 0 by decide] using h

private theorem dsBlock (n : ℕ) (t : Fin n) :
    ∃ b : ℕ, b + 1 < 10 ^ (n + 1) ∧ sumDigits b = 9 * n ∧
      sumDigits (b + 1) = 9 * t.val + 1 := by
  let k := n - t.val
  have htk : t.val + k = n := by unfold k; omega
  have hp : 0 < (10 : ℕ) ^ k := by positivity
  have ht : 0 < (10 : ℕ) ^ t.val := by positivity
  have hk : 10 ^ k < (10 : ℕ) ^ (k + 1) := by rw [pow_succ]; omega
  have hb : 10 ^ k - 1 < (10 : ℕ) ^ (k + 1) := by omega
  refine ⟨(10 ^ t.val - 1) * 10 ^ (k + 1) + (10 ^ k - 1), ?_, ?_, ?_⟩
  · rw [show n + 1 = t.val + (k + 1) by omega, pow_add (10 : ℕ) t.val (k + 1),
      Nat.sub_mul, one_mul]
    have : 10 ^ (k + 1) ≤ (10 : ℕ) ^ t.val * 10 ^ (k + 1) :=
      Nat.le_mul_of_pos_left _ ht
    omega
  · rw [dsConcat _ _ _ hb, dsNines, dsNines]
    omega
  · rw [add_assoc, Nat.sub_add_cancel hp, dsConcat _ _ _ hk, dsNines, dsPower]

private def dsPhase (n x : ℕ) : Prop := ∃ a : ℕ, n ∣ x + 9 * a

private theorem dsPhaseStep (n x : ℕ) (h : dsPhase n x) : dsPhase n (f x) := by
  obtain ⟨a, ha⟩ := h
  have he : x ≡ sumDigits x [MOD 9] := Nat.modEq_nine_digits_sum x
  rw [Nat.ModEq] at he
  have hs : sumDigits x ≤ x := Nat.digit_sum_le 10 x
  obtain ⟨b, hb⟩ : ∃ b : ℕ, x = sumDigits x + 9 * b :=
    ⟨(x - sumDigits x) / 9, by omega⟩
  refine ⟨a + a + b, ?_⟩
  rw [show f x + 9 * (a + a + b) = x + 9 * a + (x + 9 * a) by unfold f; omega]
  exact dvd_add ha ha

private theorem dsPhaseIter (n x j : ℕ) (h : dsPhase n x) : dsPhase n (f^[j] x) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact dsPhaseStep _ _ ih

private theorem dsAim (n p u : ℕ) (hn : 0 < n) :
    ∃ t : Fin n, ∀ x : ℕ, p ≡ x [MOD n] →
      dsPhase n (x + u + 9 * t.val) → n ∣ x + u + 9 * t.val := by
  by_cases h : ∃ q : ℕ, n ∣ p + u + 9 * q
  · obtain ⟨q, hq⟩ := h
    refine ⟨⟨q % n, Nat.mod_lt _ hn⟩, ?_⟩
    intro x hp _
    have hm := (hp.symm.add_right u).add ((Nat.mod_modEq q n).mul_left 9)
    exact Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hq))
  · refine ⟨⟨0, hn⟩, ?_⟩
    intro x hp hx
    obtain ⟨q,hq⟩ := hx
    change n ∣ x + u + 9 * 0 + 9 * q at hq
    simp only [mul_zero, add_zero] at hq
    have hm := (hp.add_right u).add_right (9 * q)
    exact False.elim (h ⟨q, Nat.modEq_zero_iff_dvd.mp
      (hm.trans (Nat.modEq_zero_iff_dvd.mpr hq))⟩)
private theorem dsNext (k S H r : ℕ) (hr : r < 10 ^ k) (hH : sumDigits H = S) :
    f (H * 10 ^ k + r) = H * 10 ^ k + (r + S + sumDigits r) := by
  unfold f
  rw [dsConcat H k r hr, hH]
  omega

private theorem dsPass (k S : ℕ) (hS : 0 < S) (hk : S + 9 * k ≤ 10 ^ k)
    (m r : ℕ) (hr : r < 10 ^ k) (hm : 10 ^ k ≤ r + m) :
    ∃ w : ℕ, w < 10 ^ k ∧ ∀ H : ℕ, sumDigits H = S →
      ∃ j : ℕ, f^[j] (H * 10 ^ k + r) = (H + 1) * 10 ^ k + w := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    let y := r + S + sumDigits r
    by_cases h : y < 10 ^ k
    · obtain ⟨w, hw, hu⟩ := ih y h (by unfold y; omega)
      refine ⟨w, hw, ?_⟩
      intro H hH
      obtain ⟨j, hj⟩ := hu H hH
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, dsNext _ _ _ _ hr hH]
      exact hj
    · have hs := dsBound _ _ hr
      refine ⟨y - 10 ^ k, by unfold y; omega, ?_⟩
      intro H hH
      refine ⟨1, ?_⟩
      rw [Function.iterate_one, dsNext _ _ _ _ hr hH, add_mul, one_mul]
      unfold y at *
      omega
private theorem dsFilter {I : Type} (s : Finset I) (n : ℕ) (hn : 0 < n) (t : I → Fin n) :
    ∃ a : Fin n, n * (s.filter (fun i => ¬ t i = a)).card ≤ (n - 1) * s.card := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    exact ⟨⟨0, hn⟩, by simp⟩
  have hdiv : (Finset.univ : Finset (Fin n)).card * ((s.card - 1) / n) < s.card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  obtain ⟨a, _, ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := s) (f := t) (fun i _ => Finset.mem_univ _) hdiv
  rw [Nat.div_lt_iff_lt_mul hn, mul_comm] at ha
  have he := Finset.card_filter_add_card_filter_not (s := s) (fun i => t i = a)
  have hm := congrArg (fun z => n * z) he
  simp only [mul_add] at hm
  refine ⟨a, ?_⟩
  rw [Nat.sub_mul, one_mul]
  omega

private theorem dsShrink (n d c b : ℕ) (h : (n - 1) ^ (d + 1) * c < n ^ (d + 1))
    (hb : n * b ≤ (n - 1) * c) : (n - 1) ^ d * b < n ^ d := by
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    n * ((n - 1) ^ d * b) = (n - 1) ^ d * (n * b) := by ring
    _ ≤ (n - 1) ^ d * ((n - 1) * c) := Nat.mul_le_mul_left _ hb
    _ = (n - 1) ^ (d + 1) * c := by rw [pow_succ, mul_assoc]
    _ < n ^ (d + 1) := h
    _ = n * n ^ d := by rw [pow_succ, mul_comm]

private theorem dsWidth (k : ℕ) (hk : 2 ≤ k) : 18 * k ≤ 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    omega

private theorem dsGrow (n m : ℕ) (hn : 0 < n) : m * (n - 1) ^ m ≤ n * n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      (m + 1) * (n - 1) ^ (m + 1) =
          m * (n - 1) ^ m * (n - 1) + (n - 1) ^ (m + 1) := by ring
      _ ≤ n * n ^ m * (n - 1) + n ^ (m + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left (by omega) _)
      _ = n * n ^ (m + 1) := by
        rw [pow_succ, mul_comm (n ^ m) n, ← mul_add_one, Nat.sub_add_cancel hn, mul_assoc, mul_comm (n ^ m) n]

private theorem dsSize (n : ℕ) (hn : 0 < n) :
    ∃ d k : ℕ, 0 < d ∧ k = (n + 1) * d + 2 ∧
      (n - 1) ^ d * (n * (18 * k)) < n ^ d := by
  let m := 72 * n ^ 3 * (n + 1) + 1
  let k := (n + 1) * (2 * m) + 2
  have hm : 0 < m := by unfold m; omega
  have hk : k ≤ 4 * (n + 1) * m := by
    have : 0 < (n + 1) * m := by positivity
    unfold k
    nlinarith
  have hc : n ^ 2 * (n * (18 * k)) < m ^ 2 := by
    calc
      n ^ 2 * (n * (18 * k)) = 18 * n ^ 3 * k := by ring
      _ ≤ 18 * n ^ 3 * (4 * (n + 1) * m) := Nat.mul_le_mul_left _ hk
      _ = 72 * n ^ 3 * (n + 1) * m := by ring
      _ < m * m := Nat.mul_lt_mul_of_pos_right (by unfold m; omega) hm
      _ = m ^ 2 := by ring
  refine ⟨2 * m, k, by omega, rfl, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := m ^ 2)
  calc
    m ^ 2 * ((n - 1) ^ (2 * m) * (n * (18 * k))) =
        (m * (n - 1) ^ m) ^ 2 * (n * (18 * k)) := by ring
    _ ≤ (n * n ^ m) ^ 2 * (n * (18 * k)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (dsGrow n m hn) _)
    _ = (n ^ 2 * (n * (18 * k))) * n ^ (2 * m) := by ring
    _ < m ^ 2 * n ^ (2 * m) := Nat.mul_lt_mul_of_pos_right hc (by positivity)

private theorem dsRange (h r p k : ℕ) (hh : h < 10 ^ p) (hr : r < 10 ^ k) :
    h * 10 ^ k + r < 10 ^ (p + k) := by
  calc
    h * 10 ^ k + r < (h + 1) * 10 ^ k := by rw [add_mul, one_mul]; omega
    _ ≤ 10 ^ p * 10 ^ k := Nat.mul_le_mul_right _ hh
    _ = 10 ^ (p + k) := (pow_add _ _ _).symm

private theorem dsGlue (n d C : ℕ) (t : Fin n)
    (hC : C < 10 ^ ((n + 1) * d + 1)) (hs : sumDigits C = 9 * (n * d) + 1)
    (b : ℕ) (hb : b + 1 < 10 ^ (n + 1)) (hsb : sumDigits b = 9 * n)
    (hsb' : sumDigits (b + 1) = 9 * t.val + 1) :
    let H := C * 10 ^ (n + 1) + b
    H < 10 ^ ((n + 1) * (d + 1) + 1) ∧
    sumDigits H = 9 * (n * d) + 1 + 9 * n ∧
    sumDigits (H + 1) = 9 * (n * d) + 1 + 1 + 9 * t.val := by
  dsimp only
  have hb0 : b < 10 ^ (n + 1) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show (n + 1) * (d + 1) + 1 = (n + 1) * d + 1 + (n + 1) by ring]
    exact dsRange _ _ _ _ hC hb0
  · rw [dsConcat _ _ _ hb0, hs, hsb]
  · rw [add_assoc, dsConcat _ _ _ hb, hs, hsb']
    omega

private theorem dsCarry (p H k r w n : ℕ) (hr : r < 10 ^ k)
    (hp : p ≡ H * 10 ^ k + r [MOD n]) :
    p + (10 ^ k - r + w) ≡ (H + 1) * 10 ^ k + w [MOD n] := by
  have e : (H + 1) * 10 ^ k + w = H * 10 ^ k + r + (10 ^ k - r + w) := by
    rw [add_mul, one_mul]
    omega
  rw [e]
  exact hp.add_right _
private theorem dsPrefix {I : Type} (n : ℕ) (hn : 0 < n) (d k : ℕ)
    (A : Finset I) (p r : I → ℕ) (hk : (n + 1) * d + 2 ≤ k)
    (hc : (n - 1) ^ d * A.card < n ^ d) (hr : ∀ i, r i < 10 ^ k) :
    ∃ H : ℕ, H < 10 ^ ((n + 1) * d + 1) ∧ sumDigits H = 9 * (n * d) + 1 ∧
      ∀ i ∈ A, p i ≡ H * 10 ^ k + r i [MOD n] →
        dsPhase n (H * 10 ^ k + r i) → ∃ j : ℕ, n ∣ f^[j] (H * 10 ^ k + r i) := by
  induction d generalizing k A p r with
  | zero =>
    simp only [pow_zero, one_mul] at hc
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨1, by simp, by simp only [mul_zero, zero_add]; decide, ?_⟩
    simp [hA]
  | succ d ih =>
    let S := 9 * (n * d) + 1
    have hk0 : n * d + d + n + 3 ≤ k := by
      rw [Nat.mul_succ, add_mul, one_mul] at hk
      omega
    have hbnd : S + 9 * n + 9 * k ≤ 10 ^ k := by
      apply le_trans _ (dsWidth k (by omega))
      unfold S
      omega
    choose w hw hwj using fun i =>
      dsPass k (S + 9 * n) (by unfold S; omega) hbnd (10 ^ k) (r i) (hr i) (by omega)
    let P (i : I) := p i + (10 ^ k - r i + w i)
    let U (i : I) := S + 1 + sumDigits (w i)
    choose t ht using fun i => dsAim n (P i) (U i) hn
    obtain ⟨a, hcard⟩ := dsFilter A n hn t
    obtain ⟨b, hb, hsb, hsb'⟩ := dsBlock n a
    let B := A.filter (fun i => ¬ t i = a)
    let R (i : I) := (b + 1) * 10 ^ k + w i
    have hR (i : I) : R i < 10 ^ (n + 1 + k) := dsRange _ _ _ _ hb (hw i)
    have hk1 : (n + 1) * d + 2 ≤ n + 1 + k := by
      rw [add_mul, one_mul]
      omega
    obtain ⟨C, hC, hs, hsol⟩ := ih (n + 1 + k) B P R hk1
      (dsShrink _ _ _ _ hc hcard) hR
    let H := C * 10 ^ (n + 1) + b
    obtain ⟨hH, hS, hT⟩ := dsGlue n d C a hC hs b hb hsb hsb'
    refine ⟨H, hH, ?_, ?_⟩
    · rw [Nat.mul_succ n d]
      exact hS.trans (by ring)
    intro i hi hp hphase
    obtain ⟨j, hj⟩ := hwj i H hS
    have hphase' := dsPhaseIter n _ j hphase
    rw [hj] at hphase'
    have hp' : P i ≡ (H + 1) * 10 ^ k + w i [MOD n] :=
      dsCarry (p i) H k (r i) (w i) n (hr i) hp
    by_cases ha : t i = a
    · refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply', hj]
      have hstep := dsPhaseStep n _ hphase'
      have he : f ((H + 1) * 10 ^ k + w i) =
          (H + 1) * 10 ^ k + w i + U i + 9 * (t i).val := by
        rw [ha, dsNext _ _ _ _ (hw i) hT]
        unfold U S H
        ring
      rw [he] at hstep ⊢
      exact ht i _ hp' hstep
    · have he : (H + 1) * 10 ^ k + w i = C * 10 ^ (n + 1 + k) + R i := by
        unfold H R
        rw [pow_add (10 : ℕ) (n + 1) k]
        ring
      rw [he] at hp' hphase'
      obtain ⟨z, hz⟩ := hsol i (Finset.mem_filter.mpr ⟨hi, ha⟩) hp' hphase'
      exact ⟨z + j, by rw [Function.iterate_add_apply, hj, he]; exact hz⟩

private theorem dsVisit (T k : ℕ) (hT : T < 10 ^ (k + k)) (m x : ℕ) (hx : 0 < x)
    (hl : x < T) (hm : T ≤ x + m) :
    ∃ j r : ℕ, r < 18 * k ∧ f^[j + 1] x = T + r := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    have hinc : x < f x := by unfold f; have := dsPos x hx; omega
    by_cases h : f x < T
    · obtain ⟨j, r, hr, he⟩ := ih (f x) (by omega) h (by omega)
      exact ⟨j + 1, r, hr, by rw [Function.iterate_succ_apply]; exact he⟩
    · have hbound := dsBound _ _ (lt_trans hl hT)
      refine ⟨0, f x - T, ?_, ?_⟩
      · unfold f at h ⊢
        omega
      · rw [Function.iterate_one]
        exact (Nat.add_sub_of_le (Nat.le_of_not_gt h)).symm

private theorem dsReturn (n : ℕ) (hn : 0 < n) : ∃ j : ℕ, n ∣ f^[j + 1] n := by
  obtain ⟨d, k, hd, hk, hc⟩ := dsSize n hn
  have hkn : n + 2 < k := by
    have := Nat.le_mul_of_pos_right (n + 1) hd
    omega
  have hw := dsWidth k (by omega)
  let A : Finset (Fin n × Fin (18 * k)) := Finset.univ
  let p (i : Fin n × Fin (18 * k)) := i.1.val
  let r (i : Fin n × Fin (18 * k)) := i.2.val
  have hr (i) : r i < 10 ^ k := lt_of_lt_of_le i.2.isLt hw
  have ha : A.card = n * (18 * k) := by simp [A]
  obtain ⟨H, hH, hs, hsol⟩ := dsPrefix n hn d k A p r hk.ge (by rw [ha]; exact hc) hr
  have hp : 0 < H := by
    by_contra! h
    have hz : sumDigits H = 0 := by simp [show H = 0 by omega, sumDigits]
    omega
  have hhi : H < 10 ^ k :=
    lt_trans hH (pow_lt_pow_right₀ (by decide : 1 < (10 : ℕ)) (by omega))
  have hT : H * 10 ^ k < 10 ^ (k + k) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hhi (by positivity)
  have hlo : n < H * 10 ^ k :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hp)
  obtain ⟨j, w, hw', hj⟩ := dsVisit _ _ hT (H * 10 ^ k) n hn hlo (by omega)
  let i : Fin n × Fin (18 * k) :=
    (⟨(H * 10 ^ k + w) % n, Nat.mod_lt _ hn⟩, ⟨w, hw'⟩)
  have hphase := dsPhaseIter n n (j + 1) ⟨0, by simp⟩
  rw [hj] at hphase
  obtain ⟨z, hz⟩ := hsol i (Finset.mem_univ i) (Nat.mod_modEq _ _) hphase
  refine ⟨z + j, ?_⟩
  rw [add_assoc, Function.iterate_add_apply, hj]
  exact hz

private theorem dsIterPos (n j : ℕ) (hn : 0 < n) : 0 < f^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.add_pos_left ih _

theorem Opn.conjecture :
    ∀ (n : ℕ), n ≠ 0 → a n ≠ 0 := by
  intro n hn
  have h := dsReturn n (by omega)
  unfold a
  rw [dif_pos h]
  exact (dsIterPos n _ (by omega)).ne'

