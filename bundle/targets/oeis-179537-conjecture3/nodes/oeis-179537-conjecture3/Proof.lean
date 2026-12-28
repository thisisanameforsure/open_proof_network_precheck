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

/-! Central binomial sum $a(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n-k}{k}^2 (-16)^k$ — imported from google-deepmind/formal-conjectures (FormalConjectures/OEIS/179537.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open OeisA179537

/- Zhi-Wei Sun, OEIS A179537. Independent proof with OpenAI Codex (GPT-6).
Prior Lean proof by Hennyrick, Left to Solve PR 7997, https://lefttosolve.com/p/OeisA179537.conjecture3 .
We used the public description for context and did not consult that implementation.
For the two-column method see Riley Sturgill, https://hexagonmath.org/pdf/2612.04000v1 ,
and for Andersen's finite identity see Sun, Lemma 4.5, https://arxiv.org/abs/1009.5375 .
Here abP and abQ keep the endpoint certificates integral by using adjacent binomials.
The proof uses neither a prime hypothesis nor division in the residue ring. -/

-- Adjacent binomial products give integral endpoint certificates for both column sums.
private def ab (x m : ℕ) : ℤ := (x.choose m : ℤ)

private theorem abPascal (x m : ℕ) : ab (x+1) (m+1) = ab x m + ab x (m+1) := by
  simp [ab,Nat.choose_succ_succ]

private theorem abSide (x m : ℕ) :
    ((x:ℤ)-m)*ab x m = ((m:ℤ)+1)*ab x (m+1) := by
  by_cases h : m ≤ x
  · have ht := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq x m)
    push_cast [h] at ht
    unfold ab
    linear_combination -ht
  · simp [ab, Nat.choose_eq_zero_of_lt (show x < m from by omega),
      Nat.choose_eq_zero_of_lt (show x < m+1 from by omega)]

private def abU (x m : ℕ) : ℤ := (ab x m)^2

private def abV (x m : ℕ) : ℤ := (2*(x : ℤ)-m+1) * (ab x m)^2

private def abP (x m : ℕ) : ℤ :=
  ((m:ℤ)+1)*(ab x (m+1))^2 + 2*((x:ℤ)-2*m-3)*ab x (m+1)*ab x (m+2)

private def abQ (x m : ℕ) : ℤ :=
  ((m:ℤ)+1)*(((m:ℤ)+2)*(ab x (m+1))^2 + (4*(x:ℤ)-6*(m+2))*(ab x (m+2))^2)

private theorem abPdiff (x m : ℕ) :
    abP x m + abP (x+1) m = ((m:ℤ)+1)*abU x m + 4*(m+2:ℤ)*abU x (m+2) := by
  have h := abSide x (m+1)
  push_cast at h
  unfold abP abU
  rw [abPascal x m, abPascal x (m+1)]
  push_cast
  linear_combination 2*(ab x m + ab x (m+1)+2*ab x (m+2))*h +
    2 * ab x (m+2)*abSide x m

private theorem abQdiff (x m : ℕ) :
    abQ x m + abQ (x+1) m = ((m:ℤ)+2)*abV x m + 4*(m+1:ℤ)*abV x (m+2) := by
  have h := abSide x (m+1)
  push_cast at h
  unfold abQ abV
  rw [abPascal x m, abPascal x (m+1)]
  push_cast
  linear_combination -2*((m:ℤ)+2)*ab x m * abSide x m +
    4*((m:ℤ)+1)*(ab x (m+1)+2*ab x (m+2))*h

private theorem abEdge (n m : ℕ) :
    (n : ℤ) ∣ ((m : ℤ)+1) * ab n (m+1) := by
  cases n with
  | zero => simp [ab]
  | succ n =>
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n m)
    push_cast at h
    refine ⟨ab n m,?_⟩
    unfold ab
    push_cast
    linear_combination -h

private theorem abEnds (n m : ℕ) : (n : ℤ) ∣ abP n m ∧ (n : ℤ) ∣ abQ n m := by
  obtain ⟨u,hu⟩ := abEdge n m
  obtain ⟨v,hv⟩ := abEdge n (m+1)
  push_cast at hv
  constructor
  · refine ⟨u*ab n (m+1) + 2*((n:ℤ)-2*m-3)*(v*ab n (m+1) - u*ab n (m+2)), ?_⟩
    unfold abP
    linear_combination ab n (m+1) * hu + 2*((n:ℤ)-2*m-3)*(ab n (m+1)*hv - ab n (m+2)*hu)
  · refine ⟨u * ((m:ℤ)+2) * ab n (m+1) +
        ((m:ℤ)+1)*(4*(ab n (m+2))^2 - 6*v*ab n (m+2)), ?_⟩
    unfold abQ
    linear_combination ((m:ℤ)+2)*ab n (m+1)*hu - 6*((m:ℤ)+1)*ab n (m+2)*hv

private def abS (n : ℕ) (f : ℕ → ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ x ∈ Finset.range n, (-1:ℤ)^x * f x m

private theorem abAlt (n : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.range n, (-1:ℤ)^x * (f x + f (x+1)) = f 0 - (-1:ℤ)^n*f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ];ring

private theorem abCol (n m : ℕ) (f p : ℕ → ℕ → ℤ) (u v : ℤ) (hz : p 0 m = 0)
    (hp : ∀ x, p x m + p (x+1) m = u*f x m + v*f x (m+2))
    (he : (n:ℤ) ∣ p n m) :
    (n : ℤ) ∣ u * abS n f m + v * abS n f (m+2) := by
  suffices h : u * abS n f m + v * abS n f (m+2) = -((-1:ℤ)^n * p n m) by
    rw [h]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right he _)
  have h := abAlt n (fun x => p x m)
  simp only [hp, hz, zero_sub] at h
  unfold abS
  rw [← h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem abMass (n m : ℕ) :
    (n : ℤ) ∣ ((m:ℤ)+1)*abS n abU m + 4*(m+2:ℤ)*abS n abU (m+2) :=
  abCol n m abU abP _ _ (by simp [abP,ab]) (fun x => abPdiff x m) (abEnds n m).1

private theorem abTilt (n m : ℕ) :
    (n : ℤ) ∣ ((m:ℤ)+2)*abS n abV m + 4*(m+1:ℤ)*abS n abV (m+2) :=
  abCol n m abV abQ _ _ (by simp [abQ,ab]) (fun x => abQdiff x m) (abEnds n m).2

private theorem abBase (n : ℕ) : (n:ℤ) ∣ abS n abV 0 := by
  have h := abAlt n (fun x => (x : ℤ))
  simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one] at h
  rw [show abS n abV 0 = -((-1:ℤ)^n*(n:ℤ)) by
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [abV, ab];ring]
  exact dvd_neg.mpr (dvd_mul_left _ _)

private def abC (j : ℕ) : ℤ := ab (2*j) j

private def abL (j i : ℕ) : ℤ := ab (j+i-1) i

private def abH (j i : ℕ) : ℤ := ab (j+i) i

private def abB (j : ℕ) : ℤ := ∑ i ∈ Finset.range j, (abL j i)^2

private def abG (j i : ℕ) : ℤ :=
  (2*(i:ℤ)+3*j) * (abH j i - abL j i)^2

private theorem abAdjacent (j i : ℕ) :
    (j : ℤ)*abH j i = ((j:ℤ)+i)*abL j i := by
  by_cases hz : j+i = 0
  · have : j = 0 := by omega
    have : i = 0 := by omega
    simp_all
  have h := Nat.choose_mul_succ_eq (j+i-1) i
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j+i), Nat.add_sub_cancel] at h
  have hu := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at hu
  unfold abH abL ab
  linear_combination -hu

private theorem abGdiff (j i : ℕ) :
    abG j (i+1)-abG j i = 2*(2*(j:ℤ)+1)*abH j i^2 - j*abL j i^2 := by
  have h : abH j (i+1) - abL j (i+1) = abH j i := by
    unfold abH abL
    rw [← Nat.add_assoc, Nat.add_sub_cancel, abPascal, add_sub_cancel_right]
  unfold abG
  rw [h]
  push_cast
  linear_combination -2*(2*abH j i-abL j i)*abAdjacent j i

private theorem abAndersen (j : ℕ) :
    8 * (2*(j:ℤ)+1) * abB (j+1) - 4*j*abB j = (21*j+8) * abC j^2 := by
  have h1 : abB (j+1) = (∑ i ∈ Finset.range j, abH j i^2) + abC j^2 := by
    have hv (i : ℕ) : abL (j+1) i = abH j i := by
      unfold abL abH
      rw [show j+1+i-1=j+i by omega]
    simp only [abB,Finset.sum_range_succ,hv,abH,abC,two_mul]
  have h0 : abG j 0 = 0 := by simp [abG,abL,abH,ab]
  have hj : 4*abG j j = 5*(j:ℤ)*abC j^2 := by
    have hh : abC j = abH j j := by simp [abC,abH,two_mul]
    rw [hh]
    unfold abG
    linear_combination 5*(3*abH j j - 2*abL j j)*abAdjacent j j
  have ht := Finset.sum_range_sub (abG j) (n:=j)
  simp_rw [abGdiff j] at ht
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, sub_zero] at ht
  rw [h1]
  unfold abB
  linear_combination 4 * ht + hj

-- Transport the tilted weight by Catalan integers. The prefix congruence holds at every cut.
private theorem abCatalan (j : ℕ) :
    ∃ c : ℤ, abC j = ((j:ℤ)+1)*c ∧ abC (j+1) = 2*(2*j+1:ℤ)*c := by
  obtain ⟨r,hr⟩ := Nat.succ_dvd_centralBinom j
  have h := Nat.succ_mul_centralBinom_succ j
  have hu : (j+1).centralBinom = 2*(2*j+1)*r := by
    apply Nat.mul_left_cancel (show 0 < j+1 by omega)
    rw [h,hr]
    ring
  exact ⟨r,by unfold abC ab; exact_mod_cast hr, by unfold abC ab; exact_mod_cast hu⟩

private theorem abScaled (n j : ℕ) :
    (n : ℤ) ∣ 2 * abC j * abS n abV (2*j) := by
  induction j with
  | zero => exact dvd_mul_of_dvd_right (abBase n) _
  | succ j ih =>
    obtain ⟨c,hc,hc'⟩ := abCatalan j
    have h := abTilt n (2*j)
    have he : 2*abC j*abS n abV (2*j) + 2*abC (j+1)*abS n abV (2*(j+1)) =
        c * (((↑(2*j:ℕ):ℤ)+2)*abS n abV (2*j) +
          4*((↑(2*j:ℕ):ℤ)+1)*abS n abV (2*j+2)) := by
      rw [hc,hc',show 2*(j+1)=2*j+2 by omega]
      push_cast
      ring
    have ha := dvd_mul_of_dvd_right h c
    rw [← he] at ha
    exact (dvd_add_right ih).mp ha

private theorem abFullTilt (n j : ℕ) :
    (n : ℤ) ∣ (-16:ℤ)^j * abC j^2 * 21 * abS n abV (2*j) := by
  cases j with
  | zero => exact dvd_mul_of_dvd_right (abBase n) _
  | succ j =>
    rw [show (-16:ℤ)^j.succ * abC j.succ^2 * 21 * abS n abV (2*j.succ) =
        ((-16:ℤ)^j * (-8) *abC j.succ *21) *
          (2*abC j.succ * abS n abV (2*j.succ)) by rw [pow_succ]; ring]
    exact dvd_mul_of_dvd_right (abScaled n j.succ) _

private def abWeight (n j : ℕ) : ℤ :=
  (-16:ℤ)^j * abC j^2 *
    ((42*(j:ℤ)+16)*abS n abU (2*j) + 21*abS n abV (2*j))

private def abBoundary (n j : ℕ) : ℤ :=
  8*(j:ℤ)*(-16:ℤ)^j * abB j * abS n abU (2*j)

private theorem abWeightedStep (n j : ℕ) :
    (n : ℤ) ∣ abWeight n j - (abBoundary n (j+1) - abBoundary n j) := by
  have h := abMass n (2*j)
  push_cast at h
  have hh := dvd_add (dvd_mul_of_dvd_right h (16*(-16:ℤ)^j * abB (j+1))) (abFullTilt n j)
  have he : abWeight n j - (abBoundary n (j+1) - abBoundary n j) =
      16*(-16:ℤ)^j * abB (j+1) * ((2*(j:ℤ)+1)*abS n abU (2*j) +
        4*(2*j+2:ℤ)*abS n abU (2*j+2)) +
      (-16:ℤ)^j*abC j^2 * 21 * abS n abV (2*j) := by
    unfold abWeight abBoundary
    rw [show 2*(j+1)=2*j+2 by omega]
    push_cast
    linear_combination -2*(-16:ℤ)^j*abS n abU (2*j)*abAndersen j
  rw [he]
  exact hh

private theorem abPrefix (n r : ℕ) :
    (n : ℤ) ∣ (∑ j ∈ Finset.range r, abWeight n j) - abBoundary n r := by
  have h := Finset.dvd_sum (s:=Finset.range r) (fun j _ => abWeightedStep n j)
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (abBoundary n)] at h
  simpa only [show abBoundary n 0 = 0 by simp [abBoundary], sub_zero] using h

-- Truncate after the last possible nonzero column, and evaluate this terminal boundary.
private theorem abExpand (x r : ℕ) (hx : x < 2*r) :
    a x = ∑ j ∈ Finset.range r, (-16:ℤ)^j * abC j^2 * abU x (2*j) := by
  unfold a
  have hw : ∀ j : ℕ,
      (x.choose j:ℤ)^2 * ((x-j).choose j : ℤ)^2 * (-16:ℤ)^j =
      (-16:ℤ)^j * abC j^2 * abU x (2*j) := by
    intro j
    have hv := congrArg (Nat.cast : ℕ → ℤ)
      (Nat.choose_mul (n:=x) (show j ≤ 2*j by omega))
    rw [show 2*j-j = j by omega] at hv
    push_cast at hv
    unfold abU abC ab
    calc
      _ = ((x.choose j:ℤ)*(x-j).choose j)^2 * (-16:ℤ)^j := by ring
      _ = _ := by rw [← hv]; ring
  simp_rw [hw]
  have h0 (j : ℕ) (hj : x < 2*j) : abU x (2*j) = 0 :=
    by simp [abU, ab, Nat.choose_eq_zero_of_lt hj]
  rcases le_total (x+1) r with h | h
  · refine Finset.sum_subset (Finset.range_mono h) ?_
    intro j _ hj
    simp only [Finset.mem_range] at hj
    rw [h0 j (by omega), mul_zero]
  · symm
    refine Finset.sum_subset (Finset.range_mono h) ?_
    intro j _ hj
    simp only [Finset.mem_range] at hj
    rw [h0 j (by omega), mul_zero]

private theorem abSumW (n j : ℕ) :
    (∑ x ∈ Finset.range n, (42 * (x:ℤ) + 37) * (-1:ℤ)^x *
      ((-16:ℤ)^j * abC j^2 * abU x (2*j))) = abWeight n j := by
  unfold abWeight abS
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold abU abV
  push_cast
  ring

theorem Opn.conjecture3 (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) := by
  let r := (n-1)/2 + 1
  have hr : n-1 < 2*r := by unfold r; omega
  have hz : abBoundary n r = 0 := by
    have hu : abS n abU (2*r) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      simp [abU,ab, Nat.choose_eq_zero_of_lt (show x < 2*r by omega)]
    rw [abBoundary, hu, mul_zero]
  have h := abPrefix n r
  rw [hz, sub_zero] at h
  convert h using 1
  simp_rw [← abSumW]
  rw [Finset.sum_comm (s:=Finset.range r)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ≤ n-1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hx)
  rw [abExpand x r (lt_of_le_of_lt hx' hr), Finset.mul_sum]
