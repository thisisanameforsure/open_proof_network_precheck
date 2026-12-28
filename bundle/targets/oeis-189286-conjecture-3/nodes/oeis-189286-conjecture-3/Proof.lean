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

/-! Normalized convolution of $\binom{6k}{3k}\binom{3k}{k}$ — imported from google-deepmind/formal-conjectures (FormalConjectures/OEIS/189286.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open OeisA189286

/- Sun, OEIS A189286. Independent formalization with OpenAI Codex (GPT-6).
Termwise integrality is known from Tom Adamczewski, https://arxiv.org/abs/2608.11941 ,
p. 15. The parity assertion was previously formalized by Yuto Nakahara and agents
(PALOMAR-2026-11-22-000013). DomTheDeveloper's Left to Solve PR 424,
https://lefttosolve.com/p/OeisA189286.conjecture_3 , proves a stronger valuation.
We consulted public descriptions and derived the Lean code independently. Here we use the original
convolution, a factorial-square normalization and a comparison modulo four. -/

-- Absence of both carries forces each residue below one sixth of its base.
private def ctT (k : ℕ) : ℕ := (3*k).centralBinom * (3*k).choose k

private def ctD (n : ℕ) : ℕ := (2*n-1) * (3*n).choose n

private def ctS (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n+1), ctT i * ctT (n-i)

private theorem ctTpos (k : ℕ) : 0 < ctT k :=
  Nat.mul_pos (Nat.centralBinom_pos _) (Nat.choose_pos (by omega))

private theorem ctDpos {n : ℕ} (hn : 0 < n) : 0 < ctD n :=
  Nat.mul_pos (by omega) (Nat.choose_pos (by omega))

private theorem ctSpos (n : ℕ) : 0 < ctS n :=
  Finset.sum_pos (fun _ _ => Nat.mul_pos (ctTpos _) (ctTpos _))
    (Finset.nonempty_range_iff.mpr (by omega))

private def ctCarry (q a b : ℕ) := if q ≤ a%q + b%q then (1 : ℕ) else 0

private theorem ctDouble {u q : ℕ} (h : 2*(u%q) < q) : (2*u)%q = 2*(u%q) := by
  rw [two_mul u,Nat.add_mod,← two_mul,Nat.mod_eq_of_lt h]

private theorem ctQuiet {q u : ℕ}
    (h : u%q + (2*u)%q < q) (h' : (3*u)%q+(3*u)%q < q) :
    6*(u%q) < q := by
  have he : (3*u)%q = u%q + (2*u)%q := by
    rw [show 3*u = u+2*u by omega,Nat.add_mod,Nat.mod_eq_of_lt h]
  rw [he] at h'
  have hh := ctDouble (show 2*(u%q) < q by omega)
  omega

private theorem ctCross {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (he : q ≤ 1+(2*n-2)%q) : (2*n)%q = 1 := by
  have h₁ := Nat.mod_lt (2*n-2) (by omega : 0 < q)
  have h₂ : (2*n-1)%q = 0 := by
    rw [show 2*n-1 = 2*n-2+1 by omega,Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<q),
      show (2*n-2)%q+1=q by omega,Nat.mod_self]
  rw [show 2*n=2*n-1+1 by omega,Nat.add_mod,h₂,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

private theorem ctSingle {q n : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (hq' : q ≠ 3) :
    ctCarry q 1 (2*n-2) + ctCarry q n (2*n) ≤ 1 := by
  have h1 := Nat.mod_lt n (by omega : 0<q)
  unfold ctCarry
  rw [Nat.mod_eq_of_lt (by omega : 1<q)]
  split_ifs with h h'
  · have hc := ctCross hn hq h
    have hh : n%q + n%q ≥ q := by omega
    have hd : (2*n)%q = n%q+n%q-q := by
      rw [two_mul n,Nat.add_mod,Nat.mod_eq_sub_mod hh,Nat.mod_eq_of_lt (by omega)]
    omega
  all_goals omega

private theorem ctLevel {q i j : ℕ} (hn : 0 < i+j) (hq : 2 ≤ q) (hq' : q ≠ 3) :
    ctCarry q 1 (2*(i+j)-2) + ctCarry q (i+j) (2*(i+j)) ≤
      (ctCarry q (3*i) (3*i) + ctCarry q i (2*i)) +
      (ctCarry q (3*j) (3*j) + ctCarry q j (2*j)) := by
  have hu := ctSingle hn hq hq'
  by_cases hi : ctCarry q (3*i) (3*i) + ctCarry q i (2*i) = 0
  · by_cases hj : ctCarry q (3*j) (3*j) + ctCarry q j (2*j) = 0
    · have hzero (a : ℕ) (h : ctCarry q (3*a) (3*a) + ctCarry q a (2*a) = 0) :
          6*(a%q)<q := by
        unfold ctCarry at h
        split_ifs at h <;> first | omega | exact ctQuiet (by omega) (by omega)
      have hi' := hzero i hi
      have hj' := hzero j hj
      have he : (i+j)%q=i%q+j%q := by rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega)]
      have hh := ctDouble (show 2*((i+j)%q)<q by omega)
      have h₀ : 1+(2*(i+j)-2)%q < q := by
        by_contra! hc
        have := ctCross hn hq hc
        omega
      rw [hi,hj]
      unfold ctCarry
      rw [Nat.mod_eq_of_lt (by omega : 1<q),if_neg h₀.not_ge,if_neg (by omega)]
    · omega
  · omega

-- Away from three, at most one denominator carry can occur on any given level.
private theorem ctKummer {p b : ℕ} [Fact p.Prime] (a c : ℕ)
    (hb : Nat.log p (c+a) < b) :
    padicValNat p ((c+a).choose a) =
      ∑ z ∈ Finset.Ico 1 b, ctCarry (p^z) a c := by
  rw [padicValNat_choose' hb,Finset.card_filter]
  rfl

private theorem ctVT {p b : ℕ} [Fact p.Prime] (i : ℕ) (hb : Nat.log p (6*i) < b) :
    padicValNat p (ctT i) = ∑ z ∈ Finset.Ico 1 b,
      (ctCarry (p^z) (3*i) (3*i) + ctCarry (p^z) i (2*i)) := by
  have h₁ := lt_of_le_of_lt (Nat.log_mono_right (by omega : 2*i+i ≤ 6*i)) hb
  have h₂ := lt_of_le_of_lt (Nat.log_mono_right (by omega : 3*i+3*i ≤ 6*i)) hb
  have he := ctKummer i (2*i) h₁
  rw [show 2*i+i=3*i by omega] at he
  unfold ctT
  rw [padicValNat.mul (Nat.centralBinom_pos _).ne' (Nat.choose_pos (by omega)).ne',
    Nat.centralBinom_eq_two_mul_choose,two_mul,ctKummer _ _ h₂,he,Finset.sum_add_distrib]

private theorem ctVD {p b n : ℕ} [Fact p.Prime] (hn : 0 < n) (hb : Nat.log p (6*n) < b) :
    padicValNat p (ctD n) = ∑ z ∈ Finset.Ico 1 b,
      (ctCarry (p^z) 1 (2*n-2) + ctCarry (p^z) n (2*n)) := by
  have h₁ := lt_of_le_of_lt (Nat.log_mono_right (by omega : 2*n-2+1 ≤ 6*n)) hb
  have h₂ := lt_of_le_of_lt (Nat.log_mono_right (by omega : 2*n+n ≤ 6*n)) hb
  have he := ctKummer 1 (2*n-2) h₁
  rw [Nat.choose_one_right,show 2*n-2+1=2*n-1 by omega] at he
  have hf := ctKummer n (2*n) h₂
  rw [show 2*n+n=3*n by omega] at hf
  unfold ctD
  rw [padicValNat.mul (by omega : 2*n-1≠0) (Nat.choose_pos (by omega)).ne',
    he,hf,Finset.sum_add_distrib]

private theorem ctGeneral {p i j : ℕ} [hp : Fact p.Prime] (hn : 0 < i+j) (hp' : p ≠ 3) :
    padicValNat p (ctD (i+j)) ≤ padicValNat p (ctT i) + padicValNat p (ctT j) := by
  let b := Nat.log p (6*(i+j))+1
  have hb : Nat.log p (6*(i+j)) < b := Nat.lt_succ_self _
  have hi := lt_of_le_of_lt (Nat.log_mono_right (by omega : 6*i ≤ 6*(i+j))) hb
  have hj := lt_of_le_of_lt (Nat.log_mono_right (by omega : 6*j ≤ 6*(i+j))) hb
  rw [ctVD hn hb,ctVT i hi,ctVT j hj,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz => ctLevel hn ?_ ?_
  · exact le_trans hp.out.two_le (Nat.le_self_pow (by
      have := (Finset.mem_Ico.mp hz).1;omega) _)
  · intro he
    have hd : p ∣ 3 := he ▸ dvd_pow_self p (show z ≠ 0 by
      have := (Finset.mem_Ico.mp hz).1;omega)
    exact hp' ((Nat.prime_three.eq_one_or_self_of_dvd p hd).resolve_left hp.out.ne_one)

-- The exceptional prime has a separate factorial certificate. Every convolution term is integral.
private theorem ctChoose {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    padicValNat p ((a+b).choose b) + padicValNat p a.factorial +
      padicValNat p b.factorial = padicValNat p (a+b).factorial := by
  have hp := (Nat.choose_pos (show b ≤ a+b by omega)).ne'
  rw [← padicValNat.mul hp (Nat.factorial_ne_zero _),
    ← padicValNat.mul (mul_ne_zero hp (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.add_choose_mul_factorial_mul_factorial]

private theorem ctCent {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p n.centralBinom + 2*padicValNat p n.factorial =
      padicValNat p (2*n).factorial := by
  have h := ctChoose (p:=p) n n
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul n]
  omega

private theorem ctCentDvd {n : ℕ} (hn : 0<n) : 2*n-1 ∣ n.centralBinom := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨c,hc⟩ := Nat.succ_dvd_centralBinom k
  have he := Nat.succ_mul_centralBinom_succ k
  rw [hc] at he
  refine ⟨2*c,?_⟩
  apply Nat.mul_left_cancel hn
  rw [he,show 2*(k+1)-1=2*k+1 by omega]
  rw [Nat.succ_eq_add_one]
  ring

private theorem ctChooseThree (n : ℕ) :
    padicValNat 3 ((3*n).choose n) + padicValNat 3 (2*n).factorial = n := by
  have h := ctChoose (p:=3) (2*n) n
  rw [show 2*n+n=3*n by omega,padicValNat_factorial_mul] at h
  omega

private theorem ctTThree (i : ℕ) :
    padicValNat 3 (ctT i) + 2*padicValNat 3 i.factorial = i := by
  have hc := ctCent (p:=3) (3*i)
  rw [show 2*(3*i)=3*(2*i) by omega,padicValNat_factorial_mul,
    padicValNat_factorial_mul] at hc
  have ht := ctChooseThree i
  unfold ctT
  rw [padicValNat.mul (Nat.centralBinom_pos _).ne' (Nat.choose_pos (by omega)).ne']
  omega

private theorem ctTriple {i j : ℕ} (hn : 0 < i+j) :
    padicValNat 3 (ctD (i+j)) ≤ padicValNat 3 (ctT i) + padicValNat 3 (ctT j) := by
  have hi := ctTThree i
  have hj := ctTThree j
  have hc := ctChooseThree (i+j)
  have hg := ctCent (p:=3) (i+j)
  have hb := ctChoose (p:=3) i j
  have hv : padicValNat 3 (2*(i+j)-1) ≤ padicValNat 3 (i+j).centralBinom := by
    obtain ⟨c,hc'⟩ := ctCentDvd hn
    have he : c ≠ 0 := by
      intro h
      exact (Nat.centralBinom_pos (i+j)).ne' (by rw [hc',h,mul_zero])
    rw [hc',padicValNat.mul (by omega : 2*(i+j)-1 ≠ 0) he]
    exact Nat.le_add_right _ _
  unfold ctD
  rw [padicValNat.mul (by omega : 2*(i+j)-1 ≠ 0) (Nat.choose_pos (by omega)).ne']
  omega

private theorem ctTermDvd {i j : ℕ} (hn : 0 < i+j) :
    ctD (i+j) ∣ ctT i * ctT j := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p z hp hd
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_dvd_iff_le (mul_ne_zero (ctTpos i).ne' (ctTpos j).ne'),
    padicValNat.mul (ctTpos i).ne' (ctTpos j).ne']
  refine le_trans ((padicValNat_dvd_iff_le (ctDpos hn).ne').mp hd) ?_
  by_cases h : p = 3
  · subst p
    exact ctTriple hn
  exact ctGeneral hn h

private theorem ctSumDvd {n : ℕ} (hn : 0 < n) : ctD n ∣ ctS n := by
  refine Finset.dvd_sum fun i hi => ?_
  have he : i+(n-i) = n := by
    have := Finset.mem_range.mp hi
    omega
  have hd := ctTermDvd (show 0 < i+(n-i) by omega)
  rwa [he] at hd

-- Remove the factorial square. The remaining product is odd and geometric modulo four.
private def ctP : ℕ → ℕ
  | 0 => 1
  | k+1 => 3 * (6*k+1) * (6*k+5) * ctP k

private theorem ctFac (k : ℕ) :
    ctT k * (3*k).factorial * (2*k).factorial * k.factorial = (6*k).factorial := by
  have h := Nat.add_choose_mul_factorial_mul_factorial (2*k) k
  rw [show 2*k+k=3*k by omega] at h
  have hh := Nat.add_choose_mul_factorial_mul_factorial (3*k) (3*k)
  rw [show 3*k+3*k=6*k by omega] at hh
  unfold ctT
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(3*k)=6*k by omega]
  calc
    _ = (6*k).choose (3*k) * (3*k).factorial *
        ((3*k).choose k * (2*k).factorial * k.factorial) := by ring
    _ = _ := by rw [h,hh]

private theorem ctStep (k : ℕ) :
    ctT (k+1)*(k+1)^2 = 12*(6*k+1)*(6*k+5)*ctT k := by
  have h := ctFac (k+1)
  rw [show 3*(k+1)=3*k+3 by omega,show 2*(k+1)=2*k+2 by omega,
    show 6*(k+1)=6*k+6 by omega] at h
  simp only [Nat.factorial_succ] at h
  rw [← ctFac k] at h

  let c := 2*(3*k+3)*(3*k+2)*(3*k+1)*(2*k+1)*
    (3*k).factorial*(2*k).factorial*k.factorial
  have hp : 0 < c := by
    have ha := Nat.factorial_pos (3*k)
    have hb := Nat.factorial_pos (2*k)
    have hc := Nat.factorial_pos k
    unfold c
    positivity
  apply Nat.mul_right_cancel hp
  unfold c
  convert h using 1 <;> ring

private theorem ctNormal (k : ℕ) :
    ctT k * k.factorial^2 = 4^k * ctP k := by
  induction k with
  | zero => simp [ctT,ctP]
  | succ k ih =>
    rw [Nat.factorial_succ,mul_pow,← mul_assoc,ctStep,mul_assoc,ih,pow_succ,ctP]
    ring

-- Moving this product across the convolution turns the parity question into a weighted Vandermonde sum.
private theorem ctRatio {n i : ℕ} (hi : i ≤ n) :
    ctT i * ctT (n-i) * ctP n = ctT n * (n.choose i ^ 2 * (ctP i * ctP (n-i))) := by
  have hf := Nat.choose_mul_factorial_mul_factorial hi
  have hx (u : ℕ) : ctT u * u.factorial^2 = 4^u * ctP u := ctNormal u
  apply Nat.mul_left_cancel (pow_pos (Nat.factorial_pos n) 2)
  calc
    _ = (ctT i*i.factorial^2) * (ctT (n-i)*(n-i).factorial^2) *
          (n.choose i)^2 * ctP n := by rw [← hf]; ring
    _ = 4^n * ctP n * ((n.choose i)^2 * (ctP i * ctP (n-i))) := by
      have hh : (4:ℕ)^n = 4^i*4^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hi]
      rw [hx,hx,hh]
      ring
    _ = _ := by rw [← hx n];ring

private def ctV (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n+1), n.choose i ^2 * (ctP i * ctP (n-i))

private theorem ctTotal (n : ℕ) : ctS n * ctP n = ctT n * ctV n := by
  unfold ctS ctV
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hi => ctRatio (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private theorem ctPmod (j : ℕ) : ctP j ≡ 3^j [MOD 4] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : 3*(6*j+1)*(6*j+5) ≡ 3 [MOD 4] := by
      rw [show 3*(6*j+1)*(6*j+5)=3+4*(27*j^2+27*j+3) by ring]
      simp [Nat.ModEq]
    rw [ctP,pow_succ']
    exact hp.mul ih

private theorem ctOddP (j : ℕ) : ¬ (2 : ℕ) ∣ ctP j := by
  intro hd
  exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow
    (((ctPmod j).dvd_iff (by decide : 2 ∣ 4)).mp hd))

private theorem ctVmod (n : ℕ) : ctV n ≡ n.centralBinom * ctP n [MOD 4] := by
  rw [Nat.centralBinom_eq_two_mul_choose,← Nat.sum_range_choose_sq,Finset.sum_mul]
  refine Nat.ModEq.sum fun i hi => Nat.ModEq.mul_left _ ?_
  have hh := (ctPmod i).mul (ctPmod (n-i))
  rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at hh
  exact hh.trans (ctPmod n).symm

private theorem ctIntegral {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ ctS n = ctD n*m ∧
      m*((2*n-1)*ctP n) = (3*n).centralBinom * ctV n := by
  obtain ⟨m,hm⟩ := ctSumDvd hn
  have hp : 0 < m := by
    by_contra! h
    have hh := ctSpos n
    rw [hm,show m=0 by omega,mul_zero] at hh
    omega
  refine ⟨m,hp,hm,?_⟩
  apply Nat.mul_left_cancel (Nat.choose_pos (show n ≤ 3*n by omega))
  have he := ctTotal n
  rw [hm,ctD,ctT] at he
  convert he using 1 <;> ring

-- A short recurrence detects exactly the binary powers via central binomial valuations.
private def ctBits (n : ℕ) : ℕ := padicValNat 2 n.centralBinom

private theorem ctBitsAdd (n : ℕ) : ctBits n + padicValNat 2 n.factorial = n := by
  have hc := ctCent (p:=2) n
  rw [padicValNat_factorial_mul] at hc
  unfold ctBits
  omega

private theorem ctDoubleBits (n : ℕ) : ctBits (2*n) = ctBits n := by
  have h₁ := ctBitsAdd n
  have h₂ := ctBitsAdd (2*n)
  rw [padicValNat_factorial_mul] at h₂
  omega

private theorem ctNextBits (n : ℕ) : ctBits (2*n+1) = ctBits n + 1 := by
  have h₁ := ctBitsAdd n
  have h₂ := ctBitsAdd (2*n+1)
  rw [padicValNat_factorial_mul_add (p:=2) n (by decide : 1<2),padicValNat_factorial_mul] at h₂
  omega

private theorem ctBitsPos {n : ℕ} (hn : 0<n) : 1 ≤ ctBits n := by
  rw [ctBits,← padicValNat_dvd_iff_le (Nat.centralBinom_pos _).ne',pow_one]
  exact Nat.two_dvd_centralBinom_of_one_le hn

private theorem ctShift (n k : ℕ) : ctBits (n*2^k) = ctBits n := by
  induction k with
  | zero => rw [pow_zero,mul_one]
  | succ k ih => rw [pow_succ',mul_left_comm,ctDoubleBits,ih]

private theorem ctSingleBit {n : ℕ} (hn : 0<n) :
    ctBits n = 1 ↔ ∃ k : ℕ, n = 2^k := by
  have hz : ctBits 0 = 0 := by have := ctBitsAdd 0;omega
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      rcases Nat.even_or_odd n with he | ho
      · obtain ⟨k,hk⟩ := he
        rw [← two_mul] at hk
        rw [hk,ctDoubleBits] at h
        obtain ⟨r,hr⟩ := ih k (by omega) (by omega) h
        exact ⟨r+1,by rw [hk,hr,pow_succ']⟩
      · obtain ⟨k,hk⟩ := ho
        rw [hk,ctNextBits] at h
        by_cases hk₀ : 0<k
        · have := ctBitsPos hk₀
          omega
        exact ⟨0,by rw [pow_zero];omega⟩
  · rintro ⟨k,rfl⟩
    have h := ctShift 1 k
    rw [one_mul] at h
    rw [h, show 1=2*0+1 by rfl,ctNextBits,hz]

private theorem ctThreeBits {n : ℕ} (hn : 0<n) :
    2 ≤ ctBits (3*n) := by
  have h := ctBitsPos (show 0<3*n by omega)
  by_contra! h'
  obtain ⟨k,hk⟩ := (ctSingleBit (show 0<3*n by omega)).mp (by omega)
  have hd : 3 ∣ 2^k := by rw [← hk]; exact dvd_mul_right _ _
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

private theorem ctThreeShift (k : ℕ) : ctBits (3*2^k) = 2 := by
  have hz : ctBits 0 = 0 := by have := ctBitsAdd 0;omega
  rw [ctShift,show 3 = 2*1+1 by rfl,ctNextBits,
    show 1 = 2*0+1 by rfl,ctNextBits,hz]

-- Only the first two divisibility levels of the weighted sum are needed.
private theorem ctPnz (n : ℕ) : ctP n ≠ 0 := by
  intro h
  exact ctOddP n (by rw [h];exact dvd_zero _)

private theorem ctVnz (n : ℕ) : ctV n ≠ 0 := by
  intro h
  have ht := ctTotal n
  rw [h,mul_zero] at ht
  exact (mul_ne_zero (ctSpos _).ne' (ctPnz _)) ht

private theorem ctVlevel (n b : ℕ) (hb : b≤2) :
    b ≤ padicValNat 2 (ctV n) ↔ b ≤ ctBits n := by
  have h := (ctVmod n).dvd_iff (show 2^b ∣ 4 from pow_dvd_pow 2 hb)
  rw [padicValNat_dvd_iff_le (ctVnz _),
    padicValNat_dvd_iff_le (mul_ne_zero (Nat.centralBinom_pos _).ne' (ctPnz _)),
    padicValNat.mul (Nat.centralBinom_pos _).ne' (ctPnz _),
    padicValNat.eq_zero_of_not_dvd (ctOddP n),add_zero] at h
  exact h

private theorem ctParity {n m : ℕ} (hn : 0<n) (hm : 0 < m)
    (he : m*((2*n-1)*ctP n) = (3*n).centralBinom * ctV n) :
    3 ≤ padicValNat 2 m ∧
      (padicValNat 2 m = 3 ↔ ∃ k : ℕ, n = 2^k) := by
  have hd : ¬ 2 ∣ (2*n-1)*ctP n := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · omega
    exact ctOddP n h
  have hq := congrArg (padicValNat 2) he
  rw [padicValNat.mul hm.ne' (mul_ne_zero (by omega : 2*n-1≠0) (ctPnz _)),
    padicValNat.eq_zero_of_not_dvd hd,add_zero,
    padicValNat.mul (Nat.centralBinom_pos _).ne' (ctVnz _)] at hq
  change padicValNat 2 m = ctBits (3*n)+padicValNat 2 (ctV n) at hq
  have h1 := ctVlevel n 1 (by decide)
  have h2 := ctVlevel n 2 (by decide)
  have hi := ctBitsPos hn
  have hj := ctThreeBits hn
  refine ⟨by omega,?_⟩
  constructor
  · intro h
    exact (ctSingleBit hn).mp (by omega)
  · intro hx
    have hp := (ctSingleBit hn).mpr hx
    obtain ⟨k,hk⟩ := hx
    have hv : ctBits (3*n) = 2 := by rw [hk,ctThreeShift]
    omega

private theorem ctOddEight {m z : ℕ} (hm : 0 < m) (hz : m = 8*z) :
    Odd (z : ℤ) ↔ padicValNat 2 m = 3 := by
  have hd := padicValNat_dvd_iff_le (p:=2) (n:=4) hm.ne'
  have he := padicValNat_dvd_iff_le (p:=2) (n:=3) hm.ne'
  norm_num at hd he
  rw [Int.odd_iff]
  omega

private theorem ctToRat {n m : ℕ} (hn : 0 < n) (hs : ctS n = ctD n*m) :
    a n = (m:ℚ) := by
  have ht (k : ℕ) : tTerm k = (ctT k:ℚ) := by
    unfold tTerm ctT
    rw [Nat.centralBinom_eq_two_mul_choose,show 2*(3*k)=6*k by omega]
  have hd : ((2*(n:ℚ)-1) * ((3*n).choose n : ℚ)) = (ctD n:ℚ) := by
    unfold ctD
    push_cast [show 1 ≤ 2*n by omega]
    rfl
  unfold a
  simp_rw [ht,hd]
  rw [div_eq_iff (by exact_mod_cast (ctDpos hn).ne'),mul_comm]
  unfold ctS at hs
  exact_mod_cast hs

theorem Opn.conjecture_3 (n : ℕ) (hn : 0 < n) :
    ∃ m : ℤ, a n = 8 * m ∧ (Odd m ↔ ∃ k : ℕ, n = 2 ^ k) := by
  obtain ⟨m,hm,hs,he⟩ := ctIntegral hn
  obtain ⟨hd,hp⟩ := ctParity hn hm he
  obtain ⟨z,hz⟩ := (padicValNat_dvd_iff_le (p:=2) hm.ne').mpr hd
  change m = 8*z at hz
  refine ⟨z,?_,(ctOddEight hm hz).trans hp⟩
  rw [ctToRat hn hs,hz]
  push_cast
  ring
