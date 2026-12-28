import Mathlib
import Nodes.«variant-c20e52fa».Context

open Filter

/-
Adapted from the Left to Solve proof by @sho-404, which uses an increasing
enumeration of {a * 2^t | 1 ≤ a ≤ ⌊log t⌋ + 1}.
Source: https://github.com/lefttosolve2/open-math-agents/blob/f6c3eb17c600801d64ea6f1b86fad080e52174c5/proofs/Bugeaud06.problem_10_6_variant_1.lean
Original submission: https://github.com/lefttosolve2/open-math-agents/pull/520
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
This adaptation replaces the logarithmic multiplier cap by the tail minimum
of an arbitrary diverging rate and proves the corresponding stronger bound.
-/

/-- Positive, nondecreasing lower envelope for the chosen rate. -/
private noncomputable def rateCap (rate : ℕ → ℕ) (t : ℕ) : ℕ :=
  max 1 (sInf (rate '' Set.Ici t))

/-- Membership predicate of the witness set. -/
private def rateSet (rate : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ a t : ℕ, 1 ≤ a ∧ a ≤ rateCap rate t ∧ x = a * 2 ^ t

private theorem rateCap_mono (rate : ℕ → ℕ) : Monotone (rateCap rate) := by
  intro s t hst
  apply max_le_max le_rfl
  have htail : (rate '' Set.Ici t).Nonempty := ⟨rate t, t, Set.mem_Ici.mpr le_rfl, rfl⟩
  obtain ⟨u, hu, heq⟩ := Nat.sInf_mem htail
  rw [← heq]
  exact Nat.sInf_le ⟨u, hst.trans hu, rfl⟩

private theorem rateCap_le_at (rate : ℕ → ℕ) {t n : ℕ}
    (htn : t ≤ n) (hn : 1 ≤ rate n) : rateCap rate t ≤ rate n :=
  max_le hn (Nat.sInf_le ⟨n, htn, rfl⟩)

private theorem rateCap_unbounded {rate : ℕ → ℕ} (hRate : Tendsto rate atTop atTop) (N : ℕ) :
    ∃ t : ℕ, N ≤ rateCap rate t := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp (tendsto_atTop.mp hRate N)
  have htail : (rate '' Set.Ici t).Nonempty := ⟨rate t, t, Set.mem_Ici.mpr le_rfl, rfl⟩
  obtain ⟨u, hu, heq⟩ := Nat.sInf_mem htail
  have hmin : N ≤ sInf (rate '' Set.Ici t) := by
    rw [← heq]
    exact ht u hu
  exact ⟨t, hmin.trans (le_max_right _ _)⟩

private theorem rate_pow_mem (rate : ℕ → ℕ) (t : ℕ) : rateSet rate (2 ^ t) :=
  ⟨1, t, le_rfl, le_max_left _ _, by ring⟩

private theorem rateSet_infinite (rate : ℕ → ℕ) : (Set.ofPred (rateSet rate)).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun t : ℕ => 2 ^ t)
    (Nat.pow_right_injective le_rfl) (rate_pow_mem rate)

/-- Enumerate the witness set in increasing order. -/
private noncomputable def rateSeq (rate : ℕ → ℕ) (n : ℕ) : ℕ := Nat.nth (rateSet rate) n

private theorem rateSeq_mem (rate : ℕ → ℕ) (n : ℕ) : rateSet rate (rateSeq rate n) :=
  Nat.nth_mem_of_infinite (rateSet_infinite rate) n

private theorem rateSeq_strictMono (rate : ℕ → ℕ) : StrictMono (rateSeq rate) :=
  Nat.nth_strictMono (rateSet_infinite rate)

private theorem rateSeq_pos (rate : ℕ → ℕ) (n : ℕ) : 0 < rateSeq rate n := by
  obtain ⟨a, t, ha, _, hx⟩ := rateSeq_mem rate n
  rw [hx]
  exact Nat.mul_pos (by omega) (pow_pos Nat.zero_lt_two _)

private theorem rateSeq_le_pow (rate : ℕ → ℕ) (n : ℕ) : rateSeq rate n ≤ 2 ^ n := by
  induction n with
  | zero =>
    unfold rateSeq
    rw [Nat.nth_zero]
    exact Nat.sInf_le (rate_pow_mem rate 0)
  | succ n ih =>
    by_contra h
    push Not at h
    have h1 : 2 ^ (n + 1) ≤ rateSeq rate n := Nat.le_nth_of_lt_nth_succ h (rate_pow_mem rate (n + 1))
    have h2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
    omega

/-- Any two elements `x < y` of the set satisfy `x ≤ rateCap rate t * (y - x)`. -/
private theorem rate_gap (rate : ℕ → ℕ) {a t b u : ℕ} (hat : a ≤ rateCap rate t) (hbu : b ≤ rateCap rate u)
    (h : a * 2 ^ t < b * 2 ^ u) : a * 2 ^ t ≤ rateCap rate t * (b * 2 ^ u - a * 2 ^ t) := by
  rcases le_total t u with htu | hut
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le htu
    have h' : a * 2 ^ t < (b * 2 ^ e) * 2 ^ t := by rw [pow_add] at h; nlinarith
    have h1 : a < b * 2 ^ e := Nat.lt_of_mul_lt_mul_right h'
    have h2 : (a + 1) * 2 ^ t ≤ (b * 2 ^ e) * 2 ^ t := Nat.mul_le_mul_right _ h1
    have h3 : b * 2 ^ (t + e) = (b * 2 ^ e) * 2 ^ t := by rw [pow_add]; ring
    have h4 : 2 ^ t ≤ b * 2 ^ (t + e) - a * 2 ^ t := by
      rw [h3]; rw [Nat.add_mul] at h2; omega
    calc a * 2 ^ t ≤ rateCap rate t * 2 ^ t := Nat.mul_le_mul_right _ hat
      _ ≤ rateCap rate t * (b * 2 ^ (t + e) - a * 2 ^ t) := Nat.mul_le_mul_left _ h4
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hut
    have h3 : a * 2 ^ (u + e) = (a * 2 ^ e) * 2 ^ u := by rw [pow_add]; ring
    have h' : (a * 2 ^ e) * 2 ^ u < b * 2 ^ u := by rw [← h3]; exact h
    have h1 : a * 2 ^ e < b := Nat.lt_of_mul_lt_mul_right h'
    have h2 : (a * 2 ^ e + 1) * 2 ^ u ≤ b * 2 ^ u := Nat.mul_le_mul_right _ h1
    have h4 : 2 ^ u ≤ b * 2 ^ u - a * 2 ^ (u + e) := by
      rw [h3]; rw [Nat.add_mul] at h2; omega
    have hAA : rateCap rate u ≤ rateCap rate (u + e) := rateCap_mono rate (Nat.le_add_right u e)
    calc a * 2 ^ (u + e) ≤ b * 2 ^ u := h.le
      _ ≤ rateCap rate (u + e) * 2 ^ u := Nat.mul_le_mul_right _ (hbu.trans hAA)
      _ ≤ rateCap rate (u + e) * (b * 2 ^ u - a * 2 ^ (u + e)) := Nat.mul_le_mul_left _ h4

private theorem rateSeq_growth (rate : ℕ → ℕ) (hRate : Tendsto rate atTop atTop) :
    ∀ᶠ n in atTop, (rate n + 1) * rateSeq rate n ≤ rate n * rateSeq rate (n + 1) := by
  filter_upwards [tendsto_atTop.mp hRate 1] with n hn
  obtain ⟨a, t, ha, hat, hx⟩ := rateSeq_mem rate n
  obtain ⟨b, u, _, hbu, hy⟩ := rateSeq_mem rate (n + 1)
  have hlt : rateSeq rate n < rateSeq rate (n + 1) :=
    rateSeq_strictMono rate (Nat.lt_succ_self n)
  have hg := rate_gap rate hat hbu (by rw [← hx, ← hy]; exact hlt)
  rw [← hx, ← hy] at hg
  have ht_le_n : t ≤ n := by
    have hpow : 2 ^ t ≤ rateSeq rate n := by rw [hx]; exact Nat.le_mul_of_pos_left _ ha
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (hpow.trans (rateSeq_le_pow rate n))
  have hcap := rateCap_le_at rate ht_le_n hn
  have hgap := hg.trans (Nat.mul_le_mul_right _ hcap)
  have hsplit : rateSeq rate n + (rateSeq rate (n + 1) - rateSeq rate n) =
      rateSeq rate (n + 1) := Nat.add_sub_of_le hlt.le
  calc
    (rate n + 1) * rateSeq rate n = rate n * rateSeq rate n + rateSeq rate n := by
      rw [Nat.add_mul, Nat.one_mul]
    _ ≤ rate n * rateSeq rate n + rate n * (rateSeq rate (n + 1) - rateSeq rate n) :=
      Nat.add_le_add_left hgap _
    _ = rate n * rateSeq rate (n + 1) := by rw [← Nat.mul_add, hsplit]

/-- Multiples of a step `d` in `[ε/2, ε)` come within `ε` of any target modulo one. -/
private theorem rate_approximate_step {d ε : ℝ} (hd : ε / 2 ≤ d) (hdε : d < ε) (hε1 : ε ≤ 1) (hε : 0 < ε) (y : ℝ) :
    ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ 4 / ε ∧ ∃ k : ℤ, |j * d - y - k| < ε := by
  have hd0 : 0 < d := by linarith
  have hz1 : 1 ≤ Int.fract y + 1 := by linarith [Int.fract_nonneg y]
  have hz2 : Int.fract y + 1 < 2 := by linarith [Int.fract_lt_one y]
  have hq0 : 0 ≤ (Int.fract y + 1) / d := div_nonneg (by linarith) hd0.le
  have hj1 : (⌊(Int.fract y + 1) / d⌋₊ : ℝ) ≤ (Int.fract y + 1) / d := Nat.floor_le hq0
  have hj2 : (Int.fract y + 1) / d < (⌊(Int.fract y + 1) / d⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hd0] at hj1
  rw [div_lt_iff₀ hd0] at hj2
  refine ⟨⌊(Int.fract y + 1) / d⌋₊, ?_, ?_, 1 - ⌊y⌋, ?_⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ hd0]
    push_cast
    linarith
  · have h1 : (Int.fract y + 1) / d ≤ 4 / ε := by
      rw [div_le_div_iff₀ hd0 hε]
      nlinarith
    exact (Nat.floor_le hq0).trans h1
  · have hy : (⌊y⌋ : ℝ) + Int.fract y = y := Int.floor_add_fract y
    push_cast
    rw [abs_lt]
    constructor <;> linarith

/-- The Diophantine core: the set comes within `ε` of every target modulo one. -/
private theorem rate_dense_core (rate : ℕ → ℕ) (hRate : Tendsto rate atTop atTop) (ξ : ℝ) (hξ : Irrational ξ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y : ℝ) :
    ∃ x : ℕ, rateSet rate x ∧ ∃ k : ℤ, |ξ * (x : ℝ) - y - k| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 / ε)
  have h4 : (4 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
  have hNε : 4 ≤ (N : ℝ) * ε := by rw [div_le_iff₀ hε] at hN; exact hN
  have hNpos : 0 < N := by exact_mod_cast (by linarith : (0 : ℝ) < N)
  obtain ⟨t0, ht0⟩ := rateCap_unbounded hRate (N * N)
  obtain ⟨p, q, hq0, hqN, hpq⟩ := Real.exists_int_int_abs_mul_sub_le ((2 : ℝ) ^ t0 * ξ) hNpos
  lift q to ℕ using hq0.le
  have hq0' : 0 < q := by exact_mod_cast hq0
  have hqN' : q ≤ N := by exact_mod_cast hqN
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (q : ℝ) * ((2 : ℝ) ^ t0 * ξ) - p := ⟨_, rfl⟩
  have hγ0 : γ ≠ 0 := by
    have hirr : Irrational (((q : ℤ) : ℝ) * (((2 ^ t0 : ℕ) : ℝ) * ξ) - ((p : ℤ) : ℝ)) :=
      ((hξ.natCast_mul (m := 2 ^ t0) (by positivity)).intCast_mul
        (m := (q : ℤ)) (by exact_mod_cast hq0'.ne')).sub_intCast p
    intro h
    apply hirr.ne_zero
    rw [← h, hγ]
    push_cast
    ring
  have hγε : |γ| < ε := by
    have h1 : |γ| ≤ 1 / ((N : ℝ) + 1) := by rw [hγ]; exact_mod_cast hpq
    have h2 : 1 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hγpos : 0 < |γ| := abs_pos.2 hγ0
  have hex : ∃ s : ℕ, ε / 2 ≤ 2 ^ s * |γ| := by
    obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (ε / 2 / |γ|) (one_lt_two)
    rw [div_lt_iff₀ hγpos] at hs
    exact ⟨s, hs.le⟩
  classical
  obtain ⟨s, hs1, hmin⟩ : ∃ s : ℕ, ε / 2 ≤ 2 ^ s * |γ| ∧ ∀ r < s, ¬ (ε / 2 ≤ 2 ^ r * |γ|) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
  have hs2 : 2 ^ s * |γ| < ε := by
    cases s with
    | zero => simpa using hγε
    | succ r =>
      have := hmin r (Nat.lt_succ_self r)
      push Not at this
      rw [pow_succ]
      linarith
  have key : ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ 4 / ε ∧ ∃ k : ℤ, |j * (2 ^ s * γ) - y - k| < ε := by
    rcases lt_or_gt_of_ne hγ0 with hneg | hpos
    · obtain ⟨j, hj1, hj2, k, hk⟩ := rate_approximate_step hs1 hs2 hε1 hε (-y)
      refine ⟨j, hj1, hj2, -k, ?_⟩
      rw [abs_of_neg hneg] at hk
      rw [← abs_neg]
      convert hk using 2
      push_cast
      ring
    · obtain ⟨j, hj1, hj2, k, hk⟩ := rate_approximate_step hs1 hs2 hε1 hε y
      refine ⟨j, hj1, hj2, k, ?_⟩
      rw [abs_of_pos hpos] at hk
      exact hk
  obtain ⟨j, hj1, hj2, k, hk⟩ := key
  have hjN : j ≤ N := by exact_mod_cast hj2.trans hN
  refine ⟨(j * q) * 2 ^ (t0 + s), ⟨j * q, t0 + s, Nat.mul_pos hj1 hq0', ?_, rfl⟩,
    k + j * 2 ^ s * p, ?_⟩
  · exact (Nat.mul_le_mul hjN hqN').trans (ht0.trans (rateCap_mono rate (Nat.le_add_right t0 s)))
  · convert hk using 2
    rw [hγ]
    push_cast
    ring

private theorem rateSeq_dense (rate : ℕ → ℕ) (hRate : Tendsto rate atTop atTop) (ξ : ℝ) (hξ : Irrational ξ) :
    Dense (Set.range fun n => (↑(ξ * rateSeq rate n) : AddCircle (1 : ℝ))) := by
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x, hx, k, hk⟩ := rate_dense_core rate hRate ξ hξ (lt_min hr one_pos) (min_le_right _ _) y
  obtain ⟨n, hn⟩ : ∃ n, rateSeq rate n = x := by
    have hmem : x ∈ Set.range (Nat.nth (rateSet rate)) := by
      rw [Nat.range_nth_of_infinite (rateSet_infinite rate)]
      exact hx
    exact hmem
  subst hn
  refine ⟨_, ?_, ⟨n, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖((ξ * (rateSeq rate n : ℝ) - y : ℝ) : AddCircle (1 : ℝ))‖ ≤ |ξ * (rateSeq rate n : ℝ) - y - k| := by
    have h1 : ‖((ξ * (rateSeq rate n : ℝ) - y : ℝ) : UnitAddCircle)‖ = _ := UnitAddCircle.norm_eq
    exact h1.le.trans (round_le _ k)
  have h2 : ‖((ξ * (rateSeq rate n : ℝ) - y : ℝ) : AddCircle (1 : ℝ))‖ < r :=
    hnorm.trans_lt (hk.trans_le (min_le_left _ _))
  exact h2

/-- For every rate tending to infinity there is an increasing sequence of
positive integers that is dense modulo one after multiplication by any
irrational, with consecutive ratios eventually at least `1 + 1 / rate n`.
The inequality is stated after multiplication by `rate n * m n`. -/
theorem Opn.bugeaud_arbitrary_diverging_rate :
    ∀ rate : ℕ → ℕ, Tendsto rate atTop atTop →
      ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, 0 < m n) ∧
        (∀ᶠ n in atTop, (rate n + 1) * m n ≤ rate n * m (n + 1)) ∧
        ∀ ξ : ℝ, Irrational ξ →
          Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ))) := by
  intro rate hRate
  exact ⟨rateSeq rate, rateSeq_strictMono rate, rateSeq_pos rate,
    rateSeq_growth rate hRate, rateSeq_dense rate hRate⟩
