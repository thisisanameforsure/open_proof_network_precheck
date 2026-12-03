import Mathlib
import Nodes.«variant-1188eb44».Context

private lemma e3_coprime_sum (f : ℕ → ℝ) (Q a : ℕ) (ha : 0 < a) (h : Nat.Coprime Q a) :
    ∑ m ∈ Finset.range a, f (Q * m % a) = ∑ i ∈ Finset.range a, f i := by
  have himg : (Finset.range a).image (fun m => Q * m % a) = Finset.range a := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ ha)
    · rw [Finset.card_image_of_injOn]
      intro x hx y hy hxy
      have hx' : x < a := by simpa using hx
      have hy' : y < a := by simpa using hy
      have h1 : Q * x ≡ Q * y [MOD a] := hxy
      have h2 : x ≡ y [MOD a] := Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.Coprime, Nat.gcd_comm] using h) h1
      exact Nat.ModEq.eq_of_lt_of_lt h2 hx' hy'
  have hinj : Set.InjOn (fun m => Q * m % a) (Finset.range a : Set ℕ) := by
    apply Finset.injOn_of_card_image_eq
    rw [himg]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

private lemma e3_periodic_sum (f : ℕ → ℝ) (a g : ℕ) (hf : ∀ m, f (m + a) = f m) :
    ∑ m ∈ Finset.range (g * a), f m = g * ∑ m ∈ Finset.range a, f m := by
  have hf' : ∀ k m, f (k * a + m) = f m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih => intro m; rw [show (k + 1) * a + m = (k * a + m) + a by ring, hf, ih]
  induction g with
  | zero => simp
  | succ g ih =>
    rw [show (g + 1) * a = g * a + a by ring, Finset.sum_range_add, ih]
    simp only [hf']
    push_cast; ring

private lemma e3_block (Q a : ℕ) (ha : 0 < a) :
    ∑ m ∈ Finset.range a, (2 : ℝ) ^ (Q * m % a) ≤ 2 ^ a := by
  obtain ⟨g, Q', a', hg, hc, hQ, haa⟩ := Nat.exists_coprime' (m := Q) (n := a) (Nat.gcd_pos_of_pos_right Q ha)
  have ha' : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · subst h; simp at haa; omega
    · exact h
  have hstep : ∀ m, Q * m % a = g * (Q' * m % a') := by
    intro m
    rw [hQ, haa, show Q' * g * m = g * (Q' * m) by ring, show a' * g = g * a' by ring, Nat.mul_mod_mul_left]
  have hper := e3_periodic_sum (fun m => (2 : ℝ) ^ (g * (Q' * m % a'))) a' g (by
    intro m
    simp [Nat.mul_add])
  have hcs := e3_coprime_sum (fun i => (2 : ℝ) ^ (g * i)) Q' a' ha' hc
  have h1 : ∑ m ∈ Finset.range a, (2 : ℝ) ^ (Q * m % a) = g * ∑ i ∈ Finset.range a', ((2 : ℝ) ^ g) ^ i := by
    simp only [hstep]
    rw [show a = g * a' by rw [haa]; ring, hper, hcs]
    simp only [pow_mul]
  rw [h1]
  have hgeo := mul_geom_sum ((2 : ℝ) ^ g) a'
  have hgle : (g : ℝ) ≤ 2 ^ g - 1 := by
    have : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
    have h2 : ((g + 1 : ℕ) : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2; linarith
  have hnn : 0 ≤ ∑ i ∈ Finset.range a', ((2 : ℝ) ^ g) ^ i := Finset.sum_nonneg (fun i _ => by positivity)
  calc (g : ℝ) * ∑ i ∈ Finset.range a', ((2 : ℝ) ^ g) ^ i
      ≤ (2 ^ g - 1) * ∑ i ∈ Finset.range a', ((2 : ℝ) ^ g) ^ i := mul_le_mul_of_nonneg_right hgle hnn
    _ = ((2 : ℝ) ^ g) ^ a' - 1 := hgeo
    _ ≤ 2 ^ a := by rw [haa, ← pow_mul, show a' * g = g * a' by ring]; linarith

/-- sum over `m < M` -/
private lemma e3_window (Q a M : ℕ) (ha : 0 < a) :
    ∑ m ∈ Finset.range M, (2 : ℝ) ^ (Q * m % a) ≤ ((M : ℝ) / a + 1) * 2 ^ a := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hM : M ≤ (M / a + 1) * a := by
    have := Nat.lt_div_mul_add (a := M) ha
    nlinarith
  have hsub : Finset.range M ⊆ Finset.range ((M / a + 1) * a) := by
    intro x hx; simp only [Finset.mem_range] at *; omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => (2 : ℝ) ^ (Q * m % a)) hsub
    (fun i _ _ => by positivity)
  have h2 := e3_periodic_sum (fun m => (2 : ℝ) ^ (Q * m % a)) a (M / a + 1) (by
    intro m; simp [Nat.mul_add])
  have h3 := e3_block Q a ha
  have h4 : ((M / a + 1 : ℕ) : ℝ) ≤ (M : ℝ) / a + 1 := by
    push_cast
    have := Nat.cast_div_le (α := ℝ) (m := M) (n := a)
    linarith
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ ((M / a + 1 : ℕ) : ℝ) * 2 ^ a := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)

private noncomputable def e3_x (a N : ℕ) : ℝ := ((2 : ℝ) ^ (N % a) - 1) / (2 ^ a - 1)

private lemma e3_two_pow_gt (a : ℕ) (ha : 0 < a) : (1 : ℝ) < 2 ^ a :=
  one_lt_pow₀ (by norm_num) (by omega)

private lemma e3_x_nonneg (a N : ℕ) (ha : 0 < a) : 0 ≤ e3_x a N := by
  have h1 := e3_two_pow_gt a ha
  have h2 : (1 : ℝ) ≤ 2 ^ (N % a) := one_le_pow₀ (by norm_num)
  exact div_nonneg (by linarith) (by linarith)

private lemma e3_x_le (a N : ℕ) (ha : 0 < a) : e3_x a N ≤ 2 ^ (N % a) / 2 ^ a := by
  have h1 := e3_two_pow_gt a ha
  have h2 : (2 : ℝ) ^ (N % a) ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ ha).le
  unfold e3_x
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma e3_x_zero (a N : ℕ) (h : a ∣ N) : e3_x a N = 0 := by
  unfold e3_x
  rw [Nat.mod_eq_zero_of_dvd h]; simp

private lemma e3_sum_le (Q a M : ℕ) (ha : 0 < a) :
    ∑ m ∈ Finset.range M, e3_x a (Q * (m + 1)) ≤ ((M : ℝ) + 1) / a + 1 := by
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  have hw := e3_window Q a (M + 1) ha
  rw [Finset.sum_range_succ'] at hw
  have h0 : (0 : ℝ) ≤ 2 ^ (Q * 0 % a) := by positivity
  push_cast at hw
  calc _ ≤ ∑ m ∈ Finset.range M, (2 : ℝ) ^ (Q * (m + 1) % a) / 2 ^ a :=
        Finset.sum_le_sum (fun m _ => e3_x_le a _ ha)
    _ = (∑ m ∈ Finset.range M, (2 : ℝ) ^ (Q * (m + 1) % a)) / 2 ^ a := by rw [Finset.sum_div]
    _ ≤ _ := by rw [div_le_iff₀ h2]; linarith

private lemma e3_small (Q a M : ℕ) (ha : 0 < a) (haM : a ≤ M) :
    ∑ m ∈ Finset.range M, e3_x a (Q * (m + 1)) ≤ M * (3 * (1 / (a : ℝ))) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haM' : (a : ℝ) ≤ M := by exact_mod_cast haM
  refine (e3_sum_le Q a M ha).trans ?_
  rw [show (M : ℝ) * (3 * (1 / (a : ℝ))) = 3 * M / a by ring, div_add_one (by linarith),
    div_le_div_iff_of_pos_right (by linarith)]
  linarith

private lemma e3_large (Q a M : ℕ) (ha : 0 < a) (hQ : 0 < Q) (hM : 0 < M) :
    ∑ m ∈ Finset.range M, e3_x a (Q * (m + 1)) ≤ M * ((2 * Q + 2) * (1 / (a : ℝ))) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases le_or_gt a (2 * Q * M) with h | h
  · have h' : (a : ℝ) ≤ 2 * Q * M := by exact_mod_cast h
    refine (e3_sum_le Q a M ha).trans ?_
    rw [show (M : ℝ) * ((2 * Q + 2) * (1 / (a : ℝ))) = (2 * Q * M + 2 * M) / a by ring,
      div_add_one (by linarith), div_le_div_iff_of_pos_right (by linarith)]
    linarith
  · have hterm : ∀ m ∈ Finset.range M, e3_x a (Q * (m + 1)) ≤ 2 / a := by
      intro m hm
      have hm' : m + 1 ≤ M := Finset.mem_range.mp hm
      have hN : Q * (m + 1) ≤ Q * M := Nat.mul_le_mul_left _ hm'
      have hN2 : 2 * (Q * (m + 1)) < a := by nlinarith
      refine (e3_x_le a _ ha).trans ?_
      rw [Nat.mod_eq_of_lt (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, a = Q * (m + 1) + k := ⟨a - Q * (m + 1), by omega⟩
      have hk2 : a ≤ 2 * 2 ^ k := by
        have := (Nat.lt_two_pow_self : k < 2 ^ k)
        omega
      have hk3 : (a : ℝ) ≤ 2 * 2 ^ k := by exact_mod_cast hk2
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      calc (2 : ℝ) ^ (Q * (m + 1)) * a ≤ 2 ^ (Q * (m + 1)) * (2 * 2 ^ k) :=
            mul_le_mul_of_nonneg_left hk3 (by positivity)
        _ = 2 * 2 ^ a := by conv_rhs => rw [hk, pow_add]
                            ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [show (2 * (Q : ℝ) + 2) * (1 / (a : ℝ)) = (2 * Q + 2) / a by ring,
      div_le_div_iff_of_pos_right (by linarith)]
    linarith

private lemma e3_tail (A : Set ℕ) (f : A → ℝ) (hf : Summable f) (e : ℝ) (he : 0 < e) :
    ∃ F : Finset A, ∑' a : A, Set.indicator ((F : Set A)ᶜ) f a < e := by
  have h := tendsto_tsum_compl_atTop_zero f
  have h2 := (h.eventually (gt_mem_nhds he)).exists
  obtain ⟨F, hF⟩ := h2
  refine ⟨F, ?_⟩
  rw [← tsum_subtype]
  exact hF

private lemma e3_x_summable (A : Set ℕ) (h0 : 0 ∉ A)
    (hA : Summable (fun a : A => (1 : ℝ) / ((2 : ℝ) ^ (a : ℕ) - 1))) (N : ℕ) :
    Summable (fun a : A => e3_x a N) := by
  refine Summable.of_nonneg_of_le (fun a => e3_x_nonneg a N ?_) (fun a => ?_) (hA.mul_left ((2 : ℝ) ^ N))
  · exact Nat.pos_of_ne_zero (fun h => h0 (h ▸ a.2))
  · have ha : 0 < (a : ℕ) := Nat.pos_of_ne_zero (fun h => h0 (h ▸ a.2))
    have h1 := e3_two_pow_gt a ha
    have h2 : (2 : ℝ) ^ (N % (a : ℕ)) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (Nat.mod_le _ _)
    unfold e3_x
    rw [mul_one_div, div_le_div_iff_of_pos_right (by linarith)]
    linarith

/-- some displacement is small -/
private lemma e3_exists_small (A : Set ℕ) (h0 : 0 ∉ A)
    (hs : Summable (fun a : A => (1 : ℝ) / ((a : ℕ) : ℝ)))
    (hA : Summable (fun a : A => (1 : ℝ) / ((2 : ℝ) ^ (a : ℕ) - 1))) (d : ℝ) (hd : 0 < d) :
    ∃ N : ℕ, 0 < N ∧ ∑' a : A, e3_x a N < d := by
  have hpos : ∀ a : A, 0 < (a : ℕ) := fun a => Nat.pos_of_ne_zero (fun h => h0 (h ▸ a.2))
  set f : A → ℝ := fun a => (1 : ℝ) / ((a : ℕ) : ℝ) with hfdef
  have hf0 : ∀ a, 0 ≤ f a := fun a => by simp only [hfdef]; positivity
  obtain ⟨F1, hF1⟩ := e3_tail A f hs (d / 6) (by linarith)
  set Q : ℕ := ∏ a ∈ F1, (a : ℕ) with hQdef
  have hQ : 0 < Q := Finset.prod_pos (fun a _ => hpos a)
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  obtain ⟨F2, hF2⟩ := e3_tail A f hs (d / (2 * (2 * Q + 2))) (by positivity)
  set M : ℕ := ∑ a ∈ F2, (a : ℕ) + 1 with hMdef
  have hM : 0 < M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hFM : ∀ a ∈ F2, (a : ℕ) ≤ M := by
    intro a ha
    have := Finset.single_le_sum (f := fun a : A => (a : ℕ)) (fun _ _ => Nat.zero_le _) ha
    omega
  set g1 : A → ℝ := Set.indicator ((F1 : Set A)ᶜ) f with hg1
  set g2 : A → ℝ := Set.indicator ((F2 : Set A)ᶜ) f with hg2
  have hg1s : Summable g1 := hs.indicator _
  have hg2s : Summable g2 := hs.indicator _
  have hg1n : ∀ a, 0 ≤ g1 a := fun a => Set.indicator_nonneg (fun a _ => hf0 a) a
  have hg2n : ∀ a, 0 ≤ g2 a := fun a => Set.indicator_nonneg (fun a _ => hf0 a) a
  have key : ∀ a : A, ∑ m ∈ Finset.range M, e3_x a (Q * (m + 1)) ≤ M * (3 * g1 a + (2 * Q + 2) * g2 a) := by
    intro a
    by_cases h1 : a ∈ F1
    · have hdiv : (a : ℕ) ∣ Q := Finset.dvd_prod_of_mem (fun a : A => (a : ℕ)) h1
      have hz : ∑ m ∈ Finset.range M, e3_x a (Q * (m + 1)) = 0 :=
        Finset.sum_eq_zero (fun m _ => e3_x_zero _ _ (Dvd.dvd.mul_right hdiv _))
      rw [hz]
      have := hg1n a
      have := hg2n a
      positivity
    · have e1 : g1 a = f a := Set.indicator_of_mem (by simpa using h1) f
      by_cases h2 : a ∈ F2
      · have := e3_small Q a M (hpos a) (hFM a h2)
        have h3 := hg2n a
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        rw [e1]
        have : 0 ≤ (2 * (Q : ℝ) + 2) * g2 a := by positivity
        simp only [hfdef]; linarith
      · have e2 : g2 a = f a := Set.indicator_of_mem (by simpa using h2) f
        have := e3_large Q a M (hpos a) hQ hM
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        rw [e1, e2]
        have h3 := hf0 a
        simp only [hfdef] at h3 ⊢; linarith
  have hxs : ∀ m ∈ Finset.range M, Summable (fun a : A => e3_x a (Q * (m + 1))) :=
    fun m _ => e3_x_summable A h0 hA _
  have hsw : ∑ m ∈ Finset.range M, ∑' a : A, e3_x a (Q * (m + 1)) =
      ∑' a : A, ∑ m ∈ Finset.range M, e3_x a (Q * (m + 1)) := (Summable.tsum_finsetSum hxs).symm
  have hRs : Summable (fun a : A => (M : ℝ) * (3 * g1 a + (2 * Q + 2) * g2 a)) :=
    ((hg1s.mul_left 3).add (hg2s.mul_left (2 * (Q : ℝ) + 2))).mul_left _
  have hle : ∑' a : A, ∑ m ∈ Finset.range M, e3_x a (Q * (m + 1)) ≤
      M * (3 * ∑' a, g1 a + (2 * Q + 2) * ∑' a, g2 a) := by
    refine (Summable.tsum_le_tsum key (summable_sum hxs) hRs).trans (le_of_eq ?_)
    rw [tsum_mul_left, Summable.tsum_add (hg1s.mul_left 3) (hg2s.mul_left _), tsum_mul_left, tsum_mul_left]
  have hfin : 3 * ∑' a, g1 a + (2 * (Q : ℝ) + 2) * ∑' a, g2 a < d := by
    have h4 : (2 * (Q : ℝ) + 2) * ∑' a, g2 a < d / 2 := by
      have := mul_lt_mul_of_pos_left hF2 (show (0 : ℝ) < 2 * Q + 2 by linarith)
      refine this.trans_eq ?_
      field_simp
    linarith
  by_contra hcon
  push_neg at hcon
  have hge : (M : ℝ) * d ≤ ∑ m ∈ Finset.range M, ∑' a : A, e3_x a (Q * (m + 1)) := by
    have := Finset.card_nsmul_le_sum (Finset.range M) (fun m => ∑' a : A, e3_x a (Q * (m + 1))) d
      (fun m _ => hcon _ (Nat.mul_pos hQ (Nat.succ_pos m)))
    simpa using this
  have := mul_lt_mul_of_pos_left hfin (show (0 : ℝ) < M by linarith)
  linarith

private lemma e3_decomp (a N : ℕ) (ha : 0 < a) :
    e3_x a N = (2 ^ N - 1) * (1 / ((2 : ℝ) ^ a - 1)) -
      ((2 ^ (N % a) * ∑ i ∈ Finset.range (N / a), (2 ^ a) ^ i : ℕ) : ℝ) := by
  have h1 := e3_two_pow_gt a ha
  have hne : (2 : ℝ) ^ a - 1 ≠ 0 := by linarith
  have hgeo := mul_geom_sum ((2 : ℝ) ^ a) (N / a)
  have hN : (2 : ℝ) ^ N = 2 ^ (N % a) * ((2 : ℝ) ^ a) ^ (N / a) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  unfold e3_x
  push_cast
  rw [mul_one_div, eq_sub_iff_add_eq, div_add' _ _ _ hne, div_left_inj' hne, hN]
  linear_combination (2 : ℝ) ^ (N % a) * hgeo

/-- the displacement is at least `1/q` -/
private lemma e3_lower (A : Set ℕ) (h0 : 0 ∉ A) (hinf : A.Infinite)
    (hA : Summable (fun a : A => (1 : ℝ) / ((2 : ℝ) ^ (a : ℕ) - 1))) (r : ℚ)
    (hr : ∑' a : A, (1 : ℝ) / ((2 : ℝ) ^ (a : ℕ) - 1) = r) (N : ℕ) (hN : 0 < N) :
    1 / (r.den : ℝ) ≤ ∑' a : A, e3_x a N := by
  have hpos : ∀ a : A, 0 < (a : ℕ) := fun a => Nat.pos_of_ne_zero (fun h => h0 (h ▸ a.2))
  have hxs := e3_x_summable A h0 hA N
  set J : A → ℕ := fun a => 2 ^ (N % (a : ℕ)) * ∑ i ∈ Finset.range (N / (a : ℕ)), (2 ^ (a : ℕ)) ^ i with hJ
  have hfin : {a : A | (a : ℕ) ≤ N}.Finite :=
    (Set.finite_Iic N).preimage Subtype.val_injective.injOn
  have hJ0 : ∀ a ∉ hfin.toFinset, ((J a : ℕ) : ℝ) = 0 := by
    intro a ha
    have : N < (a : ℕ) := by simpa using ha
    simp [hJ, Nat.div_eq_of_lt this]
  have hJs : Summable (fun a : A => ((J a : ℕ) : ℝ)) := summable_of_ne_finset_zero hJ0
  have hJt : ∑' a : A, ((J a : ℕ) : ℝ) = ((∑ a ∈ hfin.toFinset, J a : ℕ) : ℝ) := by
    rw [tsum_eq_sum hJ0]; push_cast; rfl
  have hD : ∑' a : A, e3_x a N = (2 ^ N - 1) * (r : ℝ) - ((∑ a ∈ hfin.toFinset, J a : ℕ) : ℝ) := by
    rw [← hJt, ← hr, ← tsum_mul_left, ← Summable.tsum_sub (hA.mul_left _) hJs]
    exact tsum_congr (fun a => e3_decomp a N (hpos a))
  have hDpos : 0 < ∑' a : A, e3_x a N := by
    obtain ⟨b, hbA, hb⟩ := hinf.exists_gt N
    have h1 : 0 < e3_x b N := by
      unfold e3_x
      rw [Nat.mod_eq_of_lt hb]
      have := e3_two_pow_gt N hN
      have := e3_two_pow_gt b (by omega)
      exact div_pos (by linarith) (by linarith)
    exact h1.trans_le (hxs.le_tsum (⟨b, hbA⟩ : A) (fun a _ => e3_x_nonneg a N (hpos a)))
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrr : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
  have hint : (r.den : ℝ) * ∑' a : A, e3_x a N =
      (((2 ^ N - 1) * r.num - r.den * (∑ a ∈ hfin.toFinset, J a : ℕ) : ℤ) : ℝ) := by
    rw [hD, hrr]
    push_cast
    field_simp
  have h2 : 0 < (r.den : ℝ) * ∑' a : A, e3_x a N := mul_pos hden hDpos
  rw [hint] at h2
  have h3 : (1 : ℤ) ≤ (2 ^ N - 1) * r.num - r.den * (∑ a ∈ hfin.toFinset, J a : ℕ) := by
    exact Int.add_one_le_iff.mpr (Int.cast_pos.mp h2)
  have h4 : (1 : ℝ) ≤ (r.den : ℝ) * ∑' a : A, e3_x a N := by
    rw [hint]; exact_mod_cast h3
  rw [div_le_iff₀ hden]; linarith

private lemma e3_mersenne_summable (A : Set ℕ) :
    Summable (fun a : A => (1 : ℝ) / ((2 : ℝ) ^ (a : ℕ) - 1)) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / ((2 : ℝ) ^ n - 1)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left 2)
    · have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      exact div_nonneg zero_le_one (by linarith)
    · rcases Nat.eq_zero_or_pos n with h | h
      · subst h; norm_num
      · have h2 : (2 : ℝ) ≤ 2 ^ n := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
        rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
  exact h.subtype A

/-- infinite, zero-free, convergent reciprocals: the sum is not a rational -/
private lemma e3_irr (A : Set ℕ) (h0 : 0 ∉ A) (hinf : A.Infinite)
    (hs : Summable (fun a : A => (1 : ℝ) / ((a : ℕ) : ℝ))) (r : ℚ) :
    ∑' a : A, (1 : ℝ) / ((2 : ℝ) ^ (a : ℕ) - 1) ≠ r := by
  intro hr
  have hA := e3_mersenne_summable A
  obtain ⟨N, hN, hlt⟩ := e3_exists_small A h0 hs hA (1 / (r.den : ℝ))
    (by have : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
        positivity)
  exact absurd (e3_lower A h0 hinf hA r hr N hN) (not_le.mpr hlt)

private lemma e3_drop_zero (A : Set ℕ) (t : ℕ → ℝ) (ht : t 0 = 0) :
    ∑' a : (A \ {0} : Set ℕ), t a = ∑' a : A, t a := by
  rw [tsum_subtype, tsum_subtype]
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp [Set.indicator, ht]
  · by_cases hA : n ∈ A <;> simp [Set.indicator, hn, hA]

private lemma e3_general (A : Set ℕ) (hA : A.Infinite)
    (hs : Summable (fun n : A => (1 : ℝ) / n.1)) :
    Irrational (∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1)) := by
  rw [irrational_iff_ne_rational]
  intro p q hq h
  have h1 := e3_drop_zero A (fun n => (1 : ℝ) / (2 ^ n - 1)) (by norm_num)
  have hs' : Summable (fun n : (A \ {0} : Set ℕ) => (1 : ℝ) / ((n : ℕ) : ℝ)) :=
    (hs.comp_injective (Set.inclusion_injective (Set.diff_subset : A \ {0} ⊆ A)) :)
  have h2 := e3_irr (A \ {0}) (by simp) (hA.diff (Set.finite_singleton 0)) hs' ((p : ℚ) / q)
  apply h2
  have h3 : ((((p : ℚ) / q : ℚ)) : ℝ) = (p : ℝ) / q := by push_cast; rfl
  rw [h3, ← h]
  exact h1

/-- Erdős 257 for every infinite `A` with convergent `∑_{n ∈ A} 1/n`, without the pairwise
coprimality of the 1968 theorem. P. Erdős, *On the irrationality of certain series*, Math.
Student 36 (1968), 222–226, proves the pairwise coprime case and says (p. 226) that coprimality
can be dropped by "more complicated arguments" whose details he does not give. W. K. Cook,
*Reciprocal Mersenne Subseries* (github.com/wcook04/plectis-erdos; not refereed; announced at
erdosproblems.com/forum/thread/257 on 11 September 2026), prints a proof at every integer base
and links a Lean proof of it. Here the base is 2. If `0 ∈ A`, its terms in both sums are
`1/0 = 0` in Lean, so the statement is the one for the positive elements of `A`. -/
theorem Opn.erdos_257_summable :
    ∀ A : Set ℕ, A.Infinite →
      Summable (fun n : A => (1 : ℝ) / n.1) →
      Irrational (∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1)) := by
  intro A hA hs
  exact e3_general A hA hs
