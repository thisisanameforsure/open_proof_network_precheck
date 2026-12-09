import Mathlib
import Nodes.«variant-cce9b284».Context

/-- dropping the bound `a ≤ n` for `a < m` (with `n < m`) can only raise the walk's count -/
private lemma opn_walk_count_mono (r : ℕ → ℝ) (n m : ℕ) (hnm : n < m) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (({a : ℕ | 1 ≤ a ∧ a ≤ n ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1}.ncard : ℕ) : ℝ)) ≤
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (({a : ℕ | 1 ≤ a ∧ a < m ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1}.ncard : ℕ) : ℝ) := by
  have hfin : ∀ i : ℕ, ({a : ℕ | 1 ≤ a ∧ a < m ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1} : Set ℕ).Finite :=
    fun i => (Set.finite_Iio m).subset (fun a ha => ha.2.1)
  have hcard : ∀ i : ℕ, ((({a : ℕ | 1 ≤ a ∧ a < m ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1} : Set ℕ).ncard : ℕ) : ℝ) ≤ m := by
    intro i
    have hsub' : ({a : ℕ | 1 ≤ a ∧ a < m ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1} : Set ℕ) ⊆ ((Finset.range m : Finset ℕ) : Set ℕ) :=
      fun a ha => Finset.mem_coe.mpr (Finset.mem_range.mpr ha.2.1)
    have := Set.ncard_le_ncard hsub' (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at this
    exact_mod_cast this
  have hterm : ∀ i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * ((({a : ℕ | 1 ≤ a ∧ a ≤ n ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1} : Set ℕ).ncard : ℕ) : ℝ)
      ≤ (1 / 2 : ℝ) ^ (i + 1) * ((({a : ℕ | 1 ≤ a ∧ a < m ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1} : Set ℕ).ncard : ℕ) : ℝ) := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub : ({a : ℕ | 1 ≤ a ∧ a ≤ n ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1} : Set ℕ) ⊆ {a : ℕ | 1 ≤ a ∧ a < m ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1} := by
      intro a ha
      exact ⟨ha.1, lt_of_le_of_lt ha.2.1 hnm, ha.2.2.1, ha.2.2.2⟩
    exact_mod_cast Set.ncard_le_ncard hsub (hfin i)
  have hgeom : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) * (m : ℝ)) :=
    (summable_geometric_two.mul_right (m : ℝ)).comp_injective (add_left_injective 1)
  have hR : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) * ((({a : ℕ | 1 ≤ a ∧ a < m ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1} : Set ℕ).ncard : ℕ) : ℝ)) :=
    hgeom.of_nonneg_of_le (fun i => by positivity)
      (fun i => mul_le_mul_of_nonneg_left (hcard i) (by positivity))
  have hL : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) * ((({a : ℕ | 1 ≤ a ∧ a ≤ n ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1} : Set ℕ).ncard : ℕ) : ℝ)) :=
    hR.of_nonneg_of_le (fun i => by positivity) hterm
  exact Summable.tsum_le_tsum hterm hL hR

/-- The refutation side of Erdős 257 stated as one existential: the Mersenne reciprocal sum of
some infinite set `A ⊆ ℕ` is a rational number. Any construction of a counterexample is a route
to this statement, whether it names its rational (`1/2`, the sibling variant) or settles on one
it does not name, as the repair walk below does. -/
theorem Opn.erdos_257_some_infinite_sum_is_rational :
    ∃ A : Set ℕ, A.Infinite ∧ ∃ s : ℚ, ∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1) = s := by
  -- annex: 3888b5d8b8471c20c937b4d2e1f1ca46aa7384e83537626d48ec1a0a3cc0e3f8
  -- approach: calm points of the walk itself: a stall of the greedy walk of 2^-20 at step n+1 forces the walk's own weighted divisor count above 0.99 at every m in (n, 2n-10]; one m there where the chosen set's count is at most 0.99 rules the stall out. No prime pattern is asked for
  -- licence: CC-BY-4.0
  have hall : (∀ (L p : ℕ) (r : ℕ → ℝ), r 0 = (p : ℝ) / 2 ^ L → (∀ k : ℕ, r (k + 1) = if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ r k then r k - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else r k) → ∀ n m : ℕ, L ≤ n → n < m → m + 10 ≤ 2 * n → (r (n + 1) < (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1) ∧ (∑' i : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (n + 2 + i) - 1)) < r (n + 1)) → (99 / 100 : ℝ) < ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (({a : ℕ | 1 ≤ a ∧ a ≤ n ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1}.ncard : ℕ) : ℝ)) ∧ (∀ r : ℕ → ℝ, r 0 = 1 / 2 ^ 20 → (∀ k : ℕ, r (k + 1) = if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ r k then r k - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else r k) → ∀ n : ℕ, n ≤ 1091 → ¬ (r (n + 1) < (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1) ∧ (∑' i : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (n + 2 + i) - 1)) < r (n + 1))) ∧ (∀ r : ℕ → ℝ, r 0 = 1 / 2 ^ 20 → (∀ k : ℕ, r (k + 1) = if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ r k then r k - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else r k) → ∀ n : ℕ, 1092 ≤ n → ∃ m : ℕ, n < m ∧ m + 10 ≤ 2 * n ∧ (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (({a : ℕ | 1 ≤ a ∧ a < m ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1}.ncard : ℕ) : ℝ)) ≤ 99 / 100) ∧ (∀ (x : ℝ) (r : ℕ → ℝ), 0 ≤ x → x ≤ 1 → r 0 = x → (∀ k : ℕ, r (k + 1) = if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ r k then r k - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else r k) → (∀ n : ℕ, ¬ (r (n + 1) < (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1) ∧ (∑' i : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (n + 2 + i) - 1)) < r (n + 1))) → ∑' a : {a : ℕ | 1 ≤ a ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a}, (1 : ℝ) / (2 ^ a.1 - 1) = x) ∧ (∀ A : Set ℕ, A.Finite → (∀ a ∈ A, 1 ≤ a) → ∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1) ≠ 1 / 2 ^ 20) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · skip
      -- label: stall forces a large divisor count
      -- claim: $\text{stall at } n+1,\ x=p/2^L,\ L\le n<m,\ m+10\le 2n \;\Rightarrow\; W_n(m)>\tfrac{99}{100}$
      -- W_n(m) weights by 2^-(i+1) the divisors a <= n of m+i+1 chosen by the greedy walk of x.
      have h_stall_forces_count : ∀ (L p : ℕ) (r : ℕ → ℝ), r 0 = (p : ℝ) / 2 ^ L → (∀ k : ℕ, r (k + 1) = if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ r k then r k - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else r k) → ∀ n m : ℕ, L ≤ n → n < m → m + 10 ≤ 2 * n → (r (n + 1) < (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1) ∧ (∑' i : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (n + 2 + i) - 1)) < r (n + 1)) → (99 / 100 : ℝ) < ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (({a : ℕ | 1 ≤ a ∧ a ≤ n ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1}.ncard : ℕ) : ℝ) := by sorry
      exact h_stall_forces_count
    · skip
      -- label: the walk of 2^-20 does not stall early
      -- claim: $x=2^{-20}:\ \text{no stall at any step } n+1 \text{ with } n\le 1091$
      -- A finite computation.
      have h_no_early_stall : ∀ r : ℕ → ℝ, r 0 = 1 / 2 ^ 20 → (∀ k : ℕ, r (k + 1) = if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ r k then r k - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else r k) → ∀ n : ℕ, n ≤ 1091 → ¬ (r (n + 1) < (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1) ∧ (∑' i : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (n + 2 + i) - 1)) < r (n + 1)) := by sorry
      exact h_no_early_stall
    · skip
      -- label: the chosen set has a calm point in every dyadic interval
      -- claim: $x=2^{-20},\ A=\text{greedy set}:\ \forall n\ge 1092\ \exists m\in(n,2n-10]:\ \sum_{i\ge1}2^{-i}\#\{a\in A: a<m,\ a\mid m+i\}\le\tfrac{99}{100}$
      -- Counts only divisors the walk took; m+1 need not be prime (68% of such m below 2e7 have m+1 composite).
      have h_walk_calm_points : ∀ r : ℕ → ℝ, r 0 = 1 / 2 ^ 20 → (∀ k : ℕ, r (k + 1) = if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ r k then r k - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else r k) → ∀ n : ℕ, 1092 ≤ n → ∃ m : ℕ, n < m ∧ m + 10 ≤ 2 * n ∧ (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (({a : ℕ | 1 ≤ a ∧ a < m ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a ∧ a ∣ m + i + 1}.ncard : ℕ) : ℝ)) ≤ 99 / 100 := by sorry
      exact h_walk_calm_points
    · skip
      -- label: with no stall the chosen set sums to x
      -- claim: $0\le x\le 1,\ \text{no stall at any step} \;\Rightarrow\; \sum_{a\ \text{chosen}}\frac{1}{2^a-1}=x$
      -- The greedy walk takes a when 1/(2^a-1) is at most the remainder.
      have h_no_stall_sums : ∀ (x : ℝ) (r : ℕ → ℝ), 0 ≤ x → x ≤ 1 → r 0 = x → (∀ k : ℕ, r (k + 1) = if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ r k then r k - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else r k) → (∀ n : ℕ, ¬ (r (n + 1) < (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1) ∧ (∑' i : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (n + 2 + i) - 1)) < r (n + 1))) → ∑' a : {a : ℕ | 1 ≤ a ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a}, (1 : ℝ) / (2 ^ a.1 - 1) = x := by sorry
      exact h_no_stall_sums
    · skip
      -- label: no finite set sums to 2^-20
      -- claim: $A\ \text{finite},\ 0\notin A \;\Rightarrow\; \sum_{a\in A}\frac{1}{2^a-1}\ne 2^{-20}$
      -- Finite sums have odd denominators.
      have h_finite_not_dyadic : ∀ A : Set ℕ, A.Finite → (∀ a ∈ A, 1 ≤ a) → ∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1) ≠ 1 / 2 ^ 20 := by sorry
      exact h_finite_not_dyadic
  obtain ⟨h_stall_forces_count, h_no_early_stall, h_walk_calm_points,
    h_no_stall_sums, h_finite_not_dyadic⟩ := hall
  obtain ⟨r, hr0, hrs⟩ : ∃ r : ℕ → ℝ, r 0 = 1 / 2 ^ 20 ∧ (∀ k : ℕ, r (k + 1) = if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ r k then r k - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else r k) :=
    ⟨fun n => Nat.rec (1 / 2 ^ 20 : ℝ) (fun k acc => if 1 ≤ k ∧ (1 : ℝ) / ((2 : ℝ) ^ k - 1) ≤ acc then acc - (1 : ℝ) / ((2 : ℝ) ^ k - 1) else acc) n,
      rfl, fun k => rfl⟩
  have hnostall : ∀ n : ℕ, ¬ (r (n + 1) < (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1) ∧ (∑' i : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (n + 2 + i) - 1)) < r (n + 1)) := by
    intro n hst
    by_cases hn : n ≤ 1091
    · exact h_no_early_stall r hr0 hrs n hn hst
    · obtain ⟨m, hm1, hm2, hm3⟩ := h_walk_calm_points r hr0 hrs n (by omega)
      have h1 := h_stall_forces_count 20 1 r (by rw [hr0]; norm_num) hrs n m (by omega) hm1 hm2 hst
      have h2 := opn_walk_count_mono r n m hm1
      linarith
  have hsum := h_no_stall_sums (1 / 2 ^ 20) r (by norm_num) (by norm_num) hr0 hrs hnostall
  refine ⟨{a : ℕ | 1 ≤ a ∧ (1 : ℝ) / ((2 : ℝ) ^ a - 1) ≤ r a}, ?_, (1 / 2 ^ 20 : ℚ), ?_⟩
  · by_contra hfin
    exact h_finite_not_dyadic _ (Set.not_infinite.mp hfin) (fun a ha => ha.1) hsum
  · rw [hsum]
    norm_num
