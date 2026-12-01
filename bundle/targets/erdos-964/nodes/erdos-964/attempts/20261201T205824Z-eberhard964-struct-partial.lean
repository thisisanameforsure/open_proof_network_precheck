import Mathlib

/-! Erdős problem 964 (calibration): Eberhard's theorem on ratios of consecutive divisor counts.
Erdős asked whether the ratios `d(n+1)/d(n)` of consecutive values of the divisor function are
everywhere dense in `(0, ∞)`. They are: S. Eberhard, Ratios of consecutive values of the divisor
function, arXiv:2505.00727, proves that every positive rational is the ratio for infinitely many
`n`. The statement is the network's own, written with Mathlib's divisor count
`(Nat.divisors n).card` and no definitions of its own: for every real `x > 0` and every `ε > 0`
some `n ≥ 1` has `|d(n+1)/d(n) - x| < ε`. This is "dense in `(0, ∞)`" said without a closure:
each ratio with `n ≥ 1` is itself positive, so nothing outside `(0, ∞)` is in play, and `n = 0`
is excluded because Lean's `d(0)` is `0` and the quotient there is a junk value. The paper's
proof rests on one cited theorem (Goldston, Graham, Pintz and Yıldırım, Corollary 2.1), which
this target carries as a single open statement marked known in the literature. A calibration
target (Stages v3.17, F15-R14): a known result. -/

theorem Opn.erdos_964 :
    ∀ x : ℝ, 0 < x → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      |((n + 1).divisors.card : ℝ) / (n.divisors.card : ℝ) - x| < ε := by
  -- approach: Eberhard (arXiv:2505.00727): every positive rational is d(n+1)/d(n) for infinitely many n; the positive rationals are dense in (0, ∞), so the ratios are too
  -- licence: CC-BY-4.0
  -- label: Eberhard's theorem
  -- claim: $\forall q\in\mathbb{Q}_{>0}:\ \#\{n\ge 1 : d(n+1)/d(n)=q\}=\infty$
  -- The paper's theorem (abstract; first paragraph: "for every rational x > 0 there are
  -- infinitely many solutions"). d is the number of divisors; the ratio is computed in ℚ.
  have hThm : ∀ q : ℚ, 0 < q →
      {n : ℕ | 0 < n ∧ ((n + 1).divisors.card : ℚ) / (n.divisors.card : ℚ) = q}.Infinite := sorry
  -- First paragraph of the paper: Erdős conjectured the ratios are "everywhere dense in
  -- (0, ∞)"; the theorem gives more. The paper leaves this deduction to the reader; the Lean
  -- writes it out.
  intro x hx ε hε
  -- the positive rationals are dense in (0, ∞): pick a rational q with x < q < x + ε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  have hq : (0 : ℚ) < q := by exact_mod_cast hx.trans hq1
  -- the paper's theorem: q is attained (infinitely often, so at least once)
  obtain ⟨n, hn, hn2⟩ := (hThm q hq).nonempty
  refine ⟨n, hn, ?_⟩
  -- the ratio in ℝ is the cast of the ratio in ℚ (the Lean's bookkeeping)
  have h : ((n + 1).divisors.card : ℝ) / (n.divisors.card : ℝ) = (q : ℝ) := by
    rw [← hn2]; push_cast; rfl
  rw [h, abs_lt]
  constructor <;> linarith
