import Mathlib
import Nodes.«variant-ab8d0495».Context

private lemma fib_two_le {p : ℕ} (hp : 3 ≤ p) : 2 ≤ Nat.fib p := by
  calc
    2 = Nat.fib 3 := rfl
    _ ≤ Nat.fib p := Nat.fib_mono hp

private lemma fib_coprime_at_primes {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    (Nat.fib p).Coprime (Nat.fib r) := by
  have hc : p.Coprime r := (Nat.coprime_primes hp hr).2 hne
  change Nat.gcd (Nat.fib p) (Nat.fib r) = 1
  rw [← Nat.fib_gcd, hc, Nat.fib_one]

private lemma one_prime_index {q : ℕ} (hq : q.Prime) :
    {p : ℕ | p.Prime ∧ q ∣ Nat.fib p}.Subsingleton := by
  intro p hp r hr
  by_contra hne
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes
    (fib_coprime_at_primes hp.1 hr.1 hne) hp.2 hr.2)

private lemma finite_bad_indices (B : ℕ) :
    {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ≤ B ∧ q ∣ Nat.fib p}.Finite := by
  have hf : ∀ q : ℕ, {p : ℕ | p.Prime ∧ q.Prime ∧ q ∣ Nat.fib p}.Finite := by
    intro q
    by_cases hq : q.Prime
    · exact (one_prime_index hq).finite.subset (fun p hp => ⟨hp.1, hp.2.2⟩)
    · have hempty : {p : ℕ | p.Prime ∧ q.Prime ∧ q ∣ Nat.fib p} = ∅ := by
        ext p
        simp [hq]
      rw [hempty]
      exact Set.finite_empty
  have hu : (⋃ q ∈ (↑(Finset.range (B + 1)) : Set ℕ),
      {p : ℕ | p.Prime ∧ q.Prime ∧ q ∣ Nat.fib p}).Finite :=
    (Finset.range (B + 1)).finite_toSet.biUnion (fun q _ => hf q)
  apply hu.subset
  rintro p ⟨hp, q, hq, hqB, hqd⟩
  exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr
    ⟨Finset.mem_range.mpr (by omega), hp, hq, hqd⟩⟩

/-- A fixed prime sieve leaves infinitely many nontrivial Fibonacci values. -/
theorem Opn.fib_values_avoid_any_fixed_prime_sieve :
    ∀ B : ℕ, {v : ℕ | (∃ n : ℕ, Nat.fib n = v) ∧ 1 < v ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ v}.Infinite := by
  intro B
  obtain ⟨N, hN⟩ := (finite_bad_indices B).bddAbove
  apply Set.infinite_iff_exists_gt.mpr
  intro a
  obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes (max (N + 1) (max (a + 2) 3))
  have hp3 : 3 ≤ p := by omega
  refine ⟨Nat.fib p, ⟨⟨p, rfl⟩, ?_, ?_⟩, ?_⟩
  · have := fib_two_le hp3
    omega
  · intro q hq hqB hqd
    have hle := hN (show p ∈
      {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ≤ B ∧ q ∣ Nat.fib p}
      from ⟨hp, q, hq, hqB, hqd⟩)
    omega
  · have := Nat.le_fib_add_one p
    omega
