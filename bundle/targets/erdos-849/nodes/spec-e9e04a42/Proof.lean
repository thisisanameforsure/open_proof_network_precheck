import Mathlib
import Nodes.«spec-e9e04a42».Context

private def tests : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, a => decide (1 < d ∧ d < a ∧ d ∣ a) && tests ds (a + 1)

private theorem tests_sound (ds : List ℕ) :
    ∀ a, tests ds a = true → ∀ n, a ≤ n → n < a + ds.length → ¬ n.Prime := by
  induction ds with
  | nil =>
    intro a _ n ha hb
    simp only [List.length_nil, Nat.add_zero] at hb
    omega
  | cons d ds ih =>
    intro a h n ha hb hp
    simp only [tests, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hda, hdvd⟩, tail⟩ := h
    by_cases heq : n = a
    · subst n
      rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
    · simp only [List.length_cons] at hb
      exact ih (a + 1) tail n (by omega) (by omega) hp

private def f0 : List ℕ := [251, 2, 41, 2, 3, 2, 11, 2, 1103, 2, 3, 2, 29, 2, 5]
private theorem composite0 (n : ℕ) (lo : 2010761 ≤ n) (hi : n < 2010776) : ¬ n.Prime := by
  apply tests_sound f0 2010761 (by decide +kernel) n lo
  have length : f0.length = 15 := by decide +kernel
  omega

private def f1 : List ℕ := [2, 3, 2, 59, 2, 419, 2, 3, 2, 5, 2, 79, 2, 3, 2]
private theorem composite1 (n : ℕ) (lo : 2010776 ≤ n) (hi : n < 2010791) : ¬ n.Prime := by
  apply tests_sound f1 2010776 (by decide +kernel) n lo
  have length : f1.length = 15 := by decide +kernel
  omega

private def f2 : List ℕ := [71, 2, 367, 2, 3, 2, 1151, 2, 7, 2, 3, 2, 617, 2, 5]
private theorem composite2 (n : ℕ) (lo : 2010791 ≤ n) (hi : n < 2010806) : ¬ n.Prime := by
  apply tests_sound f2 2010791 (by decide +kernel) n lo
  have length : f2.length = 15 := by decide +kernel
  omega

private def f3 : List ℕ := [2, 3, 2, 43, 2, 11, 2, 3, 2, 5, 2, 641, 2, 3, 2]
private theorem composite3 (n : ℕ) (lo : 2010806 ≤ n) (hi : n < 2010821) : ¬ n.Prime := by
  apply tests_sound f3 2010806 (by decide +kernel) n lo
  have length : f3.length = 15 := by decide +kernel
  omega

private def f4 : List ℕ := [23, 2, 487, 2, 3, 2, 7, 2, 887, 2, 3, 2, 11, 2, 5]
private theorem composite4 (n : ℕ) (lo : 2010821 ≤ n) (hi : n < 2010836) : ¬ n.Prime := by
  apply tests_sound f4 2010821 (by decide +kernel) n lo
  have length : f4.length = 15 := by decide +kernel
  omega

private def f5 : List ℕ := [2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 167, 2, 3, 2]
private theorem composite5 (n : ℕ) (lo : 2010836 ≤ n) (hi : n < 2010851) : ¬ n.Prime := by
  apply tests_sound f5 2010836 (by decide +kernel) n lo
  have length : f5.length = 15 := by decide +kernel
  omega

private def f6 : List ℕ := [107, 2, 13, 2, 3, 2, 1367, 2, 293, 2, 3, 2, 593, 2, 5]
private theorem composite6 (n : ℕ) (lo : 2010851 ≤ n) (hi : n < 2010866) : ¬ n.Prime := by
  apply tests_sound f6 2010851 (by decide +kernel) n lo
  have length : f6.length = 15 := by decide +kernel
  omega

private def f7 : List ℕ := [2, 3, 2, 7, 2, 67, 2, 3, 2, 5, 2, 11, 2, 3, 2]
private theorem composite7 (n : ℕ) (lo : 2010866 ≤ n) (hi : n < 2010881) : ¬ n.Prime := by
  apply tests_sound f7 2010866 (by decide +kernel) n lo
  have length : f7.length = 15 := by decide +kernel
  omega

/-- The first integer of the finite prime-gap range for Erdős 849 already determines the largest possible integer coefficient in the relative gap inequality. -/
theorem Opn.erdos849_first_gap_coefficient (c : ℕ) :
    (∃ p : ℕ, Nat.Prime p ∧ 2010760 < p ∧ c * p < (c + 1) * 2010760) ↔ c ≤ 16617 := by
  constructor
  · rintro ⟨p,hp,lo,bound⟩
    have least : 2010881 ≤ p := by
      by_cases before0 : p < 2010776
      · exact False.elim (composite0 p (by omega) before0 hp)
      by_cases before1 : p < 2010791
      · exact False.elim (composite1 p (by omega) before1 hp)
      by_cases before2 : p < 2010806
      · exact False.elim (composite2 p (by omega) before2 hp)
      by_cases before3 : p < 2010821
      · exact False.elim (composite3 p (by omega) before3 hp)
      by_cases before4 : p < 2010836
      · exact False.elim (composite4 p (by omega) before4 hp)
      by_cases before5 : p < 2010851
      · exact False.elim (composite5 p (by omega) before5 hp)
      by_cases before6 : p < 2010866
      · exact False.elim (composite6 p (by omega) before6 hp)
      by_cases before7 : p < 2010881
      · exact False.elim (composite7 p (by omega) before7 hp)
      omega
    have mul := Nat.mul_le_mul_left c least
    nlinarith
  · intro h
    refine ⟨2010881, by norm_num, by decide, ?_⟩
    omega
