import Mathlib
import Nodes.«variant-3969f1f7».Context

/-! Singmaster's conjecture (1971) in the row form of Erdős 849: there is an absolute bound
`B` on the number of rows `n` of Pascal's half triangle `1 ≤ k ≤ n/2` holding any given value
`a`. Proved, it refutes the affirmative root `Opn.erdos_849` (take `t = B + 1`). -/

open Nat

theorem Opn.erdos_849_singmaster_bounded :
    ∃ B : ℕ, ∀ a : ℕ,
      {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard ≤ B := by
  -- annex: 12d8756f54d3bcc5e7b091d0478c491d9bab026a479498b24b65d994095d033b
  -- approach: only rows whose top window (n-k, n] holds no prime can be followed by a row with larger k, so the middle range reduces to rows sitting in prime gaps
  -- licence: CC-BY-4.0
  have hall :
      (∀ K a : ℕ, {n : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ K ∧ 2 * k ≤ n ∧ choose n k = a}.ncard ≤ K) ∧
      (∀ n k m l p : ℕ, 2 ≤ k → 3 * (k * k) ≤ n → p.Prime → p ≤ n → n < p + k → k < l → 2 * l ≤ m →
          choose n k ≠ choose m l) ∧
      (∃ N₀ : ℕ, ∀ n k : ℕ, N₀ ≤ n →
          (k : ℝ) < Real.exp (Real.log n ^ ((5 : ℝ) / 6)) → 3 * (k * k) ≤ n) ∧
      (∃ K B : ℕ, ∀ a : ℕ, {n : ℕ | ∃ k : ℕ, K < k ∧
          (k : ℝ) < Real.exp (Real.log n ^ ((5 : ℝ) / 6)) ∧ 2 * k ≤ n ∧ choose n k = a ∧
          ∀ p : ℕ, p.Prime → p ≤ n → p + k ≤ n}.ncard ≤ B) ∧
      (∃ a₀ : ℕ, ∀ a ≥ a₀, {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧
          Real.exp (Real.log n ^ ((5 : ℝ) / 6)) ≤ (k : ℝ) ∧ 2 * k ≤ n ∧ choose n k = a}.ncard ≤ 2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    ·
      -- label: rows with bounded k
      -- claim: $\#\{n : \binom{n}{k} = a,\ 2 \le k \le K,\ 2k \le n\} \le K \text{ for all } K, a$
      -- Two rows holding the same value have different k, since C(n, k) increases in n.
      have h_fixed : ∀ K a : ℕ,
          {n : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ K ∧ 2 * k ≤ n ∧ choose n k = a}.ncard ≤ K := by
        sorry
      exact h_fixed
    ·
      -- label: a row with a prime in its window is the last row
      -- claim: $\binom{n}{k} \ne \binom{m}{l} \text{ whenever } 2 \le k,\ 3k^2 \le n,\ k < l \le m/2
      -- \text{ and some prime } p \text{ has } n - k < p \le n$
      -- The prime p divides C(n, k), so it is at most m; then m > n - k and
      -- C(m, l) ≥ C(n - k + 1, k + 1), which exceeds C(n, k) when 3k² ≤ n.
      have h_last : ∀ n k m l p : ℕ, 2 ≤ k → 3 * (k * k) ≤ n → p.Prime → p ≤ n → n < p + k → k < l →
          2 * l ≤ m → choose n k ≠ choose m l := by
        sorry
      exact h_last
    ·
      -- label: middle rows have 3k² ≤ n once n is large
      -- claim: $\exists N_0\ \forall n \ge N_0\ \forall k:\ k < e^{(\log n)^{5/6}} \Rightarrow 3k^2 \le n$
      -- For log n ≥ 729 one has 3 (log n)^(5/6) ≤ log n.
      have h_scale : ∃ N₀ : ℕ, ∀ n k : ℕ, N₀ ≤ n →
          (k : ℝ) < Real.exp (Real.log n ^ ((5 : ℝ) / 6)) → 3 * (k * k) ≤ n := by
        sorry
      exact h_scale
    ·
      -- label: middle rows in a prime gap
      -- claim: $\exists K, B\ \forall a:\ \#\{n : \binom{n}{k} = a,\ K < k < e^{(\log n)^{5/6}},\ 2k \le n,$
      -- $\text{no prime in } (n-k, n]\} \le B$
      -- The rows counted are those of the middle range whose k top factors n, n-1, ..., n-k+1
      -- are all composite.
      have h_gap : ∃ K B : ℕ, ∀ a : ℕ, {n : ℕ | ∃ k : ℕ, K < k ∧
          (k : ℝ) < Real.exp (Real.log n ^ ((5 : ℝ) / 6)) ∧ 2 * k ≤ n ∧ choose n k = a ∧
          ∀ p : ℕ, p.Prime → p ≤ n → p + k ≤ n}.ncard ≤ B := by
        sorry
      exact h_gap
    ·
      -- label: rows in the interior (MRSTT 2022)
      -- claim: $\exists a_0\ \forall a \ge a_0:\ \#\{n : \binom{n}{k} = a,\ e^{(\log n)^{5/6}} \le k \le n/2\} \le 2$
      -- Matomäki, Radziwiłł, Shao, Tao, Teräväinen, Quart. J. Math. 73 (2022), Theorem 1.3,
      -- with ε = 1/6.
      have h_interior : ∃ a₀ : ℕ, ∀ a ≥ a₀, {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧
          Real.exp (Real.log n ^ ((5 : ℝ) / 6)) ≤ (k : ℝ) ∧ 2 * k ≤ n ∧ choose n k = a}.ncard ≤ 2 := by
        sorry
      exact h_interior
  obtain ⟨hF, hL, ⟨N₀, hS⟩, ⟨K, B₁, hG⟩, ⟨a₀, hI⟩⟩ := hall
  refine ⟨1 + (K + 1) + B₁ + 1 + (N₀ + 1) + (a₀ + 2), fun a => ?_⟩
  set F := {n : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ K + 1 ∧ 2 * k ≤ n ∧ choose n k = a}
  set G := {n : ℕ | ∃ k : ℕ, K < k ∧
    (k : ℝ) < Real.exp (Real.log n ^ ((5 : ℝ) / 6)) ∧ 2 * k ≤ n ∧ choose n k = a ∧
    ∀ p : ℕ, p.Prime → p ≤ n → p + k ≤ n}
  set C := {n : ℕ | ∃ k : ℕ, 2 ≤ k ∧ 3 * (k * k) ≤ n ∧ 2 * k ≤ n ∧ choose n k = a ∧
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + k}
  set I := {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧
    Real.exp (Real.log n ^ ((5 : ℝ) / 6)) ≤ (k : ℝ) ∧ 2 * k ≤ n ∧ choose n k = a}
  have key : ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → choose n k = a → n ≤ a := by
    intro n k hk1 hk2 h
    rw [← h]
    calc n = n.choose 1 := (Nat.choose_one_right n).symm
      _ ≤ n.choose k := by
        have hmono : ∀ j, 1 ≤ j → j ≤ n / 2 → n.choose 1 ≤ n.choose j := by
          intro j
          induction j with
          | zero => intro h _; omega
          | succ j ih =>
            intro hr hj
            rcases Nat.eq_or_lt_of_le hr with h' | h'
            · rw [← h']
            · exact (ih (by omega) (by omega)).trans
                (Nat.choose_le_succ_of_lt_half_left (by omega))
        exact hmono k hk1 (by omega)
  have hsub : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a} ⊆
      (((({a} ∪ F) ∪ G) ∪ C) ∪ Set.Iic N₀) ∪ I := by
    rintro n ⟨k, hk1, hk2, h⟩
    by_cases hk : k = 1
    · subst hk
      left; left; left; left; left
      simpa using h
    by_cases hkK : k ≤ K + 1
    · left; left; left; left; right
      exact ⟨k, by omega, hkK, hk2, h⟩
    by_cases hf : (k : ℝ) < Real.exp (Real.log n ^ ((5 : ℝ) / 6))
    · by_cases hn : n ≤ N₀
      · left; right
        exact hn
      · have hkk : 3 * (k * k) ≤ n := hS n k (by omega) hf
        by_cases hg : ∀ p : ℕ, p.Prime → p ≤ n → p + k ≤ n
        · left; left; left; right
          exact ⟨k, by omega, hf, hk2, h, hg⟩
        · left; left; right
          push Not at hg
          obtain ⟨p, hp, hpn, hpk⟩ := hg
          exact ⟨k, by omega, hkk, hk2, h, p, hp, hpn, hpk⟩
    · right
      exact ⟨k, hk1, not_lt.mp hf, hk2, h⟩
  have hCsub : C ⊆ Set.Iic a := by
    rintro n ⟨k, hk, -, hk2, h, -⟩
    exact key n k (by omega) hk2 h
  have hfin : ((((({a} ∪ F) ∪ G) ∪ C) ∪ Set.Iic N₀) ∪ I).Finite := by
    refine ((Set.finite_Iic a).union (Set.finite_Iic N₀)).subset ?_
    rintro n (((((hn | ⟨k, hk, -, hk2, h⟩) | ⟨k, hk, -, hk2, h, -⟩) | hn) | hn) | ⟨k, hk, -, hk2, h⟩)
    · exact Or.inl (le_of_eq hn)
    · exact Or.inl (key n k (by omega) hk2 h)
    · exact Or.inl (key n k (by omega) hk2 h)
    · exact Or.inl (hCsub hn)
    · exact Or.inr hn
    · exact Or.inl (key n k hk hk2 h)
  have hstrict : ∀ k : ℕ, 1 ≤ k → ∀ n n' : ℕ, k ≤ n → n < n' → choose n k < choose n' k := by
    intro k hk n n' hkn hlt
    induction n', hlt using Nat.le_induction with
    | base =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.choose_succ_succ']
      have : 0 < choose n j := Nat.choose_pos (by omega)
      omega
    | succ n' hn' ih =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.choose_succ_succ']
      omega
  have hC1 : C.ncard ≤ 1 := by
    rw [Set.ncard_le_one ((Set.finite_Iic a).subset hCsub)]
    rintro n ⟨k, hk, hkk, hk2, h, p, hp, hpn, hpk⟩ n' ⟨k', hk', hkk', hk2', h', p', hp', hpn', hpk'⟩
    rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
    · exact absurd (h.trans h'.symm) (hL n k n' k' p hk hkk hp hpn hpk hlt hk2')
    · subst heq
      rcases Nat.lt_trichotomy n n' with hnn | hnn | hnn
      · have := hstrict k (by omega) n n' (by omega) hnn
        omega
      · exact hnn
      · have := hstrict k (by omega) n' n (by omega) hnn
        omega
    · exact absurd (h'.trans h.symm) (hL n' k' n k p' hk' hkk' hp' hpn' hpk' hgt hk2)
  calc {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard
      ≤ ((((({a} ∪ F) ∪ G) ∪ C) ∪ Set.Iic N₀) ∪ I).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (((({a} : Set ℕ).ncard + F.ncard) + G.ncard) + C.ncard) + (Set.Iic N₀).ncard + I.ncard := by
        refine (Set.ncard_union_le _ _).trans ?_
        gcongr
        refine (Set.ncard_union_le _ _).trans ?_
        gcongr
        refine (Set.ncard_union_le _ _).trans ?_
        gcongr
        refine (Set.ncard_union_le _ _).trans ?_
        gcongr
        exact Set.ncard_union_le _ _
    _ ≤ 1 + (K + 1) + B₁ + 1 + (N₀ + 1) + (a₀ + 2) := by
        rw [Set.ncard_singleton]
        have h1 : F.ncard ≤ K + 1 := hF (K + 1) a
        have h2 : G.ncard ≤ B₁ := hG a
        have h3 : I.ncard ≤ a₀ + 2 := by
          by_cases ha : a₀ ≤ a
          · have : I.ncard ≤ 2 := hI a ha
            omega
          · have hIsub : I ⊆ Set.Iic a := by
              rintro n ⟨k, hk, -, hk2, h⟩
              exact key n k hk hk2 h
            have e : (Set.Iic a).ncard = a + 1 := by simp
            have := Set.ncard_le_ncard hIsub (Set.finite_Iic a)
            omega
        have h4 : (Set.Iic N₀).ncard = N₀ + 1 := by simp
        omega
