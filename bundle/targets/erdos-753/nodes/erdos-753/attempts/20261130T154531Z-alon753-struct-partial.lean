import Mathlib
import Defs.ListColouring
import Defs.ChoiceNumber
import Defs.CompleteMultipartite

/-! Erdős problem 753 (calibration): Alon's theorem on choice numbers. Erdős, Rubin and Taylor
asked whether some `c > 0` has `ch(G) + ch(Gᶜ) > n ^ (1/2 + c)` for every graph `G` on `n`
vertices. The answer is no (N. Alon, Choice numbers of graphs: a probabilistic approach, Combin.
Probab. Comput. 1 (1992), 107–114). The statement is the network's own, written over the
target's definitions: for every `ε > 0` and every large enough `n` there is a graph `G` on `n`
vertices, with `G` `k`-choosable and its complement `l`-choosable, and `k + l ≤ n ^ (1/2 + ε)`.
"`k`-choosable with `k ≤ x`" is "`ch(G) ≤ x`" said without an infimum. The header imports all
three definition modules because a proof may not add an import and the paper's route goes
through `Opn.completeMultipartite`. A calibration target (Stages v3.17, F15-R14): a known
result. -/

-- Real analysis the paper leaves to the reader (end of Section 1, after Corollary 1.2):
-- b·√n·√(log n) ≤ n^(1/2+ε) for all large n, because log n ≤ n^ε/ε.
private theorem Opn.sqrt_log_le_rpow (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      b * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hK : 0 < b / Real.sqrt ε := div_pos hb hsε
  refine ⟨max 2 ⌈(b / Real.sqrt ε) ^ (2 / ε)⌉₊, le_max_left _ _, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hnK : (b / Real.sqrt ε) ^ (2 / ε) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  -- n ≥ (b/√ε)^(2/ε) gives b/√ε ≤ n^(ε/2)
  have h1 : b / Real.sqrt ε ≤ (n : ℝ) ^ (ε / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hnK (by positivity : (0 : ℝ) ≤ ε / 2)
    rw [← Real.rpow_mul hK.le] at h
    have e : 2 / ε * (ε / 2) = 1 := by field_simp
    rwa [e, Real.rpow_one] at h
  -- log n ≤ n^ε / ε, so √(log n) ≤ n^(ε/2) / √ε
  have h2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn0.le hε
  have h3 : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ (ε / 2) / Real.sqrt ε := by
    have h4 : Real.sqrt ((n : ℝ) ^ ε / ε) = (n : ℝ) ^ (ε / 2) / Real.sqrt ε := by
      rw [Real.sqrt_div (Real.rpow_nonneg hn0.le _), Real.sqrt_eq_rpow ((n : ℝ) ^ ε),
        ← Real.rpow_mul hn0.le]
      congr 2
      ring
    rw [← h4]
    exact Real.sqrt_le_sqrt h2
  have hp : 0 ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_nonneg hn0.le _
  calc b * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))
      ≤ b * Real.sqrt (n : ℝ) * ((n : ℝ) ^ (ε / 2) / Real.sqrt ε) := by
        apply mul_le_mul_of_nonneg_left h3
        positivity
    _ = Real.sqrt (n : ℝ) * (n : ℝ) ^ (ε / 2) * (b / Real.sqrt ε) := by ring
    _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
        apply mul_le_mul_of_nonneg_left h1
        positivity
    _ = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
        congr 1
        ring

theorem Opn.erdos_753 :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n), ∃ k l : ℕ,
      Opn.IsChoosable G k ∧ Opn.IsChoosable Gᶜ l ∧
        (k : ℝ) + (l : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  -- approach: Alon (1992), Section 1: the graph is a complete multipartite graph with about √(n log n) vertices in each class; Corollary 1.2 gives ch(G) + ch(Gᶜ) = O(√(n log n)), which is below n^(1/2+ε) for large n
  -- licence: CC-BY-4.0
  -- label: Corollary 1.2
  -- claim: $\exists\, b>0\ \forall n\ge 2\ \exists\, G \text{ on } n \text{ vertices}:\ \mathrm{ch}(G)+\mathrm{ch}(\overline{G})\le b\,n^{1/2}(\log n)^{1/2}$
  -- Corollary 1.2 of the paper. "ch(G) ≤ x" is written as "G is k-choosable for some k ≤ x".
  -- The paper says "for every n"; the statement starts at n = 2, since log 1 = 0.
  have hCor : ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin n), ∃ k l : ℕ,
      Opn.IsChoosable G k ∧ Opn.IsChoosable Gᶜ l ∧
        (k : ℝ) + (l : ℝ) ≤ b * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := sorry
  -- Section 1, the sentence after Corollary 1.2: this settles the Erdős–Rubin–Taylor question.
  -- Not in the paper: the threshold N beyond which b·√n·√(log n) ≤ n^(1/2+ε) (the helper above).
  intro ε hε
  obtain ⟨b, hb, hG⟩ := hCor
  obtain ⟨N, hN2, hN⟩ := Opn.sqrt_log_le_rpow b ε hb hε
  refine ⟨N, fun n hn => ?_⟩
  -- n ≥ N ≥ 2, so Corollary 1.2 applies to n; its graph and list sizes serve unchanged.
  obtain ⟨G, k, l, hk, hl, hkl⟩ := hG n (le_trans hN2 hn)
  exact ⟨G, k, l, hk, hl, le_trans hkl (hN n hn)⟩
