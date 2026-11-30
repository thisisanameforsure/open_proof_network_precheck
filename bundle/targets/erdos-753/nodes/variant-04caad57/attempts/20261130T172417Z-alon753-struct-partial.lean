import Mathlib
import Defs.ListColouring
import Defs.ChoiceNumber
import Defs.CompleteMultipartite
import Nodes.«variant-04caad57».Context

/-! Theorem 1.1 of N. Alon, "Choice numbers of graphs: a probabilistic approach" (Combin.
Probab. Comput. 1 (1992), 107–114), the paper's main theorem: there are positive constants
`c₁` and `c₂` such that for all `m ≥ 2` and `r ≥ 2` the choice number of the complete
`r`-partite graph `K_{m*r}` with `m` vertices in each class lies between `c₁ r log m` and
`c₂ r log m`. "`ch ≥ x`" is written "every `k` for which the graph is `k`-choosable has
`x ≤ k`", and "`ch ≤ x`" is written "the graph is `k`-choosable for some `k ≤ x`", so no
infimum appears. The logarithm is the natural one. It stands beside the root of Erdős problem
753: the root uses only the upper bound (Proposition 2.1). -/

theorem Opn.alon_theorem_1_1 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ m r : ℕ, 2 ≤ m → 2 ≤ r →
      (∀ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k →
        c₁ * (r : ℝ) * Real.log (m : ℝ) ≤ (k : ℝ)) ∧
      (∃ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k ∧
        (k : ℝ) ≤ c₂ * (r : ℝ) * Real.log (m : ℝ)) := by
  -- approach: Alon (1992): the upper bound is Proposition 2.1 (Section 2, a random split of the colours among the classes), the lower bound is Proposition 3.1 (Section 3, lists taken from a family of sets with no small hitting set)
  -- licence: CC-BY-4.0
  -- label: Proposition 2.1
  -- claim: $\exists\, c>0\ \forall m\ge 2\ \forall r\ge 1:\ \mathrm{ch}(K_{m*r})\le c\,r\log m$
  -- Proposition 2.1 of the paper, the upper bound: K_{m*r} is the complete r-partite graph with
  -- m vertices in each class. "ch ≤ x" is written "k-choosable for some k ≤ x".
  have h21 : ∃ c : ℝ, 0 < c ∧ ∀ m r : ℕ, 2 ≤ m → 1 ≤ r →
      ∃ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k ∧
        (k : ℝ) ≤ c * (r : ℝ) * Real.log (m : ℝ) := sorry
  -- label: Proposition 3.1
  -- claim: $\exists\, d>0\ \forall m\ge 1\ \forall r\ge 2:\ \mathrm{ch}(K_{m*r})> d\,r\log m$
  -- Proposition 3.1 of the paper, the lower bound. "ch > x" is written "every k for which the
  -- graph is k-choosable has x < k".
  have h31 : ∃ d : ℝ, 0 < d ∧ ∀ m r : ℕ, 1 ≤ m → 2 ≤ r →
      ∀ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k →
        d * (r : ℝ) * Real.log (m : ℝ) < (k : ℝ) := sorry
  -- End of Section 3: the two propositions give the theorem, with c₁ = d and c₂ = c. Both
  -- hold on a larger range than the theorem's m, r ≥ 2 (deduction as in lane lowp's file).
  obtain ⟨c, hc, h21⟩ := h21
  obtain ⟨d, hd, h31⟩ := h31
  refine ⟨d, c, hd, hc, fun m r hm hr => ⟨?_, ?_⟩⟩
  · -- lower half: Proposition 3.1, its strict bound weakened to the theorem's ≤
    exact fun k hk => le_of_lt (h31 m r (by omega) hr k hk)
  · -- upper half: Proposition 2.1
    exact h21 m r hm (by omega)
