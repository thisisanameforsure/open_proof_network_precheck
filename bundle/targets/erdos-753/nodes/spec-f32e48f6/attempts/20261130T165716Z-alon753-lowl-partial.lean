import Mathlib
import Defs.ListColouring
import Defs.ChoiceNumber
import Defs.CompleteMultipartite
import Nodes.«spec-f32e48f6».Context

/-! Proposition 3.1 of N. Alon, "Choice numbers of graphs: a probabilistic approach" (Combin.
Probab. Comput. 1 (1992), 107–114), the lower bound of Theorem 1.1: there is a positive
constant `d` such that for all `m ≥ 1` and `r ≥ 2` the choice number of the complete
`r`-partite graph `K_{m*r}` with `m` vertices in each class is greater than `d r log m`.
"`ch > x`" is written "every `k` for which the graph is `k`-choosable has `x < k`", so no
infimum appears. The logarithm is the natural one. The paper says "for all integers `m`"; the
statement starts at `m = 1`, since with `m = 0` the graph has no vertices. -/

theorem Opn.alon_proposition_3_1 :
    ∃ d : ℝ, 0 < d ∧ ∀ m r : ℕ, 1 ≤ m → 2 ≤ r →
      ∀ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k →
        d * (r : ℝ) * Real.log (m : ℝ) < (k : ℝ) := by
  -- approach: Alon's Section 3 proof: lists are the sets of the Lemma 3.2 family; a proper colouring has r disjoint colour classes, the smallest meets every list; d = c/20
  -- licence: CC-BY-4.0
  -- (This partial, its assembly and the carried proof of the counting step were written by lane lowp, pseudonym alon753-lowp; submitted by alon753-lowl.)
  have hboth :
      (∃ c : ℝ, 0 < c ∧ ∀ m r : ℕ, 1 ≤ m → 2 ≤ r →
        ∃ F : Fin m → Finset (Fin ⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊),
          (∀ j : Fin m, ⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊ ≤ 20 * (F j).card) ∧
          (r ≤ m → ∀ j : Fin m, ⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊ ≤ 10 * (F j).card) ∧
          ¬ ∃ X : Finset (Fin ⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊),
            (X.card : ℝ) ≤ c * Real.log (m : ℝ) ∧ ∀ j : Fin m, (X ∩ F j).Nonempty) ∧
      (∀ (m r s k : ℕ) (F : Fin m → Finset (Fin s)),
        1 ≤ r →
        (∀ j : Fin m, k ≤ (F j).card) →
        (¬ ∃ X : Finset (Fin s), X.card * r ≤ s ∧ ∀ j : Fin m, (X ∩ F j).Nonempty) →
          ¬ Opn.IsChoosable (Opn.completeMultipartite m r) k) := by
    refine ⟨?_, ?_⟩
    · -- label: Lemma 3.2: a family with no small hitting set
      -- claim: $\exists c>0\ \forall m\ge 1\ \forall r\ge 2\ \exists F_1,\dots,F_m\subseteq S,\ |S|=\lfloor c\,r\log m\rfloor:\ |F_j|\ge |S|/20\ (|F_j|\ge |S|/10\text{ if }r\le m)\text{ and no }X\subseteq S\text{ with }|X|\le c\log m\text{ meets every }F_j$
      -- Lemma 3.2 of Alon's paper (Section 3), with the floor on the size of the ground set
      -- written out and the two size bounds stated without division.
      have lemma_3_2 :
          ∃ c : ℝ, 0 < c ∧ ∀ m r : ℕ, 1 ≤ m → 2 ≤ r →
            ∃ F : Fin m → Finset (Fin ⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊),
              (∀ j : Fin m, ⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊ ≤ 20 * (F j).card) ∧
              (r ≤ m → ∀ j : Fin m, ⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊ ≤ 10 * (F j).card) ∧
              ¬ ∃ X : Finset (Fin ⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊),
                (X.card : ℝ) ≤ c * Real.log (m : ℝ) ∧ ∀ j : Fin m, (X ∩ F j).Nonempty := sorry
      exact lemma_3_2
    · -- label: Prop 3.1, counting step: a colour class meets every list
      -- claim: $r\ge 1,\ F_1,\dots,F_m\subseteq S,\ |S|=s,\ |F_j|\ge k,\text{ no }X\subseteq S\text{ with }|X|\,r\le s\text{ meets every }F_j\ \Longrightarrow\ K_{m*r}\text{ is not }k\text{-choosable}$
      -- The second paragraph of the proof of Proposition 3.1 in Alon's paper (Section 3):
      -- the vertex v_i^j gets the list F_j; the colour sets of the r vertex classes are
      -- pairwise disjoint, so one has at most |S|/r colours, and it meets every F_j.
      have prop_3_1_from_family :
          ∀ (m r s k : ℕ) (F : Fin m → Finset (Fin s)),
            1 ≤ r →
            (∀ j : Fin m, k ≤ (F j).card) →
            (¬ ∃ X : Finset (Fin s), X.card * r ≤ s ∧ ∀ j : Fin m, (X ∩ F j).Nonempty) →
              ¬ Opn.IsChoosable (Opn.completeMultipartite m r) k := sorry
      exact prop_3_1_from_family
  -- The assembly: the first paragraph of the paper's proof of Proposition 3.1.
  obtain ⟨hL, hP1⟩ := hboth
  -- Proof of Prop 3.1, first sentence: the constant is d = c/20, with c from Lemma 3.2.
  obtain ⟨c, hc, hL⟩ := hL
  refine ⟨c / 20, by positivity, ?_⟩
  intro m r hm hr k hch
  -- Suppose not: K_{m*r} is k-choosable for some k ≤ d r log m.
  by_contra hle
  rw [not_lt] at hle
  -- Second and third sentences: the colours are the points of the ground set S of the lemma
  -- (c r log m of them, floored), and F is the family it provides. Only the twentieth bound
  -- is used here.
  obtain ⟨F, h20, -, hX⟩ := hL m r hm hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
  have h0 : 0 ≤ c * (r : ℝ) * Real.log (m : ℝ) := by positivity
  -- (Lean only: the floor the paper leaves out) k ≤ (c/20) r log m gives 20 k ≤ ⌊c r log m⌋.
  have hks : 20 * k ≤ ⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  -- The size remark of the proof (each F_j has at least |S|/20 = d r log m points): lists of
  -- size k fit inside the F_j, and the counting
  -- step says K_{m*r} is then not k-choosable.
  refine hP1 m r _ k F (by omega) (fun j => by have := h20 j; omega) ?_ hch
  -- The bound on the smallest colour class (at most |S|/r = c log m colours): the small
  -- colour class of the counting step is small
  -- enough for the lemma, so it cannot meet every F_j.
  rintro ⟨X, hXs, hXhit⟩
  refine hX ⟨X, ?_, hXhit⟩
  have hs : ((⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ c * (r : ℝ) * Real.log (m : ℝ) :=
    Nat.floor_le h0
  have hXr : (X.card : ℝ) * (r : ℝ) ≤ ((⌊c * (r : ℝ) * Real.log (m : ℝ)⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hXs
  have h2 : (X.card : ℝ) * (r : ℝ) ≤ (c * Real.log (m : ℝ)) * (r : ℝ) := by linarith
  exact le_of_mul_le_mul_right h2 hrpos
