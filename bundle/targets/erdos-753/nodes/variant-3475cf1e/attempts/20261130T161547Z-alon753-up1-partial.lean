import Mathlib
import Defs.ListColouring
import Defs.ChoiceNumber
import Defs.CompleteMultipartite
import Nodes.«variant-3475cf1e».Context

open Filter Topology

/-! Corollary 1.3 of N. Alon, "Choice numbers of graphs: a probabilistic approach" (Combin.
Probab. Comput. 1 (1992), 107–114): there is a constant `c` such that almost every graph on
`n` labelled vertices has choice number at most `c · n · log log n / log n`. The random graph
`G(n, 1/2)` is the uniform distribution on the graphs with vertex set `Fin n`, so "the
probability tends to 1" is written "the proportion of such graphs tends to 1"; the proportion
is a count of graphs divided by the number of all graphs on `Fin n`. "`ch(G) ≤ x`" is written
"`G` is `k`-choosable for some `k ≤ x`". The logarithms are natural. It stands beside the root
of Erdős problem 753, which does not use it. -/

/-- B3 (as proved by lane `basics`): choosability passes down an injective homomorphism. -/
private theorem Opn.cor13_isChoosable_of_injective_hom {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (k : ℕ) (f : G →g H) :
    Function.Injective f → Opn.IsChoosable H k → Opn.IsChoosable G k := by
  intro hf hH S hS
  classical
  let T : W → Finset ℕ := fun w => if h : ∃ v, f v = w then S h.choose else Finset.range k
  have hT : ∀ w, (T w).card = k := by
    intro w
    simp only [T]
    split_ifs with h
    · exact hS _
    · exact Finset.card_range k
  obtain ⟨g, hg, hadj⟩ := hH T hT
  refine ⟨fun v => g (f v), fun v => ?_, fun v w hvw => hadj _ _ (f.map_adj hvw)⟩
  have h : ∃ v', f v' = f v := ⟨v, rfl⟩
  have hc : h.choose = v := hf h.choose_spec
  have hTv : T (f v) = S v := by
    simp only [T]
    rw [dif_pos h, hc]
  have := hg (f v)
  rw [hTv] at this
  exact this

/-- Corollary 1.3, the sentence "G is a subgraph of K_{m*r}": a graph on `Fin n` with a proper
colouring by `r` colours in which every colour is used at most `m` times is `k`-choosable
whenever `K_{m*r}` is. The vertex `v` goes to the class of its colour, at the position given by
its rank among the vertices of that colour. -/
private theorem Opn.cor13_choosable_of_coloring (n m r k : ℕ) (G : SimpleGraph (Fin n))
    (C : G.Coloring (Fin r))
    (hcls : ∀ i : Fin r, (Finset.univ.filter (fun v : Fin n => C v = i)).card ≤ m)
    (hK : Opn.IsChoosable (Opn.completeMultipartite m r) k) : Opn.IsChoosable G k := by
  classical
  -- rank of v inside its colour class
  let rk : Fin n → ℕ := fun v => (Finset.univ.filter (fun u : Fin n => u < v ∧ C u = C v)).card
  have hrk_lt : ∀ v, rk v < m := by
    intro v
    refine lt_of_lt_of_le ?_ (hcls (C v))
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨v, by simp, by simp⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2
  have hrk_mono : ∀ v w, v < w → C v = C w → rk v < rk w := by
    intro v w hvw hC
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨v, by simp [hvw, hC], by simp⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨lt_trans hu.1 hvw, hu.2.trans hC⟩
  let f : Fin n → Fin r × Fin m := fun v => (C v, ⟨rk v, hrk_lt v⟩)
  have hinj : Function.Injective f := by
    intro v w hvw
    have h1 : C v = C w := congrArg Prod.fst hvw
    have h2 : rk v = rk w := congrArg (fun p : Fin r × Fin m => (p.2 : ℕ)) hvw
    rcases lt_trichotomy v w with h | h | h
    · exact absurd h2 (ne_of_lt (hrk_mono v w h h1))
    · exact h
    · exact absurd h2.symm (ne_of_lt (hrk_mono w v h h1.symm))
  let F : G →g Opn.completeMultipartite m r :=
    ⟨f, fun {v w} hvw => C.valid hvw⟩
  exact Opn.cor13_isChoosable_of_injective_hom G _ k F hinj hK

/-- Corollary 1.3, the deduction for one graph (the paper's "Therefore, for r = n/log₂ n and
m = 2 log₂ n … G is a subgraph of K_{m*r} and hence ch(G) ≤ ch(K_{m*r}) = O(r log m)").
Here `r = ⌊C·n/log n⌋` is the number of colours and `m = ⌊2·log₂ n⌋` bounds a colour class,
because a colour class is an independent set. Valid for `n ≥ 21` (so that `log n ≥ 3`). -/
private theorem Opn.cor13_pointwise (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hP : ∀ m r : ℕ, 2 ≤ m → 1 ≤ r →
      ∃ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k ∧
        (k : ℝ) ≤ c * (r : ℝ) * Real.log (m : ℝ))
    (n : ℕ) (hn : 21 ≤ n) (G : SimpleGraph (Fin n))
    (hcol : G.Colorable ⌊C * (n : ℝ) / Real.log (n : ℝ)⌋₊)
    (hind : ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) →
      (s.card : ℝ) ≤ 2 * Real.logb 2 (n : ℝ)) :
    ∃ k : ℕ, Opn.IsChoosable G k ∧
      (k : ℝ) ≤ 2 * c * C * (n : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
  classical
  have hn21 : (21:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  -- log n ≥ 3
  have hL3 : 3 ≤ Real.log (n:ℝ) := by
    rw [Real.le_log_iff_exp_le hn0]
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ^ 3 < (2.72:ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by have := Real.exp_one_lt_d9; linarith) (Real.exp_pos 1).le (by norm_num)
    rw [h1]; norm_num at h2; linarith
  set L : ℝ := Real.log (n:ℝ) with hL
  have hl2 : (0.69:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlogb : Real.logb 2 (n:ℝ) = L / Real.log 2 := rfl
  -- 2 ≤ 2·log₂ n ≤ L·L
  have hM_lo : (2:ℝ) ≤ 2 * Real.logb 2 (n:ℝ) := by
    rw [hlogb, mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
  have hM_hi : 2 * Real.logb 2 (n:ℝ) ≤ L * L := by
    rw [hlogb, mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  -- the number of colours r and the class size m
  obtain ⟨C0⟩ : Nonempty (G.Coloring (Fin ⌊C * (n : ℝ) / L⌋₊)) := hcol
  have hr : 1 ≤ ⌊C * (n : ℝ) / L⌋₊ := Fin.pos (C0 ⟨0, by omega⟩)
  have hm : 2 ≤ ⌊2 * Real.logb 2 (n:ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast hM_lo)
  -- a colour class is independent, so it has at most 2 log₂ n, hence at most m, vertices
  have hcls : ∀ i : Fin ⌊C * (n : ℝ) / L⌋₊,
      (Finset.univ.filter (fun v : Fin n => C0 v = i)).card ≤ ⌊2 * Real.logb 2 (n:ℝ)⌋₊ := by
    intro i
    apply Nat.le_floor
    apply hind
    intro v hv w hw _ hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
    exact C0.valid hadj (hv.trans hw.symm)
  -- Proposition 2.1 for K_{m*r}, and G is a subgraph of it
  obtain ⟨k, hk, hkle⟩ := hP _ _ hm hr
  refine ⟨k, Opn.cor13_choosable_of_coloring n _ _ k G C0 hcls hk, ?_⟩
  -- the estimate c·r·log m ≤ 2cC·n·loglog n / log n
  have hL0 : 0 < L := by linarith
  have hr_le : (⌊C * (n : ℝ) / L⌋₊ : ℝ) ≤ C * (n : ℝ) / L := Nat.floor_le (by positivity)
  have hm_pos : (0:ℝ) < (⌊2 * Real.logb 2 (n:ℝ)⌋₊ : ℝ) := by
    have : (2:ℝ) ≤ (⌊2 * Real.logb 2 (n:ℝ)⌋₊ : ℝ) := by exact_mod_cast hm
    linarith
  have hm_le : (⌊2 * Real.logb 2 (n:ℝ)⌋₊ : ℝ) ≤ L * L :=
    le_trans (Nat.floor_le (by linarith)) hM_hi
  have hlogm : Real.log (⌊2 * Real.logb 2 (n:ℝ)⌋₊ : ℝ) ≤ 2 * Real.log L := by
    have := Real.log_le_log hm_pos hm_le
    rw [Real.log_mul hL0.ne' hL0.ne'] at this
    linarith
  have hlogm0 : 0 ≤ Real.log (⌊2 * Real.logb 2 (n:ℝ)⌋₊ : ℝ) :=
    Real.log_nonneg (by
      have : (2:ℝ) ≤ (⌊2 * Real.logb 2 (n:ℝ)⌋₊ : ℝ) := by exact_mod_cast hm
      linarith)
  have hr0 : (0:ℝ) ≤ (⌊C * (n : ℝ) / L⌋₊ : ℝ) := Nat.cast_nonneg _
  calc (k:ℝ) ≤ c * (⌊C * (n : ℝ) / L⌋₊ : ℝ) * Real.log (⌊2 * Real.logb 2 (n:ℝ)⌋₊ : ℝ) := hkle
    _ ≤ c * (C * (n : ℝ) / L) * (2 * Real.log L) := by
        apply mul_le_mul _ hlogm hlogm0 (by positivity)
        exact mul_le_mul_of_nonneg_left hr_le hc.le
    _ = 2 * c * C * (n : ℝ) * (Real.log L / L) := by ring

/-- Two events of proportion tending to 1 have an intersection of proportion tending to 1, and
so does any event containing it from some point on. (The paper's "almost surely … and almost
surely …, therefore almost surely".) -/
private theorem Opn.cor13_limit (X : ℕ → Type) [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (A B T : ∀ n, Set (X n)) (N : ℕ) (hsub : ∀ n, N ≤ n → A n ∩ B n ⊆ T n)
    (hA : Filter.Tendsto (fun n => ((A n).ncard : ℝ) / (Nat.card (X n) : ℝ))
      Filter.atTop (nhds 1))
    (hB : Filter.Tendsto (fun n => ((B n).ncard : ℝ) / (Nat.card (X n) : ℝ))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => ((T n).ncard : ℝ) / (Nat.card (X n) : ℝ))
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun n => ((A n).ncard : ℝ) / (Nat.card (X n) : ℝ)
      + ((B n).ncard : ℝ) / (Nat.card (X n) : ℝ) - 1) Filter.atTop (nhds 1) := by
    have := (hA.add hB).sub_const 1
    norm_num at this
    exact this
  have hcard : ∀ n, (0:ℝ) < (Nat.card (X n) : ℝ) := fun n => by exact_mod_cast Nat.card_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h1 : (A n).ncard + (B n).ncard = (A n ∪ B n).ncard + (A n ∩ B n).ncard :=
      (Set.ncard_union_add_ncard_inter (A n) (B n)).symm
    have h2 : (A n ∪ B n).ncard ≤ Nat.card (X n) := Set.ncard_le_card _
    have h3 : (A n ∩ B n).ncard ≤ (T n).ncard := Set.ncard_le_ncard (hsub n hn)
    have h4 : ((A n).ncard : ℝ) + ((B n).ncard : ℝ) ≤ (Nat.card (X n) : ℝ) + ((T n).ncard : ℝ) := by
      have : (A n).ncard + (B n).ncard ≤ Nat.card (X n) + (T n).ncard := by omega
      exact_mod_cast this
    rw [← add_div, sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_div, div_le_one (hcard n)]
    linarith
  · filter_upwards with n
    rw [div_le_one (hcard n)]
    exact_mod_cast Set.ncard_le_card _

/-- Corollary 1.3 from Proposition 2.1 and the two facts about the random graph that the paper
cites and does not prove: almost every graph on `n` labelled vertices (R1) has chromatic number
at most `C·n/log n`, and (R2) has no independent set of more than `2·log₂ n` vertices. -/
private theorem Opn.cor13_of_cited :
    (∃ c : ℝ, 0 < c ∧ ∀ m r : ℕ, 2 ≤ m → 1 ≤ r →
      ∃ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k ∧
        (k : ℝ) ≤ c * (r : ℝ) * Real.log (m : ℝ)) →
    (∃ C : ℝ, 0 < C ∧
      Tendsto
        (fun n : ℕ =>
          (({G : SimpleGraph (Fin n) | G.Colorable ⌊C * (n : ℝ) / Real.log (n : ℝ)⌋₊}.ncard : ℝ))
            / (Nat.card (SimpleGraph (Fin n)) : ℝ))
        atTop (𝓝 1)) →
    Tendsto
        (fun n : ℕ =>
          (({G : SimpleGraph (Fin n) | ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) →
              (s.card : ℝ) ≤ 2 * Real.logb 2 (n : ℝ)}.ncard : ℝ))
            / (Nat.card (SimpleGraph (Fin n)) : ℝ))
        atTop (𝓝 1) →
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun n : ℕ =>
          (({G : SimpleGraph (Fin n) | ∃ k : ℕ, Opn.IsChoosable G k ∧
              (k : ℝ) ≤ c * (n : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))}.ncard : ℝ))
            / (Nat.card (SimpleGraph (Fin n)) : ℝ))
        atTop (𝓝 1) := by
  intro hprop hR1 hR2
  -- the constant of Proposition 2.1 and the constant of the chromatic number bound
  obtain ⟨c, hc, hP⟩ := hprop
  obtain ⟨C, hC, hR1⟩ := hR1
  refine ⟨2 * c * C, by positivity, ?_⟩
  -- almost every graph has both cited properties; each such graph on n ≥ 21 vertices is good
  refine Opn.cor13_limit (fun n => SimpleGraph (Fin n)) _ _ _ 21 ?_ hR1 hR2
  intro n hn G hG
  exact Opn.cor13_pointwise c C hc hC hP n hn G hG.1 hG.2

theorem Opn.alon_corollary_1_3 :
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun n : ℕ =>
          (({G : SimpleGraph (Fin n) | ∃ k : ℕ, Opn.IsChoosable G k ∧
              (k : ℝ) ≤ c * (n : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))}.ncard : ℝ))
            / (Nat.card (SimpleGraph (Fin n)) : ℝ))
        atTop (𝓝 1) := by
  -- approach: Alon's deduction (Section 4): almost every graph has a proper colouring with O(n/log n) colours and colour classes of at most 2 log_2 n vertices, so it lies in K_{m*r} and Proposition 2.1 applies; the two cited random-graph facts are holes
  -- licence: CC-BY-4.0
  -- label: Proposition 2.1
  -- claim: $\exists c>0\ \forall m\ge 2\ \forall r\ge 1\ \exists k\in\mathbb{N}:\ K_{m*r}\text{ is }k\text{-choosable and }k\le c\,r\log m$
  -- Proposition 2.1 of the paper, the upper bound for the choice number of the complete
  -- r-partite graph with m vertices in each class; r may exceed m.
  have hProp : ∃ c : ℝ, 0 < c ∧ ∀ m r : ℕ, 2 ≤ m → 1 ≤ r →
      ∃ k : ℕ, Opn.IsChoosable (Opn.completeMultipartite m r) k ∧
        (k : ℝ) ≤ c * (r : ℝ) * Real.log (m : ℝ) := sorry
  -- label: Cited in Cor 1.3: chromatic number O(n/log n) a.s.
  -- claim: $\exists C>0:\ \frac{\#\{G\text{ on }\{0,\dots,n-1\}:\ \chi(G)\le\lfloor C\,n/\log n\rfloor\}}{\#\{G\text{ on }\{0,\dots,n-1\}\}}\to 1\ (n\to\infty)$
  -- The first fact the proof of Corollary 1.3 cites (the paper refers to Bollobas and notes
  -- that the O(n / log n) estimate suffices): the proportion of graphs on n labelled vertices
  -- that can be properly coloured with floor(C n / log n) colours tends to 1. The logarithm is
  -- natural; the quotient C n / log n is real and is rounded down.
  have hR1 : ∃ C : ℝ, 0 < C ∧
      Tendsto
        (fun n : ℕ =>
          (({G : SimpleGraph (Fin n) | G.Colorable ⌊C * (n : ℝ) / Real.log (n : ℝ)⌋₊}.ncard : ℝ))
            / (Nat.card (SimpleGraph (Fin n)) : ℝ))
        atTop (𝓝 1) := sorry
  -- label: Cited in Cor 1.3: no independent set above 2 log_2 n
  -- claim: $\frac{\#\{G\text{ on }\{0,\dots,n-1\}:\ \text{every independent set of }G\text{ has at most }2\log_2 n\text{ vertices}\}}{\#\{G\text{ on }\{0,\dots,n-1\}\}}\to 1\ (n\to\infty)$
  -- The second fact the proof of Corollary 1.3 cites: the proportion of graphs on n labelled
  -- vertices in which every independent set has at most 2 log_2 n vertices tends to 1. The
  -- bound 2 log_2 n is a real number and is not rounded.
  have hR2 : Tendsto
        (fun n : ℕ =>
          (({G : SimpleGraph (Fin n) | ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) →
              (s.card : ℝ) ≤ 2 * Real.logb 2 (n : ℝ)}.ncard : ℝ))
            / (Nat.card (SimpleGraph (Fin n)) : ℝ))
        atTop (𝓝 1) := sorry
  -- The assembly (proved): the paper's own deduction, in the helper `Opn.cor13_of_cited`.
  -- Step 1 (paper: "for r = n / log_2 n and m = 2 log_2 n, almost surely G has a proper
  -- colouring with r colours in which no colour appears more than m times"): a colour class is
  -- an independent set (helper `Opn.cor13_pointwise`), and two almost sure events hold together
  -- almost surely (helper `Opn.cor13_limit`; a count, since G(n,1/2) is uniform).
  -- Step 2 (paper: "G is almost surely a subgraph of K_{m*r}"): helper
  -- `Opn.cor13_choosable_of_coloring`, the vertex goes to the class of its colour.
  -- Step 3 (paper: "ch(G) <= ch(K_{m*r}) = O(r log m) = O(n log log n / log n)"): Proposition
  -- 2.1 and the estimate log m <= 2 log log n for n >= 21, in `Opn.cor13_pointwise`.
  exact Opn.cor13_of_cited hProp hR1 hR2
