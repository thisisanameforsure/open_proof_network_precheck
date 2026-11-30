import Mathlib
import Defs.ListColouring
import Defs.CompleteMultipartite
import Nodes.«variant-c4814dac».Context

/-! The two remarks of the Introduction of N. Alon, "Choice numbers of graphs: a probabilistic
approach" (Combin. Probab. Comput. 1 (1992), 107–114), on the extreme cases of `K_{m*r}`.
With one class (`r = 1`) the graph has no edges and its choice number is 1; with classes of one
vertex (`m = 1`) it is the complete graph on `r` vertices and its choice number is `r`.
"`ch = x`" is written "`x`-choosable, and `k`-choosable for no `k < x`", so no infimum appears.
The first part needs `1 ≤ m`: with no vertices the graph is `0`-choosable. The second part
holds for every `r`, `r = 0` included. These stand beside the root of Erdős problem 753, which
does not use them. -/

/-- A graph on `n` vertices is `n`-choosable (used for the second remark). Hall's theorem
gives distinct representatives of the lists: any `t` of them together hold at least `n ≥ t`
colours; and a colouring with all colours distinct is proper. -/
private theorem Opn.isChoosable_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Opn.IsChoosable G (Fintype.card V) := by
  intro S hS
  classical
  have hall : ∀ s : Finset V, s.card ≤ (s.biUnion S).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · calc s.card ≤ Fintype.card V := Finset.card_le_univ s
        _ = (S v).card := (hS v).symm
        _ ≤ (s.biUnion S).card := Finset.card_le_card (Finset.subset_biUnion_of_mem S hv)
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective S).mp hall
  exact ⟨f, hf, fun v w hvw h => G.ne_of_adj hvw (hinj h)⟩

theorem Opn.alon_introduction_remarks :
    (∀ m : ℕ, 1 ≤ m → Opn.IsChoosable (Opn.completeMultipartite m 1) 1 ∧
      ¬ Opn.IsChoosable (Opn.completeMultipartite m 1) 0) ∧
    (∀ r : ℕ, Opn.IsChoosable (Opn.completeMultipartite 1 r) r ∧
      ∀ k : ℕ, k < r → ¬ Opn.IsChoosable (Opn.completeMultipartite 1 r) k) := by
  constructor
  · -- First remark: one class, so no edges. Any colour from each one-colour list is proper,
    -- and with `m ≥ 1` there is a vertex, so empty lists cannot be coloured from.
    intro m hm
    constructor
    · intro S hS
      have h : ∀ v, (S v).Nonempty := fun v =>
        Finset.card_pos.mp (by rw [hS v]; exact Nat.one_pos)
      exact ⟨fun v => (h v).choose, fun v => (h v).choose_spec,
        fun v w hvw => absurd (Subsingleton.elim v.1 w.1) hvw⟩
    · intro h
      obtain ⟨f, hf, _⟩ := h (fun _ => ∅) (fun _ => rfl)
      exact absurd (hf (⟨0, Nat.one_pos⟩, ⟨0, hm⟩)) (by simp)
  · -- Second remark: classes of one vertex, so the complete graph on `r` vertices.
    intro r
    constructor
    · -- `r`-choosable, as any graph on `r` vertices is
      have h := Opn.isChoosable_card (Opn.completeMultipartite 1 r)
      simpa using h
    · -- give every vertex the same `k < r` colours: a proper colouring of the complete graph
      -- would use `r` distinct colours out of `k`
      intro k hk h
      obtain ⟨f, hf, hadj⟩ := h (fun _ => Finset.range k) (fun _ => Finset.card_range k)
      have hinj : Function.Injective (fun i : Fin r => f (i, (0 : Fin 1))) := by
        intro i i2 h
        by_contra hne
        exact hadj (i, 0) (i2, 0) hne h
      have hle : (Finset.univ : Finset (Fin r)).card ≤ (Finset.range k).card :=
        Finset.card_le_card_of_injOn (fun i => f (i, (0 : Fin 1))) (fun i _ => hf (i, 0))
          hinj.injOn
      simp at hle
      omega
