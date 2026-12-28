import Mathlib
import Defs.Local
import Nodes.«variant-c1434a4d».Context
open Erdos1111

/- Haowei Li, https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/
/- Chenghua Liu and Boning Meng, “A disproof of the El-Zahar–Erdős conjecture”,
https://arxiv.org/abs/2611.24735. The probabilistic construction is formalized by LDJAI.
Source code: proofs/Erdos1111.erdos_1111.lean at Left to Solve, commit
cfc013403c8f4d01fca894a663a24bad8223e6b5, Apache-2.0. Copyright 2026
Guillaume Baud and the Left to Solve contributors.
Vertex-critical refinement, adaptation and verification by Haowei Li,
https://orcid.org/0000-0002-1268-6586, math-volunteer-bc355864, with OpenAI Codex. -/

private lemma Erdos640Reduction.high_iff_not_colorable {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    ((n+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber ↔ ¬ G.Colorable n := by
  rw [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top n), ← not_le,
    SimpleGraph.chromaticNumber_le_iff_colorable]

private noncomputable def Erdos1111Blocks.Anti {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

private noncomputable def Erdos1111Blocks.Cut {r : ℕ} (F : Fin r → Fin r → Prop) : Prop :=
  ∃ s : ℕ, ∀ i j, F i j → i.val ≤ s ∧ s < j.val

private theorem Erdos1111Blocks.cut_alternative {r : ℕ} (F H : Fin r → Fin r → Prop)
    (hord : ∀ i j, F i j ∨ H i j → i < j)
    (hFH : ∀ i j k l, F i j → H k l → i < k → j < l → False)
    (hHF : ∀ i j k l, H i j → F k l → i < k → j < l → False) :
    Erdos1111Blocks.Cut F ∨ Erdos1111Blocks.Cut H := by
  classical
  let rights := Finset.univ.filter (fun j => ∃ i, F i j ∨ H i j)
  by_cases h : rights.Nonempty
  · let j := rights.min' h
    obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp (rights.min'_mem h)).2
    let lefts := Finset.univ.filter (fun i => F i j ∨ H i j)
    have h' : lefts.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let i := lefts.max' h'
    have hi : F i j ∨ H i j := (Finset.mem_filter.mp (lefts.max'_mem h')).2
    have hij := hord i j hi
    have hbound : ∀ k l, F k l ∨ H k l → j ≤ l ∧ (j = l → k ≤ i) := by
      intro k l hk
      refine ⟨rights.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk⟩), ?_⟩
      rintro rfl
      exact lefts.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    rcases hi with hi | hi
    · right
      refine ⟨i.val, fun k l hk => ?_⟩
      obtain ⟨hl, hsame⟩ := hbound k l (Or.inr hk)
      refine ⟨?_, lt_of_lt_of_le hij hl⟩
      rcases hl.eq_or_lt with he | he
      · exact hsame he
      · exact le_of_not_gt fun hlt => hFH i j k l hi hk hlt he
    · left
      refine ⟨i.val, fun k l hk => ?_⟩
      obtain ⟨hl, hsame⟩ := hbound k l (Or.inl hk)
      refine ⟨?_, lt_of_lt_of_le hij hl⟩
      rcases hl.eq_or_lt with he | he
      · exact hsame he
      · exact le_of_not_gt fun hlt => hHF i j k l hi hk hlt he
  · left
    exact ⟨0, fun i j hij => (h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Or.inl hij⟩⟩).elim⟩

private noncomputable def Erdos1111Blocks.mass {V : Type*} {r : ℕ} (b : V → Fin r) (X : Set V) (i : Fin r) : ℕ :=
  Nat.card {v : V // v ∈ X ∧ b v = i}

private noncomputable def Erdos1111Blocks.Strong {V : Type*} {r : ℕ} (b : V → Fin r) (w : Fin r → Fin r → ℕ) (X : Set V) (i j : Fin r) : Prop :=
  i < j ∧ w i j < Erdos1111Blocks.mass b X i ∧ w i j < Erdos1111Blocks.mass b X j

private noncomputable def Erdos1111Blocks.Later {r : ℕ} (i j k l : Fin r) : Prop := j < l ∨ (j = l ∧ k < i)

private theorem Erdos1111Blocks.no_cross {V : Type*} {r : ℕ} {G : SimpleGraph V} {b : V → Fin r} {w m : Fin r → Fin r → ℕ}
    (ordered : ∀ i j k l, i < j → k < l → Erdos1111Blocks.Later i j k l → m k l ≤ w i j + 1)
    (mix : ∀ (A B : Set V) i j, i < j → m i j ≤ Erdos1111Blocks.mass b A i → m i j ≤ Erdos1111Blocks.mass b B j →
      ∃ a ∈ A, ∃ z ∈ B, G.Adj a z)
    {A B : Set V} (h : Erdos1111Blocks.Anti G A B) (i j k l : Fin r)
    (ha : Erdos1111Blocks.Strong b w A i j) (hb : Erdos1111Blocks.Strong b w B k l) (hik : i < k) (hjl : j < l) : False := by
  have hil := hik.trans hb.1
  have h1 := ordered i j i l ha.1 hil (Or.inl hjl)
  have h2 := ordered k l i l hb.1 hil (Or.inr ⟨rfl, hik⟩)
  obtain ⟨a, hA, z, hB, hadj⟩ := mix A B i l hil (h1.trans ha.2.1) (h2.trans hb.2.2)
  exact h.2 a hA z hB hadj

private noncomputable def Erdos1111Blocks.WeakGraph {V : Type*} {r : ℕ} (G : SimpleGraph V) (b : V → Fin r) (w : Fin r → Fin r → ℕ) (X : Set V) :
    SimpleGraph X where
  Adj u v := G.Adj u.val v.val ∧ ¬ Erdos1111Blocks.Strong b w X (b u) (b v) ∧ ¬ Erdos1111Blocks.Strong b w X (b v) (b u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem Erdos1111Blocks.color_of_cut {V : Type*} {r : ℕ} (G : SimpleGraph V) (b : V → Fin r) (w : Fin r → Fin r → ℕ) (X : Set V)
    (q : ℕ) (weak : (Erdos1111Blocks.WeakGraph G b w X).Colorable q) (hc : Erdos1111Blocks.Cut (Erdos1111Blocks.Strong b w X)) :
    (G.induce X).Colorable (2*q) := by
  classical
  obtain ⟨s, hs⟩ := hc
  obtain ⟨c⟩ := weak
  let color (x : X) : Bool × Fin q := (Decidable.decide ((b x).val ≤ s), c x)
  let C : (G.induce X).Coloring (Bool × Fin q) := SimpleGraph.Coloring.mk color (by
    intro x y hxy he
    have hside : ((b x).val ≤ s) ↔ ((b y).val ≤ s) := by
      simpa [color] using congrArg Prod.fst he
    have hweak : (Erdos1111Blocks.WeakGraph G b w X).Adj x y := by
      refine ⟨hxy, fun h => ?_, fun h => ?_⟩
      · obtain ⟨hx, hy⟩ := hs _ _ h
        exact (not_lt_of_ge (hside.mp hx)) hy
      · obtain ⟨hy, hx⟩ := hs _ _ h
        exact (not_lt_of_ge (hside.mpr hy)) hx
    exact c.valid hweak (congrArg Prod.snd he))
  simpa using C.colorable

private theorem Erdos1111Blocks.six_color_side {V : Type*} {r : ℕ} {G : SimpleGraph V} (b : V → Fin r) (w m : Fin r → Fin r → ℕ)
    (ordered : ∀ i j k l, i < j → k < l → Erdos1111Blocks.Later i j k l → m k l ≤ w i j + 1)
    (mix : ∀ (A B : Set V) i j, i < j → m i j ≤ Erdos1111Blocks.mass b A i → m i j ≤ Erdos1111Blocks.mass b B j →
      ∃ a ∈ A, ∃ z ∈ B, G.Adj a z)
    (weak : ∀ X, (Erdos1111Blocks.WeakGraph G b w X).Colorable 3)
    {A B : Set V} (h : Erdos1111Blocks.Anti G A B) : (G.induce A).Colorable 6 ∨ (G.induce B).Colorable 6 := by
  have h' : Erdos1111Blocks.Anti G B A := ⟨h.1.symm, fun z hz a ha e => h.2 a ha z hz e.symm⟩
  have hc := Erdos1111Blocks.cut_alternative (Erdos1111Blocks.Strong b w A) (Erdos1111Blocks.Strong b w B)
    (fun _ _ hh => hh.elim And.left And.left) (Erdos1111Blocks.no_cross ordered mix h) (Erdos1111Blocks.no_cross ordered mix h')
  exact hc.imp (Erdos1111Blocks.color_of_cut G b w A 3 (weak A)) (Erdos1111Blocks.color_of_cut G b w B 3 (weak B))

private noncomputable def Erdos1111Sparsity.neighbors {V : Type*} (G : SimpleGraph V) (X : Finset V) (v : V) : Finset V := by
  classical exact X.filter (G.Adj v)

private lemma Erdos1111Sparsity.mem_neighbors {V : Type*} {G : SimpleGraph V} {X : Finset V} {v y : V} :
    y ∈ Erdos1111Sparsity.neighbors G X v ↔ y ∈ X ∧ G.Adj v y := by classical simp [Erdos1111Sparsity.neighbors]

private theorem Erdos1111Sparsity.greedy {V : Type*} (G : SimpleGraph V) (q : ℕ) (hq : 0 < q) (X : Finset V)
    (sparse : ∀ Y ⊆ X, Y.Nonempty → ∃ v ∈ Y, (Erdos1111Sparsity.neighbors G Y v).card < q) :
    ∃ f : V → Fin q, ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v := by
  classical
  induction X using Finset.strongInductionOn
  rename_i X ih
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact ⟨fun _ => ⟨0,hq⟩, by simp⟩
  obtain ⟨v,hv,hd⟩ := sparse X (Finset.Subset.rfl) hX
  obtain ⟨f,hf⟩ := ih (X.erase v) (Finset.erase_ssubset hv)
    (fun Y hY => sparse Y (hY.trans (Finset.erase_subset _ _)))
  have hcard : ((Erdos1111Sparsity.neighbors G X v).image f).card < (Finset.univ : Finset (Fin q)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using lt_of_le_of_lt Finset.card_image_le hd
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨Function.update f v c, ?_⟩
  intro x hx y hy hxy
  by_cases he : x = v
  · subst x
    rw [Function.update_self, Function.update_of_ne hxy.ne.symm]
    exact fun eq => hc (eq ▸ Finset.mem_image_of_mem f (Erdos1111Sparsity.mem_neighbors.mpr ⟨hy,hxy⟩))
  · by_cases he' : y = v
    · subst y
      rw [Function.update_of_ne he, Function.update_self]
      exact fun eq => hc (eq ▸ Finset.mem_image_of_mem f (Erdos1111Sparsity.mem_neighbors.mpr ⟨hx,hxy.symm⟩))
    · rw [Function.update_of_ne he, Function.update_of_ne he']
      exact hf x (Finset.mem_erase.mpr ⟨he,hx⟩) y (Finset.mem_erase.mpr ⟨he',hy⟩) hxy

private noncomputable def Erdos1111Sparsity.WeakAmbient {V : Type*} {r : ℕ} (G : SimpleGraph V) (b : V → Fin r) (w : Fin r → Fin r → ℕ) (X : Set V) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ Erdos1111Blocks.Strong b w X (b u) (b v) ∧ ¬ Erdos1111Blocks.Strong b w X (b v) (b u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem Erdos1111Sparsity.mass_mono {V : Type*} [Finite V] {r : ℕ} (b : V → Fin r) {X Y : Set V} (h : X ⊆ Y) (i : Fin r) :
    Erdos1111Blocks.mass b X i ≤ Erdos1111Blocks.mass b Y i := by
  let f : {v : V // v ∈ X ∧ b v = i} → {v : V // v ∈ Y ∧ b v = i} :=
    fun x => ⟨x.val,h x.property.1,x.property.2⟩
  exact Nat.card_le_card_of_injective f (fun x y e => Subtype.ext (congrArg (fun z : {v : V // v ∈ Y ∧ b v = i} => z.val) e))

private lemma Erdos1111Sparsity.strong_mono {V : Type*} [Finite V] {r : ℕ} {b : V → Fin r} {w} {X Y : Set V} (h : X ⊆ Y) {i j}
    (hs : Erdos1111Blocks.Strong b w X i j) : Erdos1111Blocks.Strong b w Y i j :=
  ⟨hs.1,lt_of_lt_of_le hs.2.1 (Erdos1111Sparsity.mass_mono b h i),lt_of_lt_of_le hs.2.2 (Erdos1111Sparsity.mass_mono b h j)⟩

private noncomputable def Erdos1111Sparsity.Sparse {V : Type*} [Fintype V] {r : ℕ} (G : SimpleGraph V) (b : V → Fin r) (w : Fin r → Fin r → ℕ) :
    Prop := ∀ Y : Finset V, Y.Nonempty →
      (∑ v ∈ Y, (Erdos1111Sparsity.neighbors (Erdos1111Sparsity.WeakAmbient G b w (Y : Set V)) Y v).card) < 3*Y.card

private theorem Erdos1111Sparsity.weak_three_colorable {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V} {b : V → Fin r} {w}
    (h : Erdos1111Sparsity.Sparse G b w) (X : Set V) : (Erdos1111Blocks.WeakGraph G b w X).Colorable 3 := by
  classical
  have hs : ∀ Y ⊆ X.toFinset, Y.Nonempty → ∃ v ∈ Y, (Erdos1111Sparsity.neighbors (Erdos1111Sparsity.WeakAmbient G b w X) Y v).card < 3 := by
    intro Y hY ne
    have sub : (Y : Set V) ⊆ X := fun v hv => Set.mem_toFinset.mp (hY hv)
    by_contra! hbad
    have hh : 3 * Y.card ≤ ∑ v ∈ Y, (Erdos1111Sparsity.neighbors (Erdos1111Sparsity.WeakAmbient G b w (Y : Set V)) Y v).card := by
      calc
        3 * Y.card = ∑ _ ∈ Y, 3 := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun v hv => le_trans (hbad v hv) (Finset.card_le_card (by
          intro a ha
          obtain ⟨hay,he,h₁,h₂⟩ := Erdos1111Sparsity.mem_neighbors.mp ha
          exact Erdos1111Sparsity.mem_neighbors.mpr ⟨hay,he,fun k => h₁ (Erdos1111Sparsity.strong_mono sub k),fun k => h₂ (Erdos1111Sparsity.strong_mono sub k)⟩))
    exact (h Y ne).not_ge hh
  obtain ⟨f,hf⟩ := Erdos1111Sparsity.greedy (Erdos1111Sparsity.WeakAmbient G b w X) 3 (by decide) _ hs
  exact ⟨SimpleGraph.Coloring.mk (fun x => f x.val) (fun {x y} e =>
    hf x.val (Set.mem_toFinset.mpr x.property) y.val (Set.mem_toFinset.mpr y.property) e)⟩

private theorem Erdos1111Sparsity.six_color_of_sparse {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V}
    (b : V → Fin r) (w m : Fin r → Fin r → ℕ)
    (ordered : ∀ i j k l, i < j → k < l → Erdos1111Blocks.Later i j k l → m k l ≤ w i j + 1)
    (mix : ∀ (A B : Set V) i j, i < j → m i j ≤ Erdos1111Blocks.mass b A i → m i j ≤ Erdos1111Blocks.mass b B j →
      ∃ a ∈ A, ∃ z ∈ B, G.Adj a z) (h : Erdos1111Sparsity.Sparse G b w)
    {A B : Set V} (hab : Erdos1111Blocks.Anti G A B) : (G.induce A).Colorable 6 ∨ (G.induce B).Colorable 6 :=
  Erdos1111Blocks.six_color_side b w m ordered mix (Erdos1111Sparsity.weak_three_colorable h) hab

private noncomputable def Erdos1111Transfer.OneSide {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ A B, Erdos1111Blocks.Anti G A B → (G.induce A).Colorable n ∨ (G.induce B).Colorable n

private theorem Erdos1111Transfer.oneSide_induce {V : Type*} {G : SimpleGraph V} {n : ℕ} (h : Erdos1111Transfer.OneSide G n) (S : Set V) : Erdos1111Transfer.OneSide (G.induce S) n := by
  intro A B hAB
  let f : S → V := Subtype.val
  have him : Erdos1111Blocks.Anti G (f '' A) (f '' B) := by
    constructor
    · apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
      exact Set.disjoint_left.mp hAB.1 ha (Subtype.val_injective he ▸ hb)
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact hAB.2 a ha b hb
  have pull : ∀ X : Set S, (G.induce (f '' X)).Colorable n →
      ((G.induce S).induce X).Colorable n := by
    intro X hc
    apply SimpleGraph.Colorable.of_hom _ hc
    exact ⟨fun x => ⟨f x.val, x.val, x.property, rfl⟩, fun e => e⟩
  exact (h _ _ him).imp (pull A) (pull B)

private noncomputable def Erdos1111Endgame.Mixing {V : Type*} {r : ℕ} (G : SimpleGraph V) (b : V → Fin r) (m : Fin r → Fin r → ℕ) :=
  ∀ (A B : Set V) i j, i < j → m i j ≤ Erdos1111Blocks.mass b A i → m i j ≤ Erdos1111Blocks.mass b B j →
    ∃ a ∈ A, ∃ z ∈ B, G.Adj a z

private lemma Erdos1111Endgame.mass_filter {V : Type*} {r : ℕ} (b : V → Fin r) (I : Finset V) (i : Fin r) :
    Erdos1111Blocks.mass b (I : Set V) i = (I.filter (fun v => b v = i)).card := by
  classical
  let e : {v : V // v ∈ (I : Set V) ∧ b v = i} ≃ ↥(I.filter (fun v => b v = i)) :=
    Equiv.subtypeEquivRight (fun v => by simp)
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

private lemma Erdos1111Endgame.card_eq_sum_mass {V : Type*} {r : ℕ} (b : V → Fin r) (I : Finset V) :
    I.card = ∑ i, Erdos1111Blocks.mass b (I : Set V) i := by
  classical
  simp_rw [Erdos1111Endgame.mass_filter]
  exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

private theorem Erdos1111Endgame.independent_bound {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V} (b : V → Fin r) (m : Fin r → Fin r → ℕ)
    (mix : Erdos1111Endgame.Mixing G b m) (n t : ℕ) (blocks : ∀ i, Erdos1111Blocks.mass b Set.univ i ≤ n)
    (cutoff : ∀ i j, i < j → m i j ≤ t) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : I.card ≤ n+r*t := by
  classical
  let a (i : Fin r) := Erdos1111Blocks.mass b (I : Set V) i
  have unique : ∀ i j, i < j → t ≤ a i → t ≤ a j → False := by
    intro i j hij hi hj
    obtain ⟨x,hx,y,hy,e⟩ := mix I I i j hij ((cutoff i j hij).trans hi) ((cutoff i j hij).trans hj)
    exact ind x hx y hy e
  rw [Erdos1111Endgame.card_eq_sum_mass b I]
  by_cases h : ∃ i, t ≤ a i
  · obtain ⟨i,hi⟩ := h
    have point : ∀ j, a j ≤ (if j = i then n else 0) + t := by
      intro j
      by_cases e : j = i
      · subst j
        have hc := (Erdos1111Sparsity.mass_mono b (Set.subset_univ (I : Set V)) i).trans (blocks i)
        simpa [a] using le_trans hc (Nat.le_add_right n t)
      · have : ¬ t ≤ a j := by
          intro hj
          rcases lt_or_gt_of_ne e with hj' | hj'
          · exact unique j i hj' hj hi
          · exact unique i j hj' hi hj
        simp [e]
        omega
    calc
      ∑ j, Erdos1111Blocks.mass b (I : Set V) j ≤ ∑ j, ((if j = i then n else 0) + t) := Finset.sum_le_sum fun j _ => point j
      _ = _ := by simp [Finset.sum_add_distrib]
  · have bound : (∑ i, a i) ≤ ∑ _ : Fin r, t := Finset.sum_le_sum fun i _ => le_of_lt (lt_of_not_ge fun e => h ⟨i,e⟩)
    simpa [a] using bound.trans (by simp)

private theorem Erdos1111Endgame.size_of_colorable {V : Type*} {G : SimpleGraph V} (S : Finset V) (q K : ℕ)
    (bound : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ K)
    (hc : (G.induce (S : Set V)).Colorable q) : S.card ≤ q*K := by
  classical
  obtain ⟨c⟩ := hc
  let f : ↥S → Fin q := fun v => c v
  have ha (j : Fin q) : (Finset.univ.filter (fun v : ↥S => f v = j)).card ≤ K := by
    let I := (Finset.univ.filter (fun v : ↥S => f v = j)).map (Function.Embedding.subtype (· ∈ S))
    have h := bound I (by
      intro x hx y hy e
      change x ∈ (Finset.univ.filter (fun v : ↥S => f v = j)).map _ at hx
      change y ∈ (Finset.univ.filter (fun v : ↥S => f v = j)).map _ at hy
      obtain ⟨x',hx',ex⟩ := Finset.mem_map.mp hx
      obtain ⟨y',hy',ey⟩ := Finset.mem_map.mp hy
      have ex' : x'.val = x := ex
      have ey' : y'.val = y := ey
      have hxy : (G.induce (S : Set V)).Adj x' y' := by
        change G.Adj x'.val y'.val
        simpa [ex',ey'] using e
      exact c.valid hxy ((show f x' = j from (Finset.mem_filter.mp hx').2).trans
        (show f y' = j from (Finset.mem_filter.mp hy').2).symm))
    simpa [I] using h
  have he := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ↥S)) (t := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _)
  have h := (le_of_eq he).trans (Finset.sum_le_sum (s := Finset.univ) fun j _ => ha j)
  simpa using h

private noncomputable def Erdos1111Endgame.triangles {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter (G.IsNClique 3)

private theorem Erdos1111Endgame.clear_triangles {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, Fintype.card V ≤ S.card + (Erdos1111Endgame.triangles G).card ∧ (G.induce (S : Set V)).CliqueFree 3 := by
  classical
  let T := Erdos1111Endgame.triangles G
  have hne (s : ↥T) : s.val.Nonempty := by
    have h := (Finset.mem_filter.mp s.property).2
    have h3 : s.val.card = 3 := (show G.IsNClique 3 s.val from h).2
    exact Finset.card_pos.mp (by omega)
  let bad := Finset.univ.image (fun s : ↥T => (hne s).choose)
  let S := Finset.univ \ bad
  refine ⟨S, ?_, ?_⟩
  · have h1 := Finset.card_sdiff_add_card_eq_card (show bad ⊆ (Finset.univ : Finset V) from Finset.subset_univ _)
    have h2 : bad.card ≤ (Erdos1111Endgame.triangles G).card := by
      simpa [bad,T] using (Finset.card_image_le (s := (Finset.univ : Finset ↥T)) (f := fun s : ↥T => (hne s).choose))
    simp only [Finset.card_univ] at h1
    change Fintype.card V ≤ (Finset.univ \ bad).card + (Erdos1111Endgame.triangles G).card
    omega
  · intro s hs
    let z := s.map (Function.Embedding.subtype (· ∈ S))
    have hz : G.IsNClique 3 z := (SimpleGraph.isNClique_induce_iff (S : Set V) s 3).mp hs
    let u : ↥T := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
    have hbad : (hne u).choose ∈ bad := Finset.mem_image_of_mem _ (Finset.mem_univ u)
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp (hne u).choose_spec
    have ev : v.val = (hne u).choose := hv
    exact (Finset.mem_sdiff.mp v.property).2 (ev.symm ▸ hbad)

private noncomputable def Erdos1111Endgame.BlockRealization : Prop :=
  ∀ d : ℕ, let r := 2*d+2
    ∃ t : ℕ, 0 < t ∧
    ∃ G : SimpleGraph (Fin r × Fin (r*t)), ∃ w m : Fin r → Fin r → ℕ,
      (∀ i j k l, i < j → k < l → Erdos1111Blocks.Later i j k l → m k l ≤ w i j + 1) ∧
      (∀ i j, i < j → m i j ≤ t) ∧ Erdos1111Endgame.Mixing G Prod.fst m ∧ Erdos1111Sparsity.Sparse G Prod.fst w ∧
      (Erdos1111Endgame.triangles G).card ≤ r*t

private theorem Erdos1111Endgame.counterexamples (sample : Erdos1111Endgame.BlockRealization) (d : ℕ) :
    ∃ N : ℕ, ∃ S : Finset (Fin (2*d+2) × Fin N),
      ∃ H : SimpleGraph (S : Set (Fin (2*d+2) × Fin N)),
      H.CliqueFree 3 ∧ (d : ℕ∞) ≤ H.chromaticNumber ∧ Erdos1111Transfer.OneSide H 6 := by
  classical
  let r := 2*d+2
  obtain ⟨t,ht,G,w,m,order,cutoff,mix,hs,htri⟩ := sample d
  let n := r*t
  have hn : 0 < n := Nat.mul_pos (by dsimp [r]; omega) ht
  have blocks (i : Fin r) : Erdos1111Blocks.mass (Prod.fst : Fin r × Fin n → Fin r) Set.univ i ≤ n := by
    let f (v : {v : Fin r × Fin n // v ∈ (Set.univ : Set (Fin r × Fin n)) ∧ v.1 = i}) : Fin n := v.val.2
    have hf : Function.Injective f := by
      intro x y he
      exact Subtype.ext (Prod.ext (x.property.2.trans y.property.2.symm) he)
    simpa [Erdos1111Blocks.mass] using Nat.card_le_card_of_injective f hf
  obtain ⟨S,hsize,hfree⟩ := Erdos1111Endgame.clear_triangles G
  refine ⟨n,S,G.induce (S : Set _),hfree,?_,
    Erdos1111Transfer.oneSide_induce (fun _ _ h => Erdos1111Sparsity.six_color_of_sparse Prod.fst w m order mix hs h) _⟩
  cases d with
  | zero => simp
  | succ a =>
    apply Erdos640Reduction.high_iff_not_colorable.mpr
    intro hc
    have hsmall := Erdos1111Endgame.size_of_colorable S a (n+r*t)
      (Erdos1111Endgame.independent_bound Prod.fst m mix n t blocks cutoff) hc
    have hsize' : r*n ≤ S.card + (Erdos1111Endgame.triangles G).card := by simpa [r,n] using hsize
    change (Erdos1111Endgame.triangles G).card ≤ n at htri
    have hh : r*n ≤ a*(n+n)+n := hsize'.trans (Nat.add_le_add hsmall htri)
    dsimp [r] at hh
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.two_mul] at hh
    omega

private noncomputable def Erdos1111Sampling.weight {E : Type*} [Fintype E] (p : E → Bool → NNReal) (x : E → Bool) : NNReal := ∏ e, p e (x e)

private noncomputable def Erdos1111Sampling.prob {E : Type*} [Fintype E] [DecidableEq E] (p : E → Bool → NNReal) (A : (E → Bool) → Prop) : NNReal := by
  classical exact ∑ x, if A x then Erdos1111Sampling.weight p x else 0

private theorem Erdos1111Sampling.expectation_product {E : Type*} [Fintype E] [DecidableEq E] (p f : E → Bool → NNReal) :
    (∑ x, Erdos1111Sampling.weight p x * ∏ e, f e (x e)) =
      ∏ e, (p e Bool.false * f e Bool.false + p e Bool.true * f e Bool.true) := by
  classical
  simp only [Erdos1111Sampling.weight, ← Finset.prod_mul_distrib]
  have h := Finset.prod_univ_sum (ι := E) (fun _ => (Finset.univ : Finset Bool))
    (fun e j => p e j * f e j)
  rw [Fintype.piFinset_univ] at h
  simpa only [Fintype.sum_bool, add_comm] using h.symm

private theorem Erdos1111Sampling.cylinder {E : Type*} [Fintype E] [DecidableEq E] (p : E → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1)
    (S : Finset E) (b : Bool) :
    Erdos1111Sampling.prob p (fun x => ∀ e ∈ S, x e = b) = ∏ e ∈ S, p e b := by
  classical
  let f (e : E) (v : Bool) : NNReal := if e ∈ S → v = b then 1 else 0
  have event (x : E → Bool) : (∏ e, f e (x e)) = if ∀ e ∈ S, x e = b then 1 else 0 := by
    split_ifs with h
    · exact Finset.prod_eq_one fun e _ => if_pos (h e)
    · push Not at h
      obtain ⟨e,he,hb⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [f,he,hb])
  have localFactor (e : E) : p e Bool.false * f e Bool.false + p e Bool.true * f e Bool.true =
      if e ∈ S then p e b else 1 := by
    by_cases he : e ∈ S <;> cases b <;> simp [f,he,norm]
  calc
    _ = ∑ x, Erdos1111Sampling.weight p x * ∏ e, f e (x e) := by
      unfold Erdos1111Sampling.prob
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : ∀ e ∈ S, x e = b <;> simp [event,h]
    _ = _ := by simpa only [localFactor,Finset.prod_ite_mem_eq] using Erdos1111Sampling.expectation_product p f

private theorem Erdos1111Sampling.probability_one {E : Type*} [Fintype E] [DecidableEq E] (p : E → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1) :
    (∑ x, Erdos1111Sampling.weight p x) = 1 := by
  simpa [Erdos1111Sampling.prob] using Erdos1111Sampling.cylinder p norm ∅ Bool.false

private theorem Erdos1111Sampling.union_bound {E : Type*} [Fintype E] [DecidableEq E] {J : Type*} (p : E → Bool → NNReal) (J₀ : Finset J)
    (A : J → (E → Bool) → Prop) :
    Erdos1111Sampling.prob p (fun x => ∃ j ∈ J₀, A j x) ≤ ∑ j ∈ J₀, Erdos1111Sampling.prob p (A j) := by
  classical
  unfold Erdos1111Sampling.prob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with hx
  · obtain ⟨j,hj,ha⟩ := hx
    exact le_trans (by simp [ha] : weight p x ≤ (if A j x then weight p x else 0))
      (Finset.single_le_sum (f := fun j => if A j x then Erdos1111Sampling.weight p x else 0) (fun _ _ => zero_le) hj)
  · exact zero_le

private theorem Erdos1111Sampling.weak_edge_tail {E : Type*} [Fintype E] [DecidableEq E] (p : E → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1)
    (W : Finset E) (q : ℕ) :
    Erdos1111Sampling.prob p (fun x => q ≤ (W.filter (fun e => x e = Bool.true)).card) ≤
      ∑ T ∈ W.powersetCard q, ∏ e ∈ T, p e Bool.true := by
  classical
  have event (x : E → Bool) : q ≤ (W.filter (fun e => x e = Bool.true)).card ↔
      ∃ T ∈ W.powersetCard q, ∀ e ∈ T, x e = Bool.true := by
    constructor
    · intro h
      obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq h
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨hT.trans (Finset.filter_subset _ _),hcard⟩,
        fun e he => (Finset.mem_filter.mp (hT he)).2⟩
    · rintro ⟨T,hT,ht⟩
      obtain ⟨hsub,rfl⟩ := Finset.mem_powersetCard.mp hT
      exact Finset.card_le_card fun e he => Finset.mem_filter.mpr ⟨hsub he,ht e he⟩
  simp_rw [event]
  exact (Erdos1111Sampling.union_bound p (W.powersetCard q) (fun T x => ∀ e ∈ T, x e = Bool.true)).trans
    (le_of_eq (Finset.sum_congr rfl fun T _ => Erdos1111Sampling.cylinder p norm T Bool.true))

private noncomputable def Erdos1111Sampling.elem {E : Type*} (a : E → NNReal) (W : Finset E) (q : ℕ) : NNReal :=
  ∑ T ∈ W.powersetCard q, ∏ e ∈ T, a e

private theorem Erdos1111Sampling.elem_insert {E : Type*} [DecidableEq E] (a : E → NNReal) (W : Finset E) {v : E} (hv : v ∉ W) (q : ℕ) :
    Erdos1111Sampling.elem a (Insert.insert v W) (q+1) = Erdos1111Sampling.elem a W (q+1) + a v * Erdos1111Sampling.elem a W q := by
  classical
  have avoid {T : Finset E} {k} (h : T ∈ W.powersetCard k) : v ∉ T :=
    fun ht => hv ((Finset.mem_powersetCard.mp h).1 ht)
  have hd : Disjoint (W.powersetCard (q+1)) ((W.powersetCard q).image (Insert.insert v)) := by
    apply Finset.disjoint_left.mpr
    intro z h hm
    obtain ⟨T,_,e⟩ := Finset.mem_image.mp hm
    exact avoid h (e ▸ Finset.mem_insert_self v T)
  unfold Erdos1111Sampling.elem
  rw [Finset.powersetCard_succ_insert hv, Finset.sum_union hd, Finset.sum_image, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro T hT
    exact Finset.prod_insert (avoid hT)
  · intro A hA B hB he
    have heq := congrArg (fun t : Finset E => t.erase v) he
    simpa [Finset.erase_insert (avoid hA),Finset.erase_insert (avoid hB)] using heq

private theorem Erdos1111Sampling.factorial_elem_bound {E : Type*} [DecidableEq E] (a : E → NNReal) (W : Finset E) (q : ℕ) :
    (q.factorial : NNReal) * Erdos1111Sampling.elem a W q ≤ (∑ e ∈ W, a e)^q := by
  classical
  induction W using Finset.induction_on generalizing q with
  | empty =>
    cases q with
    | zero => simp [Erdos1111Sampling.elem]
    | succ k => simp [Erdos1111Sampling.elem]
  | @insert v W hv ih =>
    cases q with
    | zero => simp [Erdos1111Sampling.elem]
    | succ q =>
      rw [Erdos1111Sampling.elem_insert a W hv, Finset.sum_insert hv]
      let U := ∑ e ∈ W, a e
      calc
        _ = ((q+1).factorial : NNReal) * Erdos1111Sampling.elem a W (q+1) +
            ((q+1 : ℕ) : NNReal) * (((q.factorial : NNReal) * Erdos1111Sampling.elem a W q) * a v) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring
        _ ≤ U^(q+1) + ((q+1 : ℕ) : NNReal) * (U^q * a v) :=
          add_le_add (ih (q+1)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ih q) zero_le) zero_le)
        _ ≤ _ := by
          change U^(q+1) + ((q+1 : ℕ) : NNReal) * (U^q * a v) ≤ (a v + U)^(q+1)
          rw [add_comm (a v) U]
          simpa only [Nat.add_sub_cancel, mul_assoc] using
            (pow_add_mul_le_add_pow (a := U) (b := a v) zero_le zero_le (q+1))

private theorem Erdos1111Sampling.factorial_tail {E : Type*} [Fintype E] [DecidableEq E] (p : E → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1)
    (W : Finset E) (q : ℕ) :
    (q.factorial : NNReal) * Erdos1111Sampling.prob p (fun x => q ≤ (W.filter (fun e => x e = Bool.true)).card) ≤
      (∑ e ∈ W, p e Bool.true)^q :=
  (mul_le_mul_of_nonneg_left (Erdos1111Sampling.weak_edge_tail p norm W q) zero_le).trans (Erdos1111Sampling.factorial_elem_bound _ _ _)

private noncomputable def Erdos1111RandomGraph.graph {V : Type*} (x : Sym2 V → Bool) : SimpleGraph V := SimpleGraph.fromEdgeSet {e | x e = Bool.true}

private noncomputable def Erdos1111RandomGraph.cross {V : Type*} [DecidableEq V] (A B : Finset V) := (A ×ˢ B).image (fun z => s(z.1,z.2))

private theorem Erdos1111RandomGraph.cross_card {V : Type*} [DecidableEq V] (A B : Finset V) (h : Disjoint A B) : (Erdos1111RandomGraph.cross A B).card = A.card * B.card := by
  rw [Erdos1111RandomGraph.cross, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
  obtain ⟨ea,eb⟩ | ⟨ea,_⟩ := Sym2.eq_iff.mp e
  · exact Prod.ext ea eb
  · exact False.elim (Finset.disjoint_left.mp h (Finset.mem_product.mp hab).1 (ea.symm ▸ (Finset.mem_product.mp hcd).2))

private theorem Erdos1111RandomGraph.missing_rectangle {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1)
    (A B : Finset V) (h : Disjoint A B) :
    Erdos1111Sampling.prob p (fun x => ∀ a ∈ A, ∀ b ∈ B, ¬ (Erdos1111RandomGraph.graph x).Adj a b) = ∏ e ∈ Erdos1111RandomGraph.cross A B, p e Bool.false := by
  classical
  rw [← Erdos1111Sampling.cylinder p norm]
  congr 1
  funext x
  apply propext
  constructor
  · intro hn e he
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have hn' := hn a ha b hb
    have hne : a ≠ b := fun eq => Finset.disjoint_left.mp h ha (eq.symm ▸ hb)
    cases val : x s(a,b)
    · rfl
    · exact False.elim (hn' ⟨val,hne⟩)
  · intro hc a ha b hb e
    have hmem : (a,b) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨ha,hb⟩
    have hf := hc s(a,b) (Finset.mem_image_of_mem (fun z : V × V => s(z.1,z.2)) hmem)
    exact Bool.false_ne_true (hf.symm.trans e.1)

private theorem Erdos1111RandomGraph.triangle_probability {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Erdos1111Sampling.prob p (fun x => (Erdos1111RandomGraph.graph x).IsClique ({a,b,c} : Set V)) =
      p s(a,b) Bool.true * p s(a,c) Bool.true * p s(b,c) Bool.true := by
  classical
  let T : Finset (Sym2 V) := {s(a,b),s(a,c),s(b,c)}
  have hprob := Erdos1111Sampling.cylinder p norm T Bool.true
  have hmem (x : Sym2 V → Bool) : (Erdos1111RandomGraph.graph x).IsClique ({a,b,c} : Set V) ↔ ∀ e ∈ T, x e = Bool.true := by
    constructor
    · intro hh e he
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact (hh (by simp) (by simp) hab).1
      · exact (hh (by simp) (by simp) hac).1
      · exact (hh (by simp) (by simp) hbc).1
    · intro hh
      have ab : (Erdos1111RandomGraph.graph x).Adj a b := ⟨hh _ (by simp [T]),hab⟩
      have ac : (Erdos1111RandomGraph.graph x).Adj a c := ⟨hh _ (by simp [T]),hac⟩
      have bc : (Erdos1111RandomGraph.graph x).Adj b c := ⟨hh _ (by simp [T]),hbc⟩
      intro u hu v hv hn
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact (hn rfl).elim | exact ab | exact ac | exact bc | exact ab.symm | exact ac.symm | exact bc.symm
  simp_rw [hmem]
  rw [hprob]
  have e₁ : s(a,b) ≠ s(a,c) := by simp [Sym2.eq_iff, hab, hac, hbc]
  have e₂ : s(a,b) ≠ s(b,c) := by simp [Sym2.eq_iff, hab, hac, hbc]
  have e₃ : s(a,c) ≠ s(b,c) := by simp [Sym2.eq_iff, hab, hac, hbc]
  simp [T,e₁,e₂,e₃,mul_assoc]

private theorem Erdos1111RandomGraph.expected_triangles {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1)
    (D : NNReal) (hp : ∀ e, p e Bool.true ≤ D) :
    (∑ x, Erdos1111Sampling.weight p x * ((Erdos1111Endgame.triangles (Erdos1111RandomGraph.graph x)).card : NNReal)) ≤
      ((Fintype.card V).choose 3 : NNReal) * D^3 := by
  classical
  let T := (Finset.univ : Finset V).powersetCard 3
  have hcount (x : Sym2 V → Bool) : Erdos1111Endgame.triangles (Erdos1111RandomGraph.graph x) = T.filter (fun s : Finset V => (Erdos1111RandomGraph.graph x).IsClique (s : Set V)) := by
    ext s
    simp [Erdos1111Endgame.triangles,T,SimpleGraph.isNClique_iff,and_comm]
  have hexp (x : Sym2 V → Bool) : Erdos1111Sampling.weight p x * ((Erdos1111Endgame.triangles (Erdos1111RandomGraph.graph x)).card : NNReal) =
      ∑ s ∈ T, if (Erdos1111RandomGraph.graph x).IsClique (s : Set V) then Erdos1111Sampling.weight p x else 0 := by
    rw [hcount, ← Finset.sum_filter]
    simp [mul_comm]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ T, D^3 := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hs).2
      let A : Set V := (({a,b,c} : Finset V) : Set V)
      have he : (∑ x, if (Erdos1111RandomGraph.graph x).IsClique A then Erdos1111Sampling.weight p x else 0) =
          Erdos1111Sampling.prob p (fun x => (Erdos1111RandomGraph.graph x).IsClique A) := by
        unfold Erdos1111Sampling.prob
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : (Erdos1111RandomGraph.graph x).IsClique A <;> simp [h]
      rw [he]
      dsimp only [A]
      simp only [Finset.coe_insert,Finset.coe_singleton]
      rw [Erdos1111RandomGraph.triangle_probability p norm hab hac hbc]
      calc
        _ ≤ D*D*D := mul_le_mul' (mul_le_mul' (hp _) (hp _)) (hp _)
        _ = D^3 := by ring
    _ = _ := by simp [T,Finset.card_powersetCard]

private theorem Erdos1111RandomGraph.triangle_tail {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1)
    (D : NNReal) (hp : ∀ e, p e Bool.true ≤ D) (n : ℕ) :
    (n+1 : ℕ) * Erdos1111Sampling.prob p (fun x => n < (Erdos1111Endgame.triangles (Erdos1111RandomGraph.graph x)).card) ≤
      ((Fintype.card V).choose 3 : NNReal) * D^3 := by
  classical
  apply le_trans _ (Erdos1111RandomGraph.expected_triangles p norm D hp)
  unfold Erdos1111Sampling.prob
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) zero_le
  · simp

private noncomputable def Erdos1111RandomGraph.internalWeak {V : Type*} {r : ℕ} (G : SimpleGraph V) (b : V → Fin r) (w : Fin r → Fin r → ℕ)
    (Y : Finset V) : SimpleGraph V where
  Adj u v := u ∈ Y ∧ v ∈ Y ∧ (Erdos1111Sparsity.WeakAmbient G b w (Y : Set V)).Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

private noncomputable def Erdos1111RandomGraph.slots {V : Type*} [Fintype V] {r : ℕ} (b : V → Fin r) (w : Fin r → Fin r → ℕ) (Y : Finset V) :
    Finset (Sym2 V) := by
  classical exact (Erdos1111RandomGraph.internalWeak ⊤ b w Y).edgeFinset

private noncomputable def Erdos1111RandomGraph.weakDegreeSum {V : Type*} {r : ℕ} (G : SimpleGraph V) (b : V → Fin r) (w : Fin r → Fin r → ℕ)
    (Y : Finset V) : ℕ := ∑ v ∈ Y, (Erdos1111Sparsity.neighbors (Erdos1111Sparsity.WeakAmbient G b w (Y : Set V)) Y v).card

private theorem Erdos1111RandomGraph.degreeSum_slots {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (x : Sym2 V → Bool) (b : V → Fin r)
    (w : Fin r → Fin r → ℕ) (Y : Finset V) :
    Erdos1111RandomGraph.weakDegreeSum (Erdos1111RandomGraph.graph x) b w Y = 2*((Erdos1111RandomGraph.slots b w Y).filter (fun e => x e = Bool.true)).card := by
  classical
  let K := Erdos1111RandomGraph.internalWeak (Erdos1111RandomGraph.graph x) b w Y
  have hdeg (v : V) : K.degree v =
      if v ∈ Y then (Erdos1111Sparsity.neighbors (Erdos1111Sparsity.WeakAmbient (Erdos1111RandomGraph.graph x) b w (Y : Set V)) Y v).card else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hv : v ∈ Y
    · rw [if_pos hv]
      congr 1
      ext z
      rw [SimpleGraph.mem_neighborFinset,Erdos1111Sparsity.mem_neighbors]; change (_ ∧ _ ∧ _) ↔ _; simp [hv]
    · rw [if_neg hv, Finset.card_eq_zero]
      ext z
      rw [SimpleGraph.mem_neighborFinset]; change (_ ∧ _ ∧ _) ↔ _; simp [hv]
  have he : K.edgeFinset = (Erdos1111RandomGraph.slots b w Y).filter (fun e => x e = Bool.true) := by
    ext e
    induction e using Sym2.ind with
    | _ a z =>
      simp only [Erdos1111RandomGraph.slots,Finset.mem_filter,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      change (a ∈ Y ∧ z ∈ Y ∧ (x s(a,z) = Bool.true ∧ a ≠ z) ∧ _) ↔
        (a ∈ Y ∧ z ∈ Y ∧ (a ≠ z) ∧ _) ∧ x s(a,z) = Bool.true
      tauto
  have hh := K.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg,he] at hh
  simpa only [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Erdos1111RandomGraph.weakDegreeSum] using hh

private theorem Erdos1111RandomGraph.weak_failure {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (p : Sym2 V → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1)
    (b : V → Fin r) (w : Fin r → Fin r → ℕ) (Y : Finset V) :
    let q := (3*Y.card+1)/2
    (q.factorial : NNReal)*Erdos1111Sampling.prob p (fun x => 3*Y.card ≤ Erdos1111RandomGraph.weakDegreeSum (Erdos1111RandomGraph.graph x) b w Y) ≤
      (∑ e ∈ Erdos1111RandomGraph.slots b w Y, p e Bool.true)^q := by
  dsimp only
  have h (x : Sym2 V → Bool) :
      (3*Y.card ≤ Erdos1111RandomGraph.weakDegreeSum (Erdos1111RandomGraph.graph x) b w Y) ↔
      (3*Y.card+1)/2 ≤ ((Erdos1111RandomGraph.slots b w Y).filter (fun e => x e = Bool.true)).card := by
    rw [Erdos1111RandomGraph.degreeSum_slots]
    omega
  simp_rw [h]
  exact Erdos1111Sampling.factorial_tail p norm _ _

private theorem Erdos1111Estimates.factorial_bound (k : ℕ) : (k : ℝ)^k ≤ 3^k * k.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have he : Real.exp (k : ℝ) ≤ 3^k := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
  exact (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp (h.trans he)

private theorem Erdos1111Estimates.weak_interpolation (D u m : ℝ) (hu : 0 ≤ u) (hum : u ≤ m)
    (hsmall : D^8*u ≤ 1) : D^4 * (D*u)^4 ≤ m^3 := by
  calc
    _ = (D^8*u)*u^3 := by ring
    _ ≤ 1*u^3 := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ _ := by simpa using pow_le_pow_left₀ hu hum 3

private theorem Erdos1111Estimates.sparse_union_term (N m q : ℕ) (hm : 0 < m) (hmq : m ≤ q) (hq : 4*m ≤ 3*q)
    (y P μ : ℝ) (hy : 0 < y) (hy' : y ≤ 1) (hP : 0 ≤ P) (hμ : 0 ≤ μ)
    (hscale : (N : ℝ)*y^4 = m) (hmean : 48*μ ≤ (q : ℝ)*y^3)
    (htail : (q.factorial : ℝ) * P ≤ μ^q) :
    (N.choose m : ℝ) * P ≤ (3/16 : ℝ)^m := by
  have hpq : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le hm hmq
  have hpm : (0 : ℝ) < m := by exact_mod_cast hm
  have hfq : (0 : ℝ) < q.factorial := by positivity
  have hfm : (0 : ℝ) < m.factorial := by positivity
  have hqbound : P ≤ (y^3/16)^q := by
    apply (le_of_mul_le_mul_left (a := (q : ℝ)^q) _ (by positivity))
    calc
      _ ≤ (3^q * (q.factorial : ℝ))*P := mul_le_mul_of_nonneg_right (Erdos1111Estimates.factorial_bound q) hP
      _ ≤ 3^q * μ^q := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (3*μ)^q := (mul_pow ..).symm
      _ ≤ ((q : ℝ)*(y^3/16))^q := pow_le_pow_left₀ (by positivity) (by linarith) q
      _ = _ := mul_pow ..
  have hc : (N.choose m : ℝ)*y^(4*m) ≤ 3^m := by
    have hh := (le_div_iff₀ hfm).mp (Nat.choose_le_pow_div (α := ℝ) m N)
    have h1 := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (y^4)^m)
    have heq : (N : ℝ)^m*(y^4)^m = (m : ℝ)^m := by rw [←mul_pow,hscale]
    rw [heq] at h1
    apply le_of_mul_le_mul_right (a := (m.factorial : ℝ)) _ hfm
    calc
      _ = (N.choose m : ℝ)*m.factorial*(y^4)^m := by rw [pow_mul]; ring
      _ ≤ _ := h1.trans (Erdos1111Estimates.factorial_bound m)
  have hyp : y^(3*q) ≤ y^(4*m) := pow_le_pow_of_le_one hy.le hy' hq
  have h16 : (1/16 : ℝ)^q ≤ (1/16 : ℝ)^m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmq
  calc
    _ ≤ (N.choose m : ℝ)*(y^3/16)^q := mul_le_mul_of_nonneg_left hqbound (by positivity)
    _ = (N.choose m : ℝ)*y^(3*q)*(1/16 : ℝ)^q := by rw [pow_mul,div_pow,div_pow]; ring
    _ ≤ ((N.choose m : ℝ)*y^(4*m))*(1/16 : ℝ)^m :=
      mul_le_mul (mul_le_mul_of_nonneg_left hyp (by positivity)) h16 (by positivity) (by positivity)
    _ ≤ 3^m*(1/16 : ℝ)^m := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [←mul_pow]; norm_num

private theorem Erdos1111Union.budget (N : ℕ) : (∑ k ∈ Finset.range N, (3/16 : ℝ)^(k+1)) ≤ 3/13 := by
  have h : (∑ k ∈ Finset.range N, (3/16 : ℝ)^(k+1)) = (3/13)*(1-(3/16 : ℝ)^N) := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [h]
  have : 0 ≤ (3/16 : ℝ)^N := by positivity
  linarith

private theorem Erdos1111Union.probability_not_sparse {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (p : Sym2 V → Bool → NNReal)
    (norm : ∀ e, p e Bool.false + p e Bool.true = 1) (b : V → Fin r) (w : Fin r → Fin r → ℕ)
    (mean : ∀ Y : Finset V, Y.Nonempty → ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧
      (Fintype.card V : ℝ)*y^4 = Y.card ∧
      48*((∑ e ∈ Erdos1111RandomGraph.slots b w Y, p e Bool.true : NNReal) : ℝ) ≤ (( (3*Y.card+1)/2 : ℕ) : ℝ)*y^3) :
    (Erdos1111Sampling.prob p (fun x => ¬ Erdos1111Sparsity.Sparse (Erdos1111RandomGraph.graph x) b w) : ℝ) ≤ 3/13 := by
  classical
  let N := Fintype.card V
  let bad (Y : Finset V) (x : Sym2 V → Bool) := 3*Y.card ≤ Erdos1111RandomGraph.weakDegreeSum (Erdos1111RandomGraph.graph x) b w Y
  let sets (m : ℕ) := (Finset.univ : Finset V).powersetCard m
  have hsingle (Y : Finset V) (hne : Y.Nonempty) :
      (N.choose Y.card : ℝ) * (Erdos1111Sampling.prob p (bad Y) : ℝ) ≤ (3/16 : ℝ)^Y.card := by
    obtain ⟨y,hy,hy',hs,hm⟩ := mean Y hne
    let q := (3*Y.card+1)/2
    have ht := Erdos1111RandomGraph.weak_failure p norm b w Y
    have ht' : (q.factorial : ℝ) * (Erdos1111Sampling.prob p (bad Y) : ℝ) ≤
        ((∑ e ∈ Erdos1111RandomGraph.slots b w Y, p e Bool.true : NNReal) : ℝ)^q := by exact_mod_cast ht
    exact Erdos1111Estimates.sparse_union_term N Y.card q (Finset.card_pos.mpr hne) (by dsimp [q];omega)
      (by dsimp [q];omega) y _ _ hy hy' (by positivity) (by positivity) hs hm ht'
  let someBad (m : ℕ) (x : Sym2 V → Bool) := ∃ Y ∈ sets m, bad Y x
  have hclass (m : ℕ) (hm : 0 < m) (hmN : m ≤ N) :
      (Erdos1111Sampling.prob p (someBad m) : ℝ) ≤ (3/16 : ℝ)^m := by
    have hcount : (sets m).card = N.choose m := by simp [sets,N,Finset.card_powersetCard]
    have hc : (0 : ℝ) < N.choose m := by exact_mod_cast Nat.choose_pos hmN
    have hu := Erdos1111Sampling.union_bound p (sets m) bad
    have hreal : (Erdos1111Sampling.prob p (someBad m) : ℝ) ≤ ∑ Y ∈ sets m, (Erdos1111Sampling.prob p (bad Y) : ℝ) := by exact_mod_cast hu
    apply hreal.trans
    calc
      _ ≤ ∑ _ ∈ sets m, (3/16 : ℝ)^m / N.choose m := by
        apply Finset.sum_le_sum
        intro Y hY
        have he := (Finset.mem_powersetCard.mp hY).2
        have hh := hsingle Y (Finset.card_pos.mp (he.symm ▸ hm))
        rw [he,mul_comm] at hh
        exact (le_div_iff₀ hc).mpr hh
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,hcount]
        field_simp
  have hevent (x : Sym2 V → Bool) : (¬ Erdos1111Sparsity.Sparse (Erdos1111RandomGraph.graph x) b w) ↔
      ∃ k ∈ Finset.range N, someBad (k+1) x := by
    constructor
    · intro h
      unfold Erdos1111Sparsity.Sparse at h
      push Not at h
      obtain ⟨Y,hY,hb⟩ := h
      have hpos := Finset.card_pos.mpr hY
      have hmax : Y.card ≤ N := Finset.card_le_univ Y
      exact ⟨Y.card-1,Finset.mem_range.mpr (by omega),Y,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by omega⟩,hb⟩
    · rintro ⟨k,_,Y,hY,hb⟩ hs
      have hcard := (Finset.mem_powersetCard.mp hY).2
      exact (hs Y (Finset.card_pos.mp (by omega))).not_ge hb
  simp_rw [hevent]
  have hu := Erdos1111Sampling.union_bound p (Finset.range N) (fun k => someBad (k+1))
  have hu' : ((Erdos1111Sampling.prob p (fun x => ∃ k ∈ Finset.range N, someBad (k+1) x)) : ℝ) ≤
      ∑ k ∈ Finset.range N, (Erdos1111Sampling.prob p (someBad (k+1)) : ℝ) := by exact_mod_cast hu
  exact hu'.trans ((Finset.sum_le_sum (fun k hk => hclass (k+1) (by omega) (Finset.mem_range.mp hk))).trans (Erdos1111Union.budget N))

private lemma Erdos1111Densities.ordered_rep {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (b : V → Fin r) (e : Sym2 V) :
    ∃ z : V × V, s(z.1,z.2) = e ∧ b z.1 ≤ b z.2 := by
  induction e using Sym2.ind with
  | _ a c =>
    rcases le_total (b a) (b c) with h | h
    · exact ⟨(a,c),rfl,h⟩
    · exact ⟨(c,a),Sym2.eq_swap,h⟩

private noncomputable def Erdos1111Densities.ends {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (b : V → Fin r) (e : Sym2 V) : V × V := (Erdos1111Densities.ordered_rep b e).choose

private noncomputable def Erdos1111Densities.key {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (b : V → Fin r) (e : Sym2 V) : Fin r × Fin r := (b (Erdos1111Densities.ends b e).1,b (Erdos1111Densities.ends b e).2)

private lemma Erdos1111Densities.ends_spec {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (b : V → Fin r) (e : Sym2 V) :
    s((Erdos1111Densities.ends b e).1,(Erdos1111Densities.ends b e).2) = e ∧ (Erdos1111Densities.key b e).1 ≤ (Erdos1111Densities.key b e).2 := (Erdos1111Densities.ordered_rep b e).choose_spec

private lemma Erdos1111Densities.key_mk {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (b : V → Fin r) {a c : V} (h : b a < b c) : Erdos1111Densities.key b s(a,c) = (b a,b c) := by
  obtain ⟨he,hle⟩ := Erdos1111Densities.ends_spec b s(a,c)
  change b _ ≤ b _ at hle
  rcases Sym2.eq_iff.mp he with he | he
  · exact Prod.ext (congrArg b he.1) (congrArg b he.2)
  · rw [he.1,he.2] at hle
    exact (not_le_of_gt h hle).elim

private noncomputable def Erdos1111Densities.fiber {V : Type*} {r : ℕ} (b : V → Fin r) (Y : Finset V) (i : Fin r) := Y.filter (fun v => b v = i)

private noncomputable def Erdos1111Densities.group {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (b : V → Fin r) (w : Fin r → Fin r → ℕ) (Y : Finset V) (ij : Fin r × Fin r) :=
  (Erdos1111RandomGraph.slots b w Y).filter (fun e => Erdos1111Densities.key b e = ij)

private lemma Erdos1111Densities.group_info {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (b : V → Fin r) (w : Fin r → Fin r → ℕ) (Y : Finset V)
    (ij : Fin r × Fin r) {e : Sym2 V} (h : e ∈ Erdos1111Densities.group b w Y ij) :
    Erdos1111Densities.ends b e ∈ Erdos1111Densities.fiber b Y ij.1 ×ˢ Erdos1111Densities.fiber b Y ij.2 ∧ ¬ Erdos1111Blocks.Strong b w (Y : Set V) ij.1 ij.2 := by
  classical
  obtain ⟨hslot,heq⟩ := Finset.mem_filter.mp h
  obtain ⟨ee,_⟩ := Erdos1111Densities.ends_spec b e
  rw [←ee] at hslot
  change _ ∈ (Erdos1111RandomGraph.internalWeak (⊤ : SimpleGraph V) b w Y).edgeFinset at hslot
  have had := SimpleGraph.mem_edgeFinset.mp hslot
  change _ ∈ Y ∧ _ ∈ Y ∧ _ ∧ ¬Erdos1111Blocks.Strong _ _ _ _ _ ∧ _ at had
  have h₁ : b (Erdos1111Densities.ends b e).1 = ij.1 := congrArg Prod.fst heq
  have h₂ : b (Erdos1111Densities.ends b e).2 = ij.2 := congrArg Prod.snd heq
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨had.1,h₁⟩,Finset.mem_filter.mpr ⟨had.2.1,h₂⟩⟩,
    h₁ ▸ h₂ ▸ had.2.2.2.1⟩

private theorem Erdos1111Densities.group_size {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (b : V → Fin r) (w : Fin r → Fin r → ℕ) (Y : Finset V) (ij : Fin r × Fin r) :
    (Erdos1111Densities.group b w Y ij).card ≤ (Erdos1111Densities.fiber b Y ij.1).card*(Erdos1111Densities.fiber b Y ij.2).card := by
  classical
  rw [←Finset.card_product]
  apply Finset.card_le_card_of_injOn (Erdos1111Densities.ends b)
  · exact fun e he => (Erdos1111Densities.group_info b w Y ij he).1
  · intro e he e' he' h
    exact (Erdos1111Densities.ends_spec b e).1.symm.trans ((congrArg (fun z : V × V => s(z.1,z.2)) h).trans (Erdos1111Densities.ends_spec b e').1)

private theorem Erdos1111Densities.pair_mean (R n M d u v y : ℝ) (hR : 1 ≤ R) (hn : 0 < n) (hd : 48*R^3 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huM : u ≤ M) (hvM : v ≤ M) (hy : 0 ≤ y)
    (hscale : R*n*y^4 = M) (hweak : d^8*u ≤ n ∨ d^8*v ≤ n) :
    48*R^2*((u*v)*(d/n)) ≤ M*y^3 := by
  have hR0 : 0 < R := by linarith
  have hD : 0 < d := lt_of_lt_of_le (by positivity) hd
  have estimate (s : ℝ) (hs : 0 ≤ s) (hsM : s ≤ M) (hw : d^8*s ≤ n) :
      48*R^2*(d*(s/n)) ≤ y^3 := by
    have hh := Erdos1111Estimates.weak_interpolation d (s/n) (M/n) (by positivity)
      (div_le_div_of_nonneg_right hsM hn.le) (by rw [←mul_div_assoc,div_le_one hn];exact hw)
    have hmean : M/n = R*y^4 := by apply (div_eq_iff hn.ne').mpr; rw [←hscale];ring
    rw [hmean] at hh
    have hR3 : R^3 ≤ R^4 := by
      rw [show (4 : ℕ) = 3+1 by decide, pow_succ]
      exact le_mul_of_one_le_right (by positivity) hR
    have hlarge : (d*(d*(s/n)))^4 ≤ (R*y^3)^4 := by
      calc
        _ = d^4*(d*(s/n))^4 := mul_pow .. 
        _ ≤ _ := hh
        _ = R^3*(y^3)^4 := by ring
        _ ≤ R^4*(y^3)^4 := mul_le_mul_of_nonneg_right hR3 (by positivity)
        _ = _ := (mul_pow ..).symm
    have hone := (pow_le_pow_iff_left₀ (by positivity : 0 ≤ d*(d*(s/n))) (by positivity : 0 ≤ R*y^3) (by decide : 4 ≠ 0)).mp hlarge
    apply (mul_le_mul_iff_right₀ hR0).mp
    calc
      _ = (48*R^3)*(d*(s/n)) := by ring
      _ ≤ d*(d*(s/n)) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ _ := hone
  rcases hweak with h | h
  · calc
      _ = v*(48*R^2*(d*(u/n))) := by ring
      _ ≤ M*y^3 := mul_le_mul hvM (estimate _ hu huM h) (by positivity) (by linarith)
  · calc
      _ = u*(48*R^2*(d*(v/n))) := by ring
      _ ≤ M*y^3 := mul_le_mul huM (estimate _ hv hvM h) (by positivity) (by linarith)

private theorem Erdos1111Densities.total_mean {V : Type*} [Fintype V] [DecidableEq V] (b : V → Fin r) (D : Fin r → Fin r → ℕ) (n : ℕ) (hr : 1 ≤ r)
    (hn : 0 < n) (Dmin : ∀ i j, i < j → 48*r^3 ≤ D i j)
    (p : Sym2 V → NNReal)
    (mass_eq : ∀ e, (p e : ℝ) = if (Erdos1111Densities.key b e).1 < (Erdos1111Densities.key b e).2 then
      (D (Erdos1111Densities.key b e).1 (Erdos1111Densities.key b e).2 : ℝ)/n else 0)
    (Y : Finset V) (y : ℝ) (hy : 0 ≤ y) (hscale : (r : ℝ)*n*y^4 = Y.card) :
    48*((∑ e ∈ Erdos1111RandomGraph.slots b (fun i j => n/(D i j)^8) Y, p e : NNReal) : ℝ) ≤
      (((3*Y.card+1)/2 : ℕ) : ℝ)*y^3 := by
  classical
  let w (i j : Fin r) := n/(D i j)^8
  let W := Erdos1111RandomGraph.slots b w Y
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have one (ij : Fin r × Fin r) : 48*(r : ℝ)^2 *
      (∑ e ∈ Erdos1111Densities.group b w Y ij, (p e : ℝ)) ≤ (Y.card : ℝ)*y^3 := by
    by_cases hne : (Erdos1111Densities.group b w Y ij).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
    obtain ⟨e,he⟩ := hne
    have keyE := (Finset.mem_filter.mp he).2
    have nstrong := (Erdos1111Densities.group_info b w Y ij he).2
    have hconst : ∀ a ∈ Erdos1111Densities.group b w Y ij, (p a : ℝ) =
        if ij.1 < ij.2 then (D ij.1 ij.2 : ℝ)/n else 0 := by
      intro a ha
      rw [mass_eq,show Erdos1111Densities.key b a = ij from (Finset.mem_filter.mp ha).2]
    simp_rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    by_cases hij : ij.1 < ij.2
    swap
    · rw [if_neg hij]; simp; positivity
    rw [if_pos hij]
    let u := (Erdos1111Densities.fiber b Y ij.1).card
    let v := (Erdos1111Densities.fiber b Y ij.2).card
    have hu : u ≤ Y.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hv : v ≤ Y.card := Finset.card_le_card (Finset.filter_subset _ _)
    have ho : u ≤ w ij.1 ij.2 ∨ v ≤ w ij.1 ij.2 := by
      by_contra! h
      exact nstrong ⟨hij, by rw [Erdos1111Endgame.mass_filter]; exact h.1, by rw [Erdos1111Endgame.mass_filter];exact h.2⟩
    have hw (z : ℕ) (hz : z ≤ w ij.1 ij.2) : (D ij.1 ij.2 : ℝ)^8*z ≤ n := by
      have h : (D ij.1 ij.2)^8*z ≤ n :=
        (Nat.mul_le_mul_left _ hz).trans (Nat.mul_div_le _ _)
      exact_mod_cast h
    have hgroup : ((Erdos1111Densities.group b w Y ij).card : ℝ) ≤ (u : ℝ)*v := by exact_mod_cast Erdos1111Densities.group_size b w Y ij
    calc
      _ ≤ 48*(r : ℝ)^2*((u*v)*((D ij.1 ij.2 : ℝ)/n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgroup (by positivity)) (by positivity)
      _ ≤ _ := Erdos1111Densities.pair_mean _ _ _ _ _ _ _ hR hN (by exact_mod_cast Dmin _ _ hij)
        (by positivity) (by positivity) (by exact_mod_cast hu) (by exact_mod_cast hv) hy hscale
        (ho.imp (hw u) (hw v))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r × Fin r))) fun ij _ => one ij
  have hf : (∑ ij : Fin r × Fin r, ∑ e ∈ Erdos1111Densities.group b w Y ij, (p e : ℝ)) =
      ∑ e ∈ W, (p e : ℝ) := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [←Finset.mul_sum,hf] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at hsum
  have hrpos : 0 < (r : ℝ)^2 := by positivity
  have hs : 48 * (∑ e ∈ W, (p e : ℝ)) ≤ (Y.card : ℝ)*y^3 := by
    apply (mul_le_mul_iff_right₀ hrpos).mp
    calc
      _ = 48*(r : ℝ)^2*(∑ e ∈ W, (p e : ℝ)) := by ring
      _ ≤ _ := hsum.trans_eq (by ring)
  rw [NNReal.coe_sum]
  have hq : Y.card ≤ (3*Y.card+1)/2 := by omega
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity))

private theorem Erdos1111Mixing.prob_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → Bool → NNReal) {B : (Sym2 V → Bool) → Prop}
    (h : ∀ x, ¬ B x) : Erdos1111Sampling.prob p B = 0 := by classical simp [Erdos1111Sampling.prob,h]

private theorem Erdos1111Mixing.prob_mono {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → Bool → NNReal) {A B : (Sym2 V → Bool) → Prop}
    (h : ∀ x, A x → B x) : Erdos1111Sampling.prob p A ≤ Erdos1111Sampling.prob p B := by
  classical
  unfold Erdos1111Sampling.prob
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : A x
  · simp [ha,h x ha]
  · simp [ha]

private theorem Erdos1111Mixing.mixing_failure {V : Type*} [Fintype V] [DecidableEq V] (b : V → Fin r) (m : Fin r → Fin r → ℕ)
    (p : Sym2 V → Bool → NNReal) (norm : ∀ e, p e Bool.false + p e Bool.true = 1) (ε : NNReal)
    (miss : ∀ i j, i < j → ∀ U B : Finset V,
      (∀ a ∈ U, b a = i) → (∀ a ∈ B, b a = j) → m i j ≤ U.card → m i j ≤ B.card →
      (∏ e ∈ Erdos1111RandomGraph.cross U B, p e Bool.false) ≤ ε) :
    Erdos1111Sampling.prob p (fun x => ¬ Erdos1111Endgame.Mixing (Erdos1111RandomGraph.graph x) b m) ≤
      ((r : NNReal)^2 * 4^(Fintype.card V)) * ε := by
  classical
  let J := (Fin r × Fin r) × Finset V × Finset V
  let elig (z : J) := z.1.1 < z.1.2 ∧ (∀ a ∈ z.2.1, b a = z.1.1) ∧
    (∀ a ∈ z.2.2, b a = z.1.2) ∧ m z.1.1 z.1.2 ≤ z.2.1.card ∧ m z.1.1 z.1.2 ≤ z.2.2.card
  let event (z : J) (x : Sym2 V → Bool) := elig z ∧
    ∀ a ∈ z.2.1, ∀ c ∈ z.2.2, ¬(Erdos1111RandomGraph.graph x).Adj a c
  have cover (x : Sym2 V → Bool) (h : ¬ Erdos1111Endgame.Mixing (Erdos1111RandomGraph.graph x) b m) : ∃ z ∈ (Finset.univ : Finset J), event z x := by
    unfold Erdos1111Endgame.Mixing at h
    push Not at h
    obtain ⟨A,B,i,j,hij,hi,hj,hn⟩ := h
    let U := A.toFinset.filter (fun v => b v = i)
    let W := B.toFinset.filter (fun v => b v = j)
    have hk (X : Set V) (k : Fin r) : Erdos1111Blocks.mass b X k = (X.toFinset.filter (fun v => b v = k)).card := by
      convert Erdos1111Endgame.mass_filter b X.toFinset k using 1
      simp
    exact ⟨((i,j),U,W),Finset.mem_univ _,⟨hij,fun _ h => (Finset.mem_filter.mp h).2,
      fun _ h => (Finset.mem_filter.mp h).2, (hk A i) ▸ hi, (hk B j) ▸ hj⟩,
      fun a ha c hc => hn a (Set.mem_toFinset.mp (Finset.mem_filter.mp ha).1) c
        (Set.mem_toFinset.mp (Finset.mem_filter.mp hc).1)⟩
  have small (z : J) : Erdos1111Sampling.prob p (event z) ≤ ε := by
    by_cases h : elig z
    · obtain ⟨hij,hU,hW,hmU,hmW⟩ := h
      have hd : Disjoint z.2.1 z.2.2 := Finset.disjoint_left.mpr
        (fun a ha hb => hij.ne ((hU a ha).symm.trans (hW a hb)))
      have hle := Erdos1111Mixing.prob_mono p (fun x (hx : event z x) => hx.2)
      exact hle.trans ((Erdos1111RandomGraph.missing_rectangle p norm _ _ hd).le.trans (miss _ _ hij _ _ hU hW hmU hmW))
    · rw [Erdos1111Mixing.prob_eq_zero p (fun _ h' => h h'.1)]
      exact zero_le
  apply (Erdos1111Mixing.prob_mono p cover).trans
  apply (Erdos1111Sampling.union_bound p (Finset.univ : Finset J) event).trans
  calc
    _ ≤ ∑ _ : J, ε := Finset.sum_le_sum (fun z _ => small z)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,J,Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [← mul_pow]; norm_num [pow_two]

private theorem Erdos1111Mixing.no_edge_exp_bound (P : ℝ) (hP : 0 ≤ P) (h₁ : P ≤ 1) (L N : ℕ)
    (h : 4*(N : ℝ) ≤ P*L) : (1-P)^L ≤ (1/16 : ℝ)^N := by
  calc
    _ ≤ (Real.exp (-P))^L := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg P) L
    _ = Real.exp (-(P*L)) := by rw [←Real.exp_nat_mul];congr 1;ring
    _ ≤ Real.exp (-(4*(N : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = ((Real.exp 1)^4)⁻¹ ^ N := by
      rw [← Real.exp_nat_mul, ←Real.exp_neg, ←Real.exp_nat_mul]
      congr 1; push_cast; ring
    _ ≤ _ := by
      have h₂ : (2 : ℝ) ≤ Real.exp 1 := by simpa only [show (1:ℝ)+1=2 by norm_num] using Real.add_one_le_exp 1
      have h₄ : 16 ≤ (Real.exp 1)^4 := by
        have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h₂ 4
        norm_num at hh ⊢;exact hh
      apply pow_le_pow_left₀ (by positivity)
      rw [←one_div]
      exact one_div_le_one_div_of_le (by norm_num) h₄

private lemma Erdos1111Mixing.count_rectangles_budget (r N : ℕ) (hr : r*r ≤ N) (hN : 0 < N) :
    ((r : ℝ)^2 * 4^N)*(1/16 : ℝ)^N ≤ 1/4 := by
  have power (k : ℕ) : 4*(k+1) ≤ 4^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hb : 4*(r*r) ≤ 4^N := by
    have hh := power (N-1)
    rw [Nat.sub_add_cancel hN] at hh
    omega
  have hreal : 4*(r : ℝ)^2 ≤ 4^N := by exact_mod_cast (by simpa [pow_two] using hb : 4*r^2 ≤ 4^N)
  calc
    _ = (r : ℝ)^2/4^N := by rw [mul_assoc,←mul_pow]; norm_num; simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith)

private noncomputable def Erdos1111Parameters.rank {r : ℕ} (i j : Fin r) := j.val * r + (r - 1 - i.val)

private noncomputable def Erdos1111Parameters.base (r : ℕ) := 48*r^3 + 4*r + 2

private noncomputable def Erdos1111Parameters.scale (r h : ℕ) := (Erdos1111Parameters.base r)^(25^h)

private noncomputable def Erdos1111Parameters.z {r : ℕ} (i j : Fin r) := Erdos1111Parameters.scale r (Erdos1111Parameters.rank i j)

private noncomputable def Erdos1111Parameters.D {r : ℕ} (i j : Fin r) := (Erdos1111Parameters.z i j)^3

private noncomputable def Erdos1111Parameters.Dmax (r : ℕ) := (Erdos1111Parameters.scale r (r*r))^3

private noncomputable def Erdos1111Parameters.width (r : ℕ) := 4*r^3*(Erdos1111Parameters.Dmax r)^3+2

private theorem Erdos1111Parameters.rank_lt {r : ℕ} {i j k l : Fin r} (h : Erdos1111Blocks.Later i j k l) : Erdos1111Parameters.rank i j < Erdos1111Parameters.rank k l := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  rcases h with hjl | ⟨rfl,hki⟩
  · have hh := Nat.mul_le_mul_right r (show j.val+1 ≤ l.val from hjl)
    rw [Nat.add_mul,one_mul] at hh
    unfold Erdos1111Parameters.rank
    omega
  · change k.val < i.val at hki
    unfold Erdos1111Parameters.rank
    omega

private theorem Erdos1111Parameters.rank_bdd {r : ℕ} (i j : Fin r) : Erdos1111Parameters.rank i j ≤ r*r := by
  have h := Nat.mul_le_mul_right r (show j.val+1 ≤ r from j.isLt)
  rw [Nat.add_mul,one_mul] at h
  unfold Erdos1111Parameters.rank
  omega

private theorem Erdos1111Parameters.base_lb (r h : ℕ) : Erdos1111Parameters.base r ≤ Erdos1111Parameters.scale r h := by
  have hpos : 0 < 25^h := Nat.pow_pos (by decide)
  simpa only [Erdos1111Parameters.scale,pow_one] using Nat.pow_le_pow_right (by unfold Erdos1111Parameters.base;omega : 0 < base r) hpos

private theorem Erdos1111Parameters.z_gap {r : ℕ} {i j k l : Fin r} (h : Erdos1111Blocks.Later i j k l) : Erdos1111Parameters.D i j ^8 ≤ Erdos1111Parameters.z k l := by
  have hrank := Erdos1111Parameters.rank_lt h
  have he := Nat.pow_le_pow_right (by decide : 0 < 25) (show Erdos1111Parameters.rank i j+1 ≤ Erdos1111Parameters.rank k l from hrank)
  rw [pow_succ] at he
  have h24 : 25^(Erdos1111Parameters.rank i j)*3*8 ≤ 25^(Erdos1111Parameters.rank k l) := by omega
  simp only [Erdos1111Parameters.D,Erdos1111Parameters.z,Erdos1111Parameters.scale,←pow_mul]
  exact Nat.pow_le_pow_right (by unfold Erdos1111Parameters.base;omega) h24

private theorem Erdos1111Parameters.d_bdd {r : ℕ} (i j : Fin r) : Erdos1111Parameters.D i j ≤ Erdos1111Parameters.Dmax r := by
  unfold Erdos1111Parameters.D Erdos1111Parameters.Dmax Erdos1111Parameters.z Erdos1111Parameters.scale
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by unfold Erdos1111Parameters.base;omega)
    (Nat.pow_le_pow_right (by decide) (Erdos1111Parameters.rank_bdd i j))) _

private theorem Erdos1111Parameters.density_lb {r : ℕ} (i j : Fin r) : 48*r^3 ≤ Erdos1111Parameters.D i j := by
  have a : 48*r^3 ≤ Erdos1111Parameters.base r := by unfold Erdos1111Parameters.base;omega
  have b : Erdos1111Parameters.base r ≤ Erdos1111Parameters.z i j := Erdos1111Parameters.base_lb r _
  have hp : 0 < Erdos1111Parameters.z i j := Nat.lt_of_lt_of_le (by unfold Erdos1111Parameters.base;omega : 0 < base r) b
  apply (a.trans b).trans
  simpa only [Erdos1111Parameters.D,pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)

private theorem Erdos1111Parameters.threshold_order {r : ℕ} (n : ℕ) {i j k l : Fin r} (h : Erdos1111Blocks.Later i j k l) :
    n / Erdos1111Parameters.z k l + 1 ≤ n / (Erdos1111Parameters.D i j)^8 + 1 := by
  have hp : 0 < Erdos1111Parameters.z i j := by have h := Erdos1111Parameters.base_lb r (Erdos1111Parameters.rank i j); unfold Erdos1111Parameters.base at h;exact Nat.lt_of_lt_of_le (by omega) h
  exact Nat.add_le_add_right (Nat.div_le_div_left (Erdos1111Parameters.z_gap h) (Nat.pow_pos (Nat.pow_pos hp))) 1

private theorem Erdos1111Parameters.threshold_cutoff {r : ℕ} (i j : Fin r) (t : ℕ) (ht : 2 ≤ t) :
    r*t / Erdos1111Parameters.z i j + 1 ≤ t := by
  have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
  have zz : 2*r ≤ Erdos1111Parameters.z i j := by have h := Erdos1111Parameters.base_lb r (Erdos1111Parameters.rank i j); unfold Erdos1111Parameters.base at h; change 2*r ≤ Erdos1111Parameters.scale r _;omega
  have hh : r*t/Erdos1111Parameters.z i j ≤ r*t/(2*r) := Nat.div_le_div_left zz (by omega)
  have heq : r*t / (2*r) = t/2 := by
    rw [Nat.mul_comm 2 r, ←Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hr]
  rw [heq] at hh
  omega

private lemma Erdos1111Realization.fourth_scale {N m : ℕ} (hm : 0 < m) (h : m ≤ N) :
    ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ (N : ℝ)*y^4 = m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hm h
  let a : ℝ := m/N
  have ha : 0 < a := div_pos hm' hN
  have h1 : a ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast h)
  refine ⟨Real.sqrt (Real.sqrt a),by positivity,?_,?_⟩
  · exact (Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr h1))
  · have h₂ := Real.sq_sqrt (Real.sqrt_nonneg a)
    have h₄ : (Real.sqrt (Real.sqrt a))^4 = a := by
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul,h₂,Real.sq_sqrt ha.le]
    rw [h₄]; dsimp [a]; field_simp

private lemma Erdos1111Realization.obtain_good {E : Type*} [Fintype E] [DecidableEq E] (p : E → Bool → NNReal)
    (norm : ∀ e, p e Bool.false + p e Bool.true = 1) (A B C : (E → Bool) → Prop)
    (hA : (Erdos1111Sampling.prob p A : ℝ) ≤ 1/4) (hB : (Erdos1111Sampling.prob p B : ℝ) ≤ 3/13)
    (hC : (Erdos1111Sampling.prob p C : ℝ) ≤ 1/4) : ∃ x, ¬ A x ∧ ¬ B x ∧ ¬ C x := by
  classical
  by_contra! h
  let event : Fin 3 → (E → Bool) → Prop := ![A,B,C]
  have hall (x : E → Bool) : ∃ j ∈ (Finset.univ : Finset (Fin 3)), event j x := by
    by_cases ha : A x
    · exact ⟨0,Finset.mem_univ _,ha⟩
    by_cases hb : B x
    · exact ⟨1,Finset.mem_univ _,hb⟩
    exact ⟨2,Finset.mem_univ _,h x ha hb⟩
  have hu := Erdos1111Sampling.union_bound p (Finset.univ : Finset (Fin 3)) event
  have htotal : Erdos1111Sampling.prob p (fun x => ∃ j ∈ (Finset.univ : Finset (Fin 3)), event j x) = 1 := by
    unfold Erdos1111Sampling.prob
    calc
      _ = ∑ x, Erdos1111Sampling.weight p x := Finset.sum_congr rfl (fun x _ => if_pos (hall x))
      _ = 1 := Erdos1111Sampling.probability_one p norm
  rw [htotal,Fin.sum_univ_three] at hu
  have hreal : (1 : ℝ) ≤ Erdos1111Sampling.prob p A + (Erdos1111Sampling.prob p B : ℝ) + Erdos1111Sampling.prob p C := by exact_mod_cast hu
  linarith

private theorem Erdos1111Realization.realization : Erdos1111Endgame.BlockRealization := by
  classical
  intro d₀
  let r := 2*d₀+2
  let t := Erdos1111Parameters.width r
  let n := r*t
  let N := r*n
  let V := Fin r × Fin n
  let b : V → Fin r := Prod.fst
  have hr : 1 ≤ r := by dsimp [r];omega
  have ht : 2 ≤ t := by dsimp [t,Erdos1111Parameters.width];omega
  have hn : 0 < n := Nat.mul_pos hr (by omega)
  have hN : 0 < N := Nat.mul_pos hr hn
  have hcard : Fintype.card V = N := by simp [V,N]
  have dpos : 0 < Erdos1111Parameters.Dmax r := by
    dsimp [Erdos1111Parameters.Dmax,Erdos1111Parameters.scale,Erdos1111Parameters.base]; positivity
  have hdBound : Erdos1111Parameters.Dmax r ≤ n := by
    change Erdos1111Parameters.Dmax r ≤ r*(4*r^3*Erdos1111Parameters.Dmax r^3+2)
    have hpow : Erdos1111Parameters.Dmax r ≤ Erdos1111Parameters.Dmax r^3 := by simpa only [pow_one] using Nat.pow_le_pow_right dpos (by decide : 1≤3)
    have hr3 : 1 ≤ r^3 := Nat.pow_pos hr
    have hfac : 1 ≤ 4*r^3 := by omega
    have hs := Nat.mul_le_mul_right (Erdos1111Parameters.Dmax r^3) hfac
    simp only [one_mul] at hs
    apply hpow.trans
    exact hs.trans ((Nat.le_add_right _ 2).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (4*r^3*Erdos1111Parameters.Dmax r^3+2) hr))
  let raw (e : Sym2 V) : NNReal := if (Erdos1111Densities.key b e).1 < (Erdos1111Densities.key b e).2 then
    (Erdos1111Parameters.D (Erdos1111Densities.key b e).1 (Erdos1111Densities.key b e).2 : NNReal)/n else 0
  have raw_le (e : Sym2 V) : raw e ≤ (Erdos1111Parameters.Dmax r : NNReal)/n := by
    dsimp only [raw];split_ifs
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Erdos1111Parameters.d_bdd _ _) zero_le
    · exact zero_le
  have raw_one (e : Sym2 V) : raw e ≤ 1 := (raw_le e).trans <|
    (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hdBound)
  let p (e : Sym2 V) (a : Bool) : NNReal := if a then raw e else 1-raw e
  have norm (e : Sym2 V) : p e Bool.false+p e Bool.true = 1 := by simp [p,tsub_add_cancel_of_le (raw_one e)]
  let w (i j : Fin r) := n/(Erdos1111Parameters.D i j)^8
  let m (i j : Fin r) := n/Erdos1111Parameters.z i j+1
  have hweak : (Erdos1111Sampling.prob p (fun x => ¬ Erdos1111Sparsity.Sparse (Erdos1111RandomGraph.graph x) b w) : ℝ) ≤ 3/13 := by
    apply Erdos1111Union.probability_not_sparse p norm b w
    intro Y hY
    have hmax : Y.card ≤ N := hcard ▸ Finset.card_le_univ Y
    obtain ⟨y,hy,hy',hs⟩ := Erdos1111Realization.fourth_scale (Finset.card_pos.mpr hY) hmax
    refine ⟨y,hy,hy',hcard ▸ hs,?_⟩
    apply Erdos1111Densities.total_mean b Erdos1111Parameters.D n hr hn (fun _ _ _ => Erdos1111Parameters.density_lb _ _) raw
      (fun e => by dsimp [raw];split_ifs <;> simp) _ y hy.le
    exact_mod_cast (by simpa only [N,Nat.cast_mul] using hs : (r : ℝ)*n*y^4 = Y.card)
  have htri : (Erdos1111Sampling.prob p (fun x => n < (Erdos1111Endgame.triangles (Erdos1111RandomGraph.graph x)).card) : ℝ) ≤ 1/4 := by
    have H := Erdos1111RandomGraph.triangle_tail p norm ((Erdos1111Parameters.Dmax r : NNReal)/n) raw_le n
    have cc : (Fintype.card V).choose 3 ≤ N^3 := hcard ▸ Nat.choose_le_pow _ _
    have H' : ((n+1 : ℕ) : ℝ)*(Erdos1111Sampling.prob p (fun x => n < (Erdos1111Endgame.triangles (Erdos1111RandomGraph.graph x)).card) : ℝ) ≤
        (N : ℝ)^3*((Erdos1111Parameters.Dmax r : ℝ)/n)^3 := by
      have H₁ : ((n+1 : ℕ) : ℝ)*(Erdos1111Sampling.prob p (fun x => n < (Erdos1111Endgame.triangles (Erdos1111RandomGraph.graph x)).card) : ℝ) ≤
        ((Fintype.card V).choose 3 : ℝ)*((Erdos1111Parameters.Dmax r : ℝ)/n)^3 := by exact_mod_cast H
      exact H₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cc) (by positivity))
    have he : (N : ℝ)^3*((Erdos1111Parameters.Dmax r : ℝ)/n)^3 = (r : ℝ)^3*(Erdos1111Parameters.Dmax r : ℝ)^3 := by
      dsimp [N];push_cast;field_simp
    rw [he] at H'
    have sw : 4*r^3*(Erdos1111Parameters.Dmax r)^3 ≤ n := by
      have h1 : 4*r^3*(Erdos1111Parameters.Dmax r)^3 ≤ t := by dsimp [t,Erdos1111Parameters.width];omega
      exact h1.trans (by change t ≤ r*t; simpa using Nat.mul_le_mul_right t hr)
    have sw' : 4*(r : ℝ)^3*(Erdos1111Parameters.Dmax r : ℝ)^3 ≤ n := by exact_mod_cast sw
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((n+1 : ℕ) : ℝ))).mp
    push_cast at H' ⊢
    linarith
  have hmix : (Erdos1111Sampling.prob p (fun x => ¬ Erdos1111Endgame.Mixing (Erdos1111RandomGraph.graph x) b m) : ℝ) ≤ 1/4 := by
    let ε : NNReal := (1/16)^N
    have he (i j : Fin r) (hij : i < j) (U W : Finset V)
        (hU : ∀ a ∈ U, b a = i) (hW : ∀ a ∈ W, b a = j)
        (u : m i j ≤ U.card) (v : m i j ≤ W.card) :
        (∏ e ∈ Erdos1111RandomGraph.cross U W, p e Bool.false) ≤ ε := by
      have hd : Disjoint U W := Finset.disjoint_left.mpr
        (fun a ha hb => hij.ne ((hU a ha).symm.trans (hW a hb)))
      have pv (e : Sym2 V) (he : e ∈ Erdos1111RandomGraph.cross U W) : raw e = (Erdos1111Parameters.D i j : NNReal)/n := by
        obtain ⟨⟨a,c⟩,hac,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨ha,hc⟩ := Finset.mem_product.mp hac
        have hb : b a < b c := (hU a ha).symm ▸ (hW c hc).symm ▸ hij
        simp [raw,Erdos1111Densities.key_mk b hb,hU a ha,hW c hc,hij]
      have hconst : (∏ e ∈ Erdos1111RandomGraph.cross U W, p e Bool.false) = (1-(Erdos1111Parameters.D i j : NNReal)/n)^((Erdos1111RandomGraph.cross U W).card) :=
        Finset.prod_eq_pow_card (fun e he => by simp [p,pv e he])
      rw [hconst,Erdos1111RandomGraph.cross_card U W hd]
      have hd1 : (Erdos1111Parameters.D i j : NNReal)/n ≤ 1 := (div_le_one (by exact_mod_cast hn)).mpr
        (by exact_mod_cast (Erdos1111Parameters.d_bdd i j).trans hdBound)
      have zs : 4*r ≤ Erdos1111Parameters.z i j := by have H := Erdos1111Parameters.base_lb r (Erdos1111Parameters.rank i j);unfold Erdos1111Parameters.base at H; change 4*r ≤ Erdos1111Parameters.scale r _;omega
      have hzp : 0 < Erdos1111Parameters.z i j := by omega
      have hU' := (Nat.div_lt_iff_lt_mul hzp).mp (show n/Erdos1111Parameters.z i j < U.card from u)
      have hW' := (Nat.div_lt_iff_lt_mul hzp).mp (show n/Erdos1111Parameters.z i j < W.card from v)
      have bb : 4*r*n*n ≤ Erdos1111Parameters.D i j * (U.card*W.card) := by
        calc
          _ ≤ Erdos1111Parameters.z i j*(n*n) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (n*n) zs
          _ ≤ Erdos1111Parameters.z i j*((U.card*Erdos1111Parameters.z i j)*(W.card*Erdos1111Parameters.z i j)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hU'.le hW'.le)
          _ = _ := by unfold Erdos1111Parameters.D;ring
      have H := Erdos1111Mixing.no_edge_exp_bound ((Erdos1111Parameters.D i j : ℝ)/n) (by positivity) (by exact_mod_cast hd1) (U.card*W.card) N
        (by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))]
          dsimp [N]
          push_cast
          exact_mod_cast (by simpa only [Nat.mul_assoc] using bb : 4*(r*n)*n ≤ Erdos1111Parameters.D i j * (U.card*W.card)))
      apply NNReal.coe_le_coe.mp
      simpa only [NNReal.coe_pow,NNReal.coe_sub hd1,NNReal.coe_one,NNReal.coe_div,
        NNReal.coe_natCast,ε,NNReal.coe_ofNat] using H
    have H := Erdos1111Mixing.mixing_failure b m p norm ε he
    have H₁ : (Erdos1111Sampling.prob p (fun x => ¬ Erdos1111Endgame.Mixing (Erdos1111RandomGraph.graph x) b m) : ℝ) ≤
        ((r : ℝ)^2*4^N)*(1/16 : ℝ)^N := by
      rw [hcard] at H
      exact_mod_cast H
    exact H₁.trans (Erdos1111Mixing.count_rectangles_budget _ _ (Nat.mul_le_mul_left _ (by
      change r ≤ r*t
      simpa using Nat.mul_le_mul_left r (show 1 ≤ t by omega))) hN)
  obtain ⟨x,h₁,h₂,h₃⟩ := Erdos1111Realization.obtain_good p norm _ _ _ hmix hweak htri
  exact ⟨t,by omega,Erdos1111RandomGraph.graph x,w,m, fun _ _ _ _ _ _ h => Erdos1111Parameters.threshold_order _ h,
    fun i j _ => Erdos1111Parameters.threshold_cutoff i j t ht,Classical.not_not.mp h₁,
    Classical.not_not.mp h₂,Nat.le_of_not_gt h₃⟩

private theorem exact_chromatic_critical_core {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hG : ¬ G.Colorable k) :
    ∃ S : Finset V, (G.induce (S : Set V)).chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
      ∀ a : (S : Set V), ((G.induce (S : Set V)).induce ({a} : Set (S : Set V))ᶜ).Colorable k := by
  classical
  let P := fun S : Finset V => ¬ (G.induce (S : Set V)).Colorable k
  have hex : ∃ S, P S := by
    refine ⟨Finset.univ, ?_⟩
    intro hc
    apply hG
    apply SimpleGraph.Colorable.of_hom _ hc
    exact ⟨fun v => ⟨v, Finset.mem_univ v⟩, fun e => e⟩
  obtain ⟨S, hmin⟩ := exists_minimal_of_wellFoundedLT P hex
  let K := G.induce (S : Set V)
  have hbad : ¬ K.Colorable k := hmin.1
  have hdel (a : (S : Set V)) : (K.induce ({a} : Set (S : Set V))ᶜ).Colorable k := by
    have hc : (G.induce ((S.erase a.val : Finset V) : Set V)).Colorable k :=
      Classical.not_not.mp (hmin.not_prop_of_lt (Finset.erase_ssubset a.property))
    apply SimpleGraph.Colorable.of_hom _ hc
    refine ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr ⟨?_, x.val.property⟩⟩, fun e => e⟩
    intro he
    exact x.property (Subtype.ext he)
  refine ⟨S, le_antisymm ?_ ?_, hdel⟩
  · apply SimpleGraph.chromaticNumber_le_iff_colorable.mpr
    by_cases hn : Nonempty (S : Set V)
    · obtain ⟨a⟩ := hn
      obtain ⟨c⟩ := hdel a
      let paint (x : (S : Set V)) : Fin (k + 1) :=
        if h : x = a then 0 else (c ⟨x, h⟩).succ
      refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
      intro x y e
      have hne : x ≠ y := e.ne
      by_cases hx : x = a <;> by_cases hy : y = a
      · exact (hne (hx.trans hy.symm)).elim
      · simpa only [paint, dif_pos hx, dif_neg hy] using (Fin.succ_ne_zero (c ⟨y,hy⟩)).symm
      · simp [paint, hx, hy]
      · simpa [paint, hx, hy] using c.valid (show (K.induce ({a} : Set (S : Set V))ᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e)
    · letI : IsEmpty (S : Set V) := not_nonempty_iff.mp hn
      exact SimpleGraph.Colorable.of_isEmpty _
  · rwa [Nat.cast_add_one, ENat.natCast_add_one_le_iff, ← not_le,
      SimpleGraph.chromaticNumber_le_iff_colorable]


private theorem critical_obstructions :
    ∀ k : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.CliqueFree 3 ∧
      G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
      (∀ a : V, (G.induce ({a} : Set V)ᶜ).Colorable k) ∧
      ∀ A B : Set V, Erdos1111.Anticomplete G A B →
        (G.induce A).Colorable 6 ∨ (G.induce B).Colorable 6 := by
  intro k
  obtain ⟨N, S, H, hfree, hχ, hside⟩ := Erdos1111Endgame.counterexamples Erdos1111Realization.realization (k+1)
  obtain ⟨T, hcrit, hdel⟩ := exact_chromatic_critical_core H k (Erdos640Reduction.high_iff_not_colorable.mp hχ)
  let W := {v : ↥S // v ∈ T}
  let K : SimpleGraph W := H.induce (T : Set ↥S)
  refine ⟨W, inferInstance, K, ?_, ?_, ?_, ?_⟩
  · exact (SimpleGraph.cliqueFree_induce_iff H (T : Set ↥S) 3).mpr hfree.cliqueFreeOn
  · exact hcrit
  · exact hdel
  · exact Erdos1111Transfer.oneSide_induce hside (T : Set _)

/-- For every k there is a finite triangle-free graph of chromatic number k+1.
Deleting any vertex leaves a k-colorable graph. For every anticomplete pair of vertex
sets at least one of the two induced subgraphs admits a six-coloring. -/
theorem Opn.erdos_1111_vertex_critical_triangle_free_counterexamples :
    ∀ k : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.CliqueFree 3 ∧
      G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
      (∀ a : V, (G.induce ({a} : Set V)ᶜ).Colorable k) ∧
      ∀ A B : Set V, Erdos1111.Anticomplete G A B →
        (G.induce A).Colorable 6 ∨ (G.induce B).Colorable 6 := by
  exact critical_obstructions
