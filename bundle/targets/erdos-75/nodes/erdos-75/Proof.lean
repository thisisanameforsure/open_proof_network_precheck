/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Defs.CombinatoricsHypergraphBasic
import Defs.CombinatoricsHypergraphFinite
import Defs.CombinatoricsHypergraphUniform
import Defs.CombinatoricsSetFamilyPropertyB
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex

/-! Erdős problem 75: Is there a graph of chromatic number `ℵ_ 1` with `ℵ_ 1` vertices such that for all `ε > 0`, if `n` is sufficiently large and `H` is a subgraph on `n` vertices, then `H` contains an i — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/75.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Cardinal

/- Erdős 75. Independent formalization with OpenAI Codex (GPT-6).
The underlying construction is the Specker graph on increasing triples.
Non-increasing triples are kept as isolated vertices. For the finite estimate
see Przemek Chojecki as credited by https://lefttosolve.com/p/Erdos75.erdos_75
and Yi Yu, https://doi.org/10.5281/zenodo.24733797 (the median-split bound).
There is a prior Lean proof listed at Left to Solve, PR 177139. Its source
was not consulted. Here a finite set of m stabbing points gives at most 2d
colors when m < 2^d, even for an infinite family. A greedy sweep and a
weighted fiber argument yield an independent K with
|T| <= 2 |K| (1 + floor(log_2 |K|)) in each nonempty finite family T.
Only the near-linear question in the OPN statement is addressed. -/

-- Three unbounded fibers give a six-point monochromatic configuration.
/-- The ordered Specker pattern 001011. Non-increasing triples are isolated. -/
private def spStep {α : Type} [LinearOrder α] (x y : α × α × α) : Prop :=
  x.1 < x.2.1 ∧ x.2.1 < y.1 ∧ y.1 < x.2.2 ∧ x.2.2 < y.2.1 ∧ y.2.1 < y.2.2

private def spGraph (α : Type) [LinearOrder α] : SimpleGraph (α × α × α) where
  Adj x y := spStep x y ∨ spStep y x
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with h|h <;> exact (lt_asymm h.1 h.2.1)⟩

/-- A low-cardinality labeling takes some fixed value arbitrarily late. -/
private theorem spTail {α C : Type} [LinearOrder α] (ha : Cardinal.mk α = ℵ_ 1)
    (hi : ∀ x : α, (Set.Iio x).Countable) (hc : Cardinal.mk C < ℵ_ 1)
    (f : α → C) : ∃ i, ∀ a, ∃ b > a, f b = i := by
  have : Uncountable α := Cardinal.aleph0_lt_mk_iff.mp (ha ▸ aleph0_lt_aleph_one)
  obtain ⟨i,h⟩ := Cardinal.exists_uncountable_fiber f (hc.trans_eq ha.symm)
  refine ⟨i, fun a => ?_⟩
  by_contra! hn
  have h₁ : (Set.Iic a).Countable := by rw [← Set.Iio_insert];exact (hi a).insert _
  have h₂ : (f ⁻¹' {i}).Countable := h₁.mono fun b hb => le_of_not_gt fun h' => hn b h' hb
  exact not_countable (α := (f ⁻¹' {i})) h₂.to_subtype

private theorem spCollision {α C : Type} [LinearOrder α] (ha : Cardinal.mk α = ℵ_ 1)
    (hi : ∀ x : α, (Set.Iio x).Countable) (hc : Cardinal.mk C < ℵ_ 1)
    (c : α × α × α → C) : ∃ x y, spStep x y ∧ c x = c y := by
  choose p hp using fun a b => spTail ha hi hc (fun d => c (a,b,d))
  choose q hq using fun a => spTail ha hi hc (p a)
  obtain ⟨i,hi'⟩ := spTail ha hi hc q
  have : Uncountable α := Cardinal.aleph0_lt_mk_iff.mp (ha ▸ aleph0_lt_aleph_one)
  obtain ⟨t⟩ := (inferInstance : Nonempty α)
  obtain ⟨a,_,ha'⟩ := hi' t
  obtain ⟨b,hab,hb⟩ := hq a a
  obtain ⟨d,hbd,hd⟩ := hi' b
  obtain ⟨x,hdx,hx⟩ := hp a b d
  obtain ⟨e,hxe,he⟩ := hq d x
  obtain ⟨y,hey,hy⟩ := hp d e e
  exact ⟨(a,b,x),(d,e,y),⟨hab,hbd,hdx,hxe,hey⟩,
    (hx.trans (hb.trans ha')).trans (hy.trans (he.trans hd)).symm⟩

private theorem spCards {α : Type} [LinearOrder α] (ha : Cardinal.mk α = ℵ_ 1)
    (hi : ∀ x : α, (Set.Iio x).Countable) :
    (spGraph α).chromaticCardinal = ℵ_ 1 ∧ Cardinal.mk (α × α × α) = ℵ_ 1 := by
  have h : Cardinal.mk (α × α × α) = ℵ_ 1 := by
    simp only [mk_prod,lift_id,ha,mul_eq_self aleph0_lt_aleph_one.le]
  refine ⟨?_,h⟩
  let s : Set Cardinal := {κ | ∃ (C : Type) (_ : Cardinal.mk C = κ), Nonempty ((spGraph α).Coloring C)}
  have hmem : ℵ_ 1 ∈ s := ⟨_,h,⟨(spGraph α).selfColoring⟩⟩
  change sInf s = _
  refine le_antisymm (csInf_le' hmem) (le_csInf ⟨_,hmem⟩ ?_)
  rintro _ ⟨C,rfl,⟨c⟩⟩
  by_contra! hn
  obtain ⟨x,y,hxy,he⟩ := spCollision ha hi hn c
  exact c.valid (show (spGraph α).Adj x y from Or.inl hxy) he

private theorem spOrdinal : ∃ (α : Type) (_ : LinearOrder α),
    Cardinal.mk α = ℵ_ 1 ∧ ∀ x : α, (Set.Iio x).Countable := by
  let α := (ℵ_ 1 : Cardinal.{0}).ord.ToType
  have h : Cardinal.mk α = ℵ_ 1 := mk_ord_toType _
  refine ⟨α,inferInstance,h,fun x => ?_⟩
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp
    ((mk_Iio_lt x (by unfold α;simp)).trans_eq h))

-- A median split of stabbing points, on an arbitrary linear order.
/-- All triples whose closed span contains a designated point are covered. -/
private def spHit {α : Type} [LinearOrder α] (S : Finset α) (x : α × α × α) : Prop :=
  ∃ p ∈ S, x.1 ≤ p ∧ p ≤ x.2.2

private theorem spMedian {α : Type} [LinearOrder α] {S : Finset α}
    (h : S.Nonempty) :
    ∃ p : α, ∃ L R : Finset α, L.card ≤ S.card/2 ∧ R.card ≤ S.card/2 ∧
      (∀ x ∈ S, x < p → x ∈ L) ∧ (∀ x ∈ S, p < x → x ∈ R) := by
  have hn : 0 < S.card := Finset.card_pos.mpr h
  let i : Fin S.card := ⟨S.card/2,by omega⟩
  let f := S.orderEmbOfFin rfl
  have hf : ∀ x ∈ S, ∃ j, f j = x := by
    intro x hx
    change x ∈ Set.range f
    rwa [Finset.range_orderEmbOfFin]
  refine ⟨f i,(Finset.Iio i).image f,(Finset.Ioi i).image f,?_,?_,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Fin.card_Iio]
  · apply Finset.card_image_le.trans
    rw [Fin.card_Ioi]
    change S.card - 1 - S.card / 2 ≤ _
    omega
  · intro x hx hxp
    obtain ⟨j,rfl⟩ := hf x hx
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Iio.mpr (f.lt_iff_lt.mp hxp),rfl⟩
  · intro x hx hpx
    obtain ⟨j,rfl⟩ := hf x hx
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioi.mpr (f.lt_iff_lt.mp hpx),rfl⟩

/-- A crossing interval receives one of two fresh colors, determined by the middle
coordinate. Disjoint sides reuse their palettes. -/
private def spMix {α : Type} [LinearOrder α] (t : α) (k : ℕ)
    (f g : α × α × α → ℕ) (x : α × α × α) : ℕ :=
  if x.2.2 < t then f x else if t < x.1 then g x else if x.2.1 < t then k else k+1

private theorem spMixValid {α : Type} [LinearOrder α] {t : α} {k : ℕ}
    {f g : α × α × α → ℕ} {x y : α × α × α} (h : spStep x y)
    (hfx : x.2.2 < t → f x < k)
    (hgy : t < y.1 → g y < k)
    (hf : x.2.2 < t → y.2.2 < t → f x ≠ f y)
    (hg : t < x.1 → t < y.1 → g x ≠ g y) :
    spMix t k f g x ≠ spMix t k f g y := by
  unfold spStep at h
  unfold spMix
  grind

/-- This colors even an infinite family of triples provided finitely many points
meet all their spans. The recursion depends on the number of points alone. -/
private theorem spStabbing {α : Type} [LinearOrder α] (d : ℕ) (S : Finset α)
    (h : S.card < 2^d) :
    ∃ c : α × α × α → ℕ, (∀ x, spHit S x → c x < 2*d) ∧
      ∀ x y, spHit S x → spHit S y → spStep x y → c x ≠ c y := by
  induction d generalizing S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp (by simpa using h)
    exact ⟨fun _ => 0, by simp [spHit,he]⟩
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · exact ⟨fun _ => 0, by simp [spHit]⟩
    obtain ⟨t,L,R,hL,hR,hL',hR'⟩ := spMedian hn
    rw [pow_succ] at h
    obtain ⟨f,hf,hf'⟩ := ih L (by omega)
    obtain ⟨g,hg,hg'⟩ := ih R (by omega)
    have hl : ∀ x, spHit S x → x.2.2 < t → spHit L x := by
      rintro x ⟨p,hp,h₁,h₂⟩ hx
      exact ⟨p,hL' p hp (h₂.trans_lt hx),h₁,h₂⟩
    have hr : ∀ x, spHit S x → t < x.1 → spHit R x := by
      rintro x ⟨p,hp,h₁,h₂⟩ hx
      exact ⟨p,hR' p hp (hx.trans_le h₁),h₁,h₂⟩
    refine ⟨spMix t (2*d) f g,?_,?_⟩
    · intro x hx
      have h₁ := fun h₀ => hf x (hl x hx h₀)
      have h₂ := fun h₀ => hg x (hr x hx h₀)
      unfold spMix
      split_ifs with ha hb
      · specialize h₁ ha
        omega
      · specialize h₂ hb
        omega
      all_goals omega
    · intro x y hx hy hxy
      exact spMixValid hxy (fun h₀ => hf x (hl x hx h₀)) (fun h₀ => hg y (hr y hy h₀))
        (fun hu hv => hf' x y (hl x hx hu) (hl y hy hv) hxy)
        (fun hu hv => hg' x y (hr x hx hu) (hr y hy hv) hxy)

-- Weighted independent sets by a color fiber.
/-- The size bound extends to arbitrary real weights. It suffices to hit the
increasing triples, since all remaining vertices are isolated. -/
private theorem spWeighted {α : Type} [LinearOrder α] (d : ℕ) (hd : 0 < d)
    (S : Finset α) (hS : S.card < 2^d)
    (T : Finset (α × α × α)) (w : α × α × α → ℝ)
    (hT : ∀ x ∈ T, x.1 < x.2.1 → x.2.1 < x.2.2 → spHit S x) :
    ∃ I : Finset (α × α × α), I ⊆ T ∧ (spGraph α).IsIndepSet (I : Set _) ∧
      (∑ x ∈ T, w x) / (2*(d:ℝ)) ≤ ∑ x ∈ I, w x := by
  obtain ⟨c,hc,hc'⟩ := spStabbing d S hS
  let f := fun x => if c x < 2*d then c x else 0
  have hk : 0 < 2*d := by omega
  have hf : ∀ x ∈ T, f x ∈ Finset.range (2*d) := by
    intro x _
    rw [Finset.mem_range]
    unfold f
    split <;> assumption
  have hp : ∀ x y, x ∈ T → y ∈ T → spStep x y → f x ≠ f y := by
    intro x y hx hy h
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
    have h₆ := hT x hx h₁ (lt_trans h₂ h₃)
    have h₇ := hT y hy (lt_trans h₃ h₄) h₅
    unfold f
    rw [if_pos (hc _ h₆),if_pos (hc _ h₇)]
    exact hc' _ _ h₆ h₇ ⟨h₁,h₂,h₃,h₄,h₅⟩
  have hsum : (Finset.range (2*d)).card • ((∑ x ∈ T, w x) / (2*(d:ℝ))) ≤
      ∑ x ∈ T, w x := by
    rw [Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity : 2*(d:ℝ) ≠ 0)]
  obtain ⟨i,_,hi⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hf
    ⟨0,Finset.mem_range.mpr hk⟩ hsum
  refine ⟨T.filter (fun x => f x = i), Finset.filter_subset _ _, ?_, hi⟩
  intro x hx y hy _ hxy
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hy
  rcases hxy with h|h
  · exact hp x y h₁ h₃ h (h₂.trans h₄.symm)
  · exact hp y x h₃ h₁ h (h₄.trans h₂.symm)

-- A finite sweep bounds the logarithmic loss using the independent set itself.
/-- Disjoint closed spans cannot support a Specker edge. -/
private theorem spSeparate {α : Type} [LinearOrder α] {x y : α × α × α}
    (h : x.2.2 < y.1) : ¬ (spGraph α).Adj x y := by
  change ¬ (spStep x y ∨ spStep y x)
  unfold spStep
  grind

/-- A greedy least-right-endpoint sweep produces an independent set whose
right endpoints hit every increasing triple in the original family. -/
private theorem spSweep {α : Type} [LinearOrder α] (T : Finset (α × α × α)) :
    ∃ I : Finset (α × α × α), I ⊆ T ∧ (spGraph α).IsIndepSet (I : Set _) ∧
      ∀ x ∈ T, x.1 < x.2.1 → x.2.1 < x.2.2 → spHit (I.image (fun y => y.2.2)) x := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    let F := T.filter fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2
    by_cases hF : F.Nonempty
    · obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image F (fun x => x.2.2) hF
      obtain ⟨hxT,h₁,h₂⟩ := Finset.mem_filter.mp hx
      let U := T.filter fun y => x.2.2 < y.1
      have hU : U ⊂ T := by
        refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
        exact (lt_asymm (lt_trans h₁ h₂) (Finset.mem_filter.mp (h hxT)).2)
      obtain ⟨I,hI,hi,hp⟩ := ih U hU
      have hsep : ∀ y ∈ I, ¬ (spGraph α).Adj x y := by
        intro y hy
        exact spSeparate (Finset.mem_filter.mp (hI hy)).2
      refine ⟨insert x I, Finset.insert_subset_iff.mpr ⟨hxT,hI.trans hU.1⟩,?_,?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl|ha' <;>
          rcases Finset.mem_insert.mp hb with rfl|hb'
        · exact (hab rfl).elim
        · exact hsep _ hb'
        · exact fun h => hsep _ ha' h.symm
        · exact hi ha' hb' hab
      · intro z hz hz₁ hz₂
        by_cases h : x.2.2 < z.1
        · obtain ⟨p,hp',hp₁,hp₂⟩ := hp z (Finset.mem_filter.mpr ⟨hz,h⟩) hz₁ hz₂
          exact ⟨p,Finset.image_mono _ (Finset.subset_insert _ _) hp',hp₁,hp₂⟩
        exact ⟨x.2.2,Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
          le_of_not_gt h,hmin z (Finset.mem_filter.mpr ⟨hz,hz₁,hz₂⟩)⟩
    · refine ⟨∅, Finset.empty_subset _, ?_,?_⟩
      · intro a ha
        exact (Finset.notMem_empty a ha).elim
      exact fun x hx h₁ h₂ => (hF ⟨x,Finset.mem_filter.mpr ⟨hx,h₁,h₂⟩⟩).elim

private theorem spLoss {m n : ℕ} (hmn : m ≤ n) (b : ℕ) :
    (b:ℝ) / (2*((Nat.log 2 n:ℝ)+1)) ≤ (b:ℝ) / (2*((Nat.log 2 m:ℝ)+1)) := by
  have hl : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hmn
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

/-- The logarithm can depend on the independent set's own size. -/
private theorem spImproved {α : Type} [LinearOrder α] (T : Finset (α × α × α)) :
    ∃ K : Finset (α × α × α), K ⊆ T ∧ (spGraph α).IsIndepSet (K : Set _) ∧
      (T.card:ℝ)/(2*((Nat.log 2 K.card:ℝ)+1)) ≤ (K.card:ℝ) := by
  obtain ⟨I,hI,hi,hp⟩ := spSweep T
  let S := I.image (fun x => x.2.2)
  have hS : S.card < 2^(Nat.log 2 I.card+1) :=
    Finset.card_image_le.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
  obtain ⟨J,hJ,hj,hs⟩ := spWeighted _ (Nat.succ_pos _) S hS T (fun _ => 1) hp
  have hb : (T.card:ℝ)/(2*((Nat.log 2 I.card:ℝ)+1)) ≤ (J.card:ℝ) := by simpa using hs
  rcases le_total I.card J.card with h|h
  · exact ⟨J,hJ,hj,(spLoss h _).trans hb⟩
  · exact ⟨I,hI,hi,hb.trans (by exact_mod_cast h)⟩

-- Pass to the requested asymptotic conclusion.
private theorem spLimit (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      (n:ℝ) ^ (1 - ε) < (n:ℝ) / (2*((Nat.log 2 n:ℝ)+1)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha := (isLittleO_log_rpow_atTop he).def (by positivity : 0 < Real.log 2 / 8)
  have hb := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ha
  filter_upwards [hb, Filter.eventually_ge_atTop 2] with n h hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hn₁ : n ≠ 0 := by omega
  have hs : (Nat.log 2 n:ℝ) * Real.log 2 ≤ Real.log (n:ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn₁)
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn'
  change ‖Real.log (n:ℝ)‖ ≤ _ * ‖(n:ℝ) ^ ε‖ at h
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] at h
  have hlt : 2*((Nat.log 2 n:ℝ)+1) < (n:ℝ)^ε := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith
  rw [Real.rpow_sub hn₀,Real.rpow_one]
  exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (mul_lt_mul_of_pos_left hlt hn₀)

theorem Opn.erdos_75 :
    ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      #V = ℵ_ 1 ∧
      ∀ ε > (0 : ℝ),
        ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (H : G.Subgraph),
            H.verts.ncard = n →
            ∃ (I : Finset V),
              (I : Set V) ⊆ H.verts ∧
              G.IsIndepSet (I : Set V) ∧
              (I.card : ℝ) > (n : ℝ) ^ (1 - ε) := by
  obtain ⟨α,hord,ha,hi⟩ := spOrdinal
  obtain ⟨hχ,hα⟩ := spCards ha hi
  refine ⟨_,spGraph α,hχ,hα,fun ε hε => ?_⟩
  filter_upwards [spLimit ε hε,Filter.eventually_gt_atTop 0] with n hn hn₀
  intro H hH
  have hf := Set.finite_of_ncard_pos (hH.symm ▸ hn₀ : 0 < H.verts.ncard)
  have ht : hf.toFinset.card = n := (Set.ncard_eq_toFinset_card H.verts hf).symm.trans hH
  obtain ⟨I,hI,hi',hs⟩ := spImproved hf.toFinset
  have hlarge := (spLoss (Finset.card_le_card hI) _).trans hs
  rw [ht] at hlarge
  exact ⟨I,fun _ hx => hf.mem_toFinset.mp (hI hx),hi',hn.trans_le hlarge⟩
