import Mathlib
import Defs.ListColouring
import Defs.ChoiceNumber
import Nodes.«variant-f5d79df0».Context

/-! The choice number and the predicate agree. The Introduction of N. Alon, "Choice numbers of
graphs: a probabilistic approach" (Combin. Probab. Comput. 1 (1992), 107–114) defines the choice
number `ch(G)` as the least `k` for which `G` is `k`-choosable. The statements of this target
never mention `ch`: they write "`ch(G) ≤ x`" as "`G` is `k`-choosable for some `k ≤ x`" and
"`ch(G) > x`" as "every `k` for which `G` is `k`-choosable exceeds `x`". This statement is the
bridge to the target's `Opn.choiceNumber`, which takes values in `ℕ∞` (`⊤` when no `k` works):
for every graph `G` (on any vertex type `V : Type`, which covers every graph of this target)
and every natural number `k`, `ch(G) ≤ k` holds exactly
when `G` is `k`-choosable. It stands beside the root of Erdős problem 753, which does not use
it. -/

/-- Choosability is monotone in the list size: shrink each list to a `k`-subset. -/
private theorem Opn.isChoosable_mono {V : Type*} (G : SimpleGraph V) (k l : ℕ) :
    k ≤ l → Opn.IsChoosable G k → Opn.IsChoosable G l := by
  intro hkl h S hS
  have hsub : ∀ v, ∃ T : Finset ℕ, T ⊆ S v ∧ T.card = k := fun v =>
    Finset.exists_subset_card_eq (by rw [hS v]; exact hkl)
  choose T hT hTc using hsub
  obtain ⟨f, hf, hadj⟩ := h T hTc
  exact ⟨f, fun v => hT v (hf v), hadj⟩

theorem Opn.choiceNumber_le_iff :
    ∀ (V : Type) (G : SimpleGraph V) (k : ℕ),
      Opn.choiceNumber G ≤ (k : ℕ∞) ↔ Opn.IsChoosable G k := by
  intro V G k
  constructor
  · -- if `ch(G) ≤ k` but `G` were not `k`-choosable, then by monotonicity every `j` for which
    -- `G` is `j`-choosable would be at least `k + 1`, so the least such `j` would be too
    intro h
    by_contra hk
    have hlt : ∀ j : ℕ, Opn.IsChoosable G j → k + 1 ≤ j := by
      intro j hj
      by_contra hjk
      exact hk (Opn.isChoosable_mono G j k (by omega) hj)
    have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ Opn.choiceNumber G := by
      unfold Opn.choiceNumber
      exact le_iInf₂ (fun j hj => by exact_mod_cast hlt j hj)
    have h2 : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := le_trans h1 h
    have h3 : k + 1 ≤ k := by exact_mod_cast h2
    omega
  · -- `k` is one of the numbers the least is taken over
    intro h
    exact iInf₂_le (f := fun (k : ℕ) (_ : k ∈ {k : ℕ | Opn.IsChoosable G k}) => (k : ℕ∞)) k h
