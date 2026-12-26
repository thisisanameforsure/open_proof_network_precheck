/-
Copyright 2026 The Formal Conjectures Authors.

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
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.TopologyHomogeneous

/-! Conjectures around homogeneous topological spaces — imported from google-deepmind/formal-conjectures (FormalConjectures/Paper/Homogenous.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open TopologicalSpace Topology Filter Set
open scoped Cardinal

theorem Opn.homogeneousSpace_exists_surjective :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧ HomogeneousSpace Y ∧
        ∃ f : Y → X, Continuous f ∧ f.Surjective := by
  -- approach: Encode each point by its clopen decisions, then extend the identity from principal ultrafilters.
  -- licence: CDLA-Permissive-2.0
  -- label: Powersets represented by clopens on homogeneous compacta
  -- claim: $\forall A\ \exists Y,\ B:\mathcal P(A)\hookrightarrow\mathrm{Clop}(Y)$
  -- Here Y is compact, Hausdorff and homogeneous. B preserves top,
  -- intersections and complements. Singletons have nonempty images.
  have hB : ∀ A : Type,
      ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧
        HomogeneousSpace Y ∧ ∃ B : Set A → Set Y,
          (∀ s, IsClopen (B s)) ∧ B Set.univ = Set.univ ∧
          (∀ s t, B (s ∩ t) = B s ∩ B t) ∧
          (∀ s, B sᶜ = (B s)ᶜ) ∧ ∀ a, (B {a}).Nonempty := by sorry
  intro X tX hX kX
  obtain ⟨Y, tY, hY, kY, hhom, B, hcl, hu, hi, hc, hs⟩ := hB X
  have monoB : Monotone B := by
    intro s t h
    have hst : B s ∩ B t = B s := (hi s t).symm.trans (congrArg B (inter_eq_left.mpr h))
    exact inter_eq_left.mp hst
  let F : Y → Filter X := fun y =>
    { sets := {s | y ∈ B s}
      univ_sets := show y ∈ B Set.univ by simpa only [hu] using (Set.mem_univ y : y ∈ (Set.univ : Set Y))
      sets_of_superset := fun h hst => monoB hst h
      inter_sets := by
        intro s t h k
        change y ∈ B (s ∩ t)
        rw [hi]
        exact ⟨h, k⟩ }
  let g : Y → Ultrafilter X := fun y =>
    Ultrafilter.ofComplNotMemIff (F y) (by
      intro s
      change y ∉ B sᶜ ↔ y ∈ B s
      rw [hc]
      simp)
  have cg : Continuous g := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨s, rfl⟩
    exact (hcl s).isOpen
  refine ⟨Y, tY, hY, kY, hhom, Ultrafilter.extend (id : X → X) ∘ g,
    (continuous_ultrafilter_extend _).comp cg, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := hs x
  have gy : g y = (pure x : Ultrafilter X) := by
    apply Ultrafilter.eq_of_le
    intro s hx
    have hxs : x ∈ s := Ultrafilter.mem_pure.mp hx
    exact monoB (Set.singleton_subset_iff.mpr hxs) hy
  exact ⟨y, by rw [Function.comp_apply, gy, ultrafilter_extend_pure]; rfl⟩
