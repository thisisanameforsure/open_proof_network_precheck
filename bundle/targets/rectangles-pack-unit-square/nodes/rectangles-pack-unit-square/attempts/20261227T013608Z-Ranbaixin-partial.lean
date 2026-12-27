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
import Defs.AlgebraWeylAlgebra
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.DataSetTriplewise
import Defs.DataSymSym2
import Defs.FieldTheoryMilnorKTheory
import Defs.Geometry2d
import Defs.GeometryMetric
import Defs.GroupTheoryRationalClasses
import Defs.Local
import Defs.LogicEquivFinRotate

/-! Mathoverflow 34145 — imported from google-deepmind/formal-conjectures (FormalConjectures/Mathoverflow/34145.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Real MeasureTheory Measure Module
open Mathoverflow34145

theorem Opn.rectangles_pack_unit_square :
    ∃ c : Configuration, (∀ n, (c.rect n).toSet ⊆ unitSquare) ∧ c.IsPacking := by
  -- approach: Pass from finite packings to an infinite packing by compactness of the pose space. Test interior collisions using the continuous inverse motions; no restriction to axis-aligned placements is needed.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ S T : Set (ℝ × ℝ), IsClosed {p : ((ℝ × ℝ) × Angle) × ((ℝ × ℝ) × Angle) |
        interior (rigidMotion p.1.1 p.1.2 '' S) ∩ interior (rigidMotion p.2.1 p.2.2 '' T) = ∅}) ∧
      (∀ (A : ℕ → Set (((unitInterval × unitInterval) × Angle))) (B : ℕ → ℕ → Set (((unitInterval × unitInterval) × Angle) × ((unitInterval × unitInterval) × Angle))),
        (∀ i, IsClosed (A i)) → (∀ i j, IsClosed (B i j)) →
        ((∀ N : ℕ, ∃ x : ℕ → ((unitInterval × unitInterval) × Angle), (∀ i < N, x i ∈ A i) ∧
          ∀ i < N, ∀ j < N, i ≠ j → (x i, x j) ∈ B i j) ↔
        (∃ x : ℕ → ((unitInterval × unitInterval) × Angle), (∀ i, x i ∈ A i) ∧
          ∀ i j, i ≠ j → (x i, x j) ∈ B i j))) ∧
      (∀ N : ℕ, ∃ x : ℕ → ((unitInterval × unitInterval) × Angle),
        (∀ i < N, rigidMotion (((x i).1.1 : ℝ), ((x i).1.2 : ℝ)) (x i).2 '' (scale (1 / ((i : ℝ)+1)) (1 / ((i : ℝ)+2)) '' unitSquare) ⊆ unitSquare) ∧
        ∀ i < N, ∀ j < N, i ≠ j →
          interior (rigidMotion (((x i).1.1 : ℝ), ((x i).1.2 : ℝ)) (x i).2 '' (scale (1 / ((i : ℝ)+1)) (1 / ((i : ℝ)+2)) '' unitSquare)) ∩
          interior (rigidMotion (((x j).1.1 : ℝ), ((x j).1.2 : ℝ)) (x j).2 '' (scale (1 / ((j : ℝ)+1)) (1 / ((j : ℝ)+2)) '' unitSquare)) = ∅) := by
    refine ⟨?_, ?_, ?_⟩
    ·
      -- label: Closedness of noncollision under arbitrary rigid motions
      -- claim: $\forall S,T\subseteq\mathbb R^2,\ \{(g,h):\operatorname{int}(gS)\cap\operatorname{int}(hT)=\varnothing\}\ \text{is closed}$
      have noCollision : ∀ S T : Set (ℝ × ℝ), IsClosed {p : ((ℝ × ℝ) × Angle) × ((ℝ × ℝ) × Angle) |
              interior (rigidMotion p.1.1 p.1.2 '' S) ∩ interior (rigidMotion p.2.1 p.2.2 '' T) = ∅} := by sorry
      exact noCollision
    ·
      -- label: Compact selection for unary and binary pose constraints
      -- claim: $P=[0,1]^2\times S^1,\ A_i\subseteq P,\ B_{ij}\subseteq P^2\text{ closed}\implies(\text{every finite prefix feasible}\iff\text{jointly feasible})$
      have poseCompactness : ∀ (A : ℕ → Set (((unitInterval × unitInterval) × Angle))) (B : ℕ → ℕ → Set (((unitInterval × unitInterval) × Angle) × ((unitInterval × unitInterval) × Angle))),
              (∀ i, IsClosed (A i)) → (∀ i j, IsClosed (B i j)) →
              ((∀ N : ℕ, ∃ x : ℕ → ((unitInterval × unitInterval) × Angle), (∀ i < N, x i ∈ A i) ∧
                ∀ i < N, ∀ j < N, i ≠ j → (x i, x j) ∈ B i j) ↔
              (∃ x : ℕ → ((unitInterval × unitInterval) × Angle), (∀ i, x i ∈ A i) ∧
                ∀ i j, i ≠ j → (x i, x j) ∈ B i j)) := by sorry
      exact poseCompactness
    ·
      -- label: Finite harmonic rectangle packing with free rotations
      -- claim: $\forall N,\ \{1/(i+1)\times1/(i+2):0\le i<N\}\text{ packs into }[0,1]^2$
      have finitePacking : ∀ N : ℕ, ∃ x : ℕ → ((unitInterval × unitInterval) × Angle),
              (∀ i < N, rigidMotion (((x i).1.1 : ℝ), ((x i).1.2 : ℝ)) (x i).2 '' (scale (1 / ((i : ℝ)+1)) (1 / ((i : ℝ)+2)) '' unitSquare) ⊆ unitSquare) ∧
              ∀ i < N, ∀ j < N, i ≠ j →
                interior (rigidMotion (((x i).1.1 : ℝ), ((x i).1.2 : ℝ)) (x i).2 '' (scale (1 / ((i : ℝ)+1)) (1 / ((i : ℝ)+2)) '' unitSquare)) ∩
                interior (rigidMotion (((x j).1.1 : ℝ), ((x j).1.2 : ℝ)) (x j).2 '' (scale (1 / ((j : ℝ)+1)) (1 / ((j : ℝ)+2)) '' unitSquare)) = ∅ := by sorry
      exact finitePacking
  obtain ⟨closedPair, selectPoses, finiteSol⟩ := pieces
  let pos := fun p : ((unitInterval × unitInterval) × Angle) => ((p.1.1 : ℝ), (p.1.2 : ℝ))
  let S := fun i : ℕ => scale (1 / ((i : ℝ)+1)) (1 / ((i : ℝ)+2)) '' unitSquare
  let move := fun (i : ℕ) (p : (unitInterval × unitInterval) × Angle) => rigidMotion (pos p) p.2 '' S i
  let A := fun i => {p | move i p ⊆ unitSquare}
  let B := fun i j => {p : ((unitInterval × unitInterval) × Angle) × ((unitInterval × unitInterval) × Angle) |
    interior (move i p.1) ∩ interior (move j p.2) = ∅}
  have hpos : Continuous pos := by unfold pos; fun_prop
  have closedBox : IsClosed unitSquare := by
    unfold unitSquare
    exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst
      continuous_const).inter ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)))
  have hA (i : ℕ) : IsClosed (A i) := by
    have eq : A i = ⋂ z ∈ S i, {p | rigidMotion (pos p) p.2 z ∈ unitSquare} := by
      ext p
      simp only [A, move, Set.mem_ofPred_eq, Set.mem_iInter, Set.image_subset_iff]
      rfl
    rw [eq]
    refine isClosed_iInter fun z => isClosed_iInter fun _ => closedBox.preimage
      (show Continuous (fun p => rigidMotion (pos p) p.2 z) from ?_)
    have hc := Angle.continuous_cos.comp (continuous_snd (X := unitInterval × unitInterval))
    have hs := Angle.continuous_sin.comp (continuous_snd (X := unitInterval × unitInterval))
    exact ((hpos.fst.add (hc.const_mul z.1)).sub (hs.const_mul z.2)).prodMk
      ((hpos.snd.add (hs.const_mul z.1)).add (hc.const_mul z.2))
  have hB (i j : ℕ) : IsClosed (B i j) := by
    have H := hpos.prodMk continuous_snd
    exact (closedPair (S i) (S j)).preimage
      ((H.comp continuous_fst).prodMk (H.comp continuous_snd))
  obtain ⟨x,hx,hd⟩ := (selectPoses A B hA hB).mp finiteSol
  exact ⟨⟨fun n => ⟨1 / ((n:ℝ)+1), 1 / ((n:ℝ)+2), pos (x n), (x n).2⟩,
      fun _ => rfl, fun _ => rfl⟩, hx, fun {i j} => hd i j⟩
