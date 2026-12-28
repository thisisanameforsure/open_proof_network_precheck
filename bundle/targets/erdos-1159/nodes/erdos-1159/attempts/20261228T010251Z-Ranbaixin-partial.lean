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

/-! Erdős problem 1159: Determine whether there exists a constant $C>1$ such that the following holds. — imported from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/1159.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Configuration

theorem Opn.erdos_1159 :
    ∃ C : ℕ, 1 < C ∧
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
        ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
          1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C := by
  -- approach: A criterion on line labels with exact recovery, surplus energy and a discrete gap at cap four. Compare Plasma AI, erdosproblems.ai/wiki/research/leads/projective_plane_bounded_blocking/identities for the incidence and congruence background. Uniform existence remains open.
  -- licence: CDLA-Permissive-2.0
  have pieces : (∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L,
      ∀ m : ℕ, 0 < m →
        ((∃ S : Set P, ∀ l : L,
          1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ m+1) ↔
        (fun q : ℕ =>
          (fun d : ℕ =>
            ∃ (b : ℕ) (w : L → ZMod d),
            (fun (a : P → ZMod d) (t : L → ℕ) =>
              (∑ l : L, w l) = ((q : ZMod d) + 1) * b ∧
              (∀ p : P, a p = (b : ZMod d) ∨ a p = (b : ZMod d) + q) ∧
              ({p : P | a p = (b : ZMod d) + q} : Set P).ncard = b ∧
              b^2 + (m+1)*(q^2+q+1) + (∑ l : L, t l * (m-t l)) =
                ((m+1)*(q+1)+1)*b ∧
              (m = 3 → 5 ≤ q →
                (fun v : ℕ =>
                  (fun s : ℕ =>
                    v ≤ 3*q+1 ∧ (q = 13 → 22 ≤ b ∧ b ≤ 35) ∧
                    ((v = 0 ∧ q % 3 = 0 ∧ b % 3 = 1) ∨
                      (q ≤ v ∧ (q ≤ s^2 + 3*s + 1 ∨ (q = 7 ∧ s = 0 ∧ b = 22)) ∧
                      (4*q ≤ 3*v+4 ∨
                        (b % 3 ≠ (q+1) % 3 ∧ ¬ ((∃ l : L, t l = 1) ∧ ∃ l : L, t l = 2) ∧
                          q^2+3*q+4 ≤ q*s^2+(2*q+b)*s+4*b))))) (v-q))
                  ({l : L | t l ≠ 0} : Set L).ncard))
              (fun p : P => ∑ l : L, ({k : L | p ∈ k} : Set L).indicator w l)
              (fun l : L => ((w l).val + (m-1)) % m))
            (if 1 < m ∧ Nat.Coprime q m then m else 2*q+1))
          (ProjectivePlane.order P L))) ∧
      (∃ m : ℕ, 0 < m ∧
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L,
        (fun q : ℕ =>
          (fun d : ℕ =>
            ∃ (b : ℕ) (w : L → ZMod d),
            (fun (a : P → ZMod d) (t : L → ℕ) =>
              (∑ l : L, w l) = ((q : ZMod d) + 1) * b ∧
              (∀ p : P, a p = (b : ZMod d) ∨ a p = (b : ZMod d) + q) ∧
              ({p : P | a p = (b : ZMod d) + q} : Set P).ncard = b ∧
              b^2 + (m+1)*(q^2+q+1) + (∑ l : L, t l * (m-t l)) =
                ((m+1)*(q+1)+1)*b ∧
              (m = 3 → 5 ≤ q →
                (fun v : ℕ =>
                  (fun s : ℕ =>
                    v ≤ 3*q+1 ∧ (q = 13 → 22 ≤ b ∧ b ≤ 35) ∧
                    ((v = 0 ∧ q % 3 = 0 ∧ b % 3 = 1) ∨
                      (q ≤ v ∧ (q ≤ s^2 + 3*s + 1 ∨ (q = 7 ∧ s = 0 ∧ b = 22)) ∧
                      (4*q ≤ 3*v+4 ∨
                        (b % 3 ≠ (q+1) % 3 ∧ ¬ ((∃ l : L, t l = 1) ∧ ∃ l : L, t l = 2) ∧
                          q^2+3*q+4 ≤ q*s^2+(2*q+b)*s+4*b))))) (v-q))
                  ({l : L | t l ≠ 0} : Set L).ncard))
              (fun p : P => ∑ l : L, ({k : L | p ∈ k} : Set L).indicator w l)
              (fun l : L => ((w l).val + (m-1)) % m))
            (if 1 < m ∧ Nat.Coprime q m then m else 2*q+1))
          (ProjectivePlane.order P L)) := by
    refine ⟨?_, ?_⟩
    ·
      -- label: Line residue criterion and sparse exceptions at cap four
      -- claim: $\exists S,\ \forall\ell,\ 1\le r_\ell(S)\le m+1\iff \exists b,w\ \text{with pencil, size, energy and sparsity tests for }m$
      have planeResidues : ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
            ∀ _ : ProjectivePlane P L,
            ∀ m : ℕ, 0 < m →
              ((∃ S : Set P, ∀ l : L,
                1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ m+1) ↔
              (fun q : ℕ =>
                (fun d : ℕ =>
                  ∃ (b : ℕ) (w : L → ZMod d),
                  (fun (a : P → ZMod d) (t : L → ℕ) =>
                    (∑ l : L, w l) = ((q : ZMod d) + 1) * b ∧
                    (∀ p : P, a p = (b : ZMod d) ∨ a p = (b : ZMod d) + q) ∧
                    ({p : P | a p = (b : ZMod d) + q} : Set P).ncard = b ∧
                    b^2 + (m+1)*(q^2+q+1) + (∑ l : L, t l * (m-t l)) =
                      ((m+1)*(q+1)+1)*b ∧
                    (m = 3 → 5 ≤ q →
                      (fun v : ℕ =>
                        (fun s : ℕ =>
                          v ≤ 3*q+1 ∧ (q = 13 → 22 ≤ b ∧ b ≤ 35) ∧
                          ((v = 0 ∧ q % 3 = 0 ∧ b % 3 = 1) ∨
                            (q ≤ v ∧ (q ≤ s^2 + 3*s + 1 ∨ (q = 7 ∧ s = 0 ∧ b = 22)) ∧
                            (4*q ≤ 3*v+4 ∨
                              (b % 3 ≠ (q+1) % 3 ∧ ¬ ((∃ l : L, t l = 1) ∧ ∃ l : L, t l = 2) ∧
                                q^2+3*q+4 ≤ q*s^2+(2*q+b)*s+4*b))))) (v-q))
                        ({l : L | t l ≠ 0} : Set L).ncard))
                    (fun p : P => ∑ l : L, ({k : L | p ∈ k} : Set L).indicator w l)
                    (fun l : L => ((w l).val + (m-1)) % m))
                  (if 1 < m ∧ Nat.Coprime q m then m else 2*q+1))
                (ProjectivePlane.order P L)) := by sorry
      exact planeResidues
    ·
      -- label: Find a universal parameter for the line labelling
      -- claim: $\exists m>0\ \forall\Pi\ \exists b\in\mathbb N,\ w:\mathcal L\to\mathbb Z/d,\ Aw\in\{b,b+q\}^{\mathcal P}\ \text{with the total, size, energy and sparsity tests}$
      have uniformLabels : ∃ m : ℕ, 0 < m ∧
            ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
            ∀ _ : ProjectivePlane P L,
              (fun q : ℕ =>
                (fun d : ℕ =>
                  ∃ (b : ℕ) (w : L → ZMod d),
                  (fun (a : P → ZMod d) (t : L → ℕ) =>
                    (∑ l : L, w l) = ((q : ZMod d) + 1) * b ∧
                    (∀ p : P, a p = (b : ZMod d) ∨ a p = (b : ZMod d) + q) ∧
                    ({p : P | a p = (b : ZMod d) + q} : Set P).ncard = b ∧
                    b^2 + (m+1)*(q^2+q+1) + (∑ l : L, t l * (m-t l)) =
                      ((m+1)*(q+1)+1)*b ∧
                    (m = 3 → 5 ≤ q →
                      (fun v : ℕ =>
                        (fun s : ℕ =>
                          v ≤ 3*q+1 ∧ (q = 13 → 22 ≤ b ∧ b ≤ 35) ∧
                          ((v = 0 ∧ q % 3 = 0 ∧ b % 3 = 1) ∨
                            (q ≤ v ∧ (q ≤ s^2 + 3*s + 1 ∨ (q = 7 ∧ s = 0 ∧ b = 22)) ∧
                            (4*q ≤ 3*v+4 ∨
                              (b % 3 ≠ (q+1) % 3 ∧ ¬ ((∃ l : L, t l = 1) ∧ ∃ l : L, t l = 2) ∧
                                q^2+3*q+4 ≤ q*s^2+(2*q+b)*s+4*b))))) (v-q))
                        ({l : L | t l ≠ 0} : Set L).ncard))
                    (fun p : P => ∑ l : L, ({k : L | p ∈ k} : Set L).indicator w l)
                    (fun l : L => ((w l).val + (m-1)) % m))
                  (if 1 < m ∧ Nat.Coprime q m then m else 2*q+1))
                (ProjectivePlane.order P L) := by sorry
      exact uniformLabels
  obtain ⟨criterion, m, hm, labels⟩ := pieces
  refine ⟨m+1, by omega, ?_⟩
  intro P L i u v j
  exact (criterion P L i u v j m hm).mpr (labels P L i u v j)
