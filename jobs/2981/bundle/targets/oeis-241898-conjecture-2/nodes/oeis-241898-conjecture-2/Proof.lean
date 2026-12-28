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
import Defs.AlgebraWeylAlgebra
import Defs.AnalysisSpecialFunctionsAdditiveCharacter
import Defs.CombinatoricsSimpleGraphClique
import Defs.CombinatoricsSimpleGraphColoringVertex
import Defs.FieldTheoryMilnorKTheory
import Defs.GroupTheoryRationalClasses
import Defs.Local

/-! Largest smallest-base in a decomposition of $n$ into at most four squares — imported from google-deepmind/formal-conjectures (FormalConjectures/OEIS/241898.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open Finset
open OeisA241898

private def cfAvoid (n : ℤ) : Prop :=
  ∃ a b c d : ℤ, a ^ 2 ≠ 49 ∧ b ^ 2 ≠ 49 ∧ c ^ 2 ≠ 49 ∧ d ^ 2 ≠ 49 ∧
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n

private theorem cfSafe (x : ℤ) : x ^ 2 ≠ 49 ↔ x ≠ 7 ∧ x ≠ -7 := by
  rw [show (49 : ℤ) = 7 ^ 2 by decide, ne_eq, sq_eq_sq_iff_eq_or_eq_neg, not_or]

private theorem cfReflect (a b c m : ℤ) (h : 3 * m = a + b + c) :
    (a - 2 * m) ^ 2 + (b - 2 * m) ^ 2 + (c - 2 * m) ^ 2 =
    a ^ 2 + b ^ 2 + c ^ 2 := by
  linear_combination 4 * m * h

private def cfLine (x y : ℤ) : Prop :=
  x + y = -7 ∨ x + y = 14 ∨ x - 2 * y = 35 ∨ x - 2 * y = -7 ∨
    y - 2 * x = 35 ∨ y - 2 * x = -7

private theorem cfBlocked (x y z : ℤ) (hm : (7 + x + y) % 3 = 0)
    (hz : z ^ 2 ≠ 49) (hn : ¬ cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2)) :
    cfLine x y := by
  obtain ⟨m, h⟩ : ∃ m : ℤ, 3 * m = 7 + x + y := ⟨(7 + x + y) / 3, by omega⟩
  by_contra hb
  unfold cfLine at hb
  refine hn ⟨7 - 2 * m, x - 2 * m, y - 2 * m, z, ?_, ?_, ?_, hz, ?_⟩
  · rw [cfSafe]
    omega
  · rw [cfSafe]
    omega
  · rw [cfSafe]
    omega
  · rw [cfReflect _ _ _ _ h, show (7 : ℤ) ^ 2 = 49 by decide]

private theorem cfReduce (n : ℕ) (x y z : ℤ) (hp : 0 < x ^ 2 + y ^ 2 + z ^ 2)
    (hn : x ^ 2 + y ^ 2 + z ^ 2 < n) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧ u % 3 ≠ 0 := by
  induction n generalizing x y z with
  | zero => omega
  | succ n ih =>
    by_cases hx : x % 3 = 0
    case neg => exact ⟨x, y, z, rfl, hx⟩
    by_cases hy : y % 3 = 0
    case neg => exact ⟨y, x, z, by ring, hy⟩
    by_cases hz : z % 3 = 0
    case neg => exact ⟨z, x, y, by ring, hz⟩
    obtain ⟨a, rfl⟩ : (3 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx
    obtain ⟨b, rfl⟩ : (3 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero hy
    obtain ⟨c, rfl⟩ : (3 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero hz
    have hs : (3 * a) ^ 2 + (3 * b) ^ 2 + (3 * c) ^ 2 =
        9 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
    obtain ⟨u, v, w, he, hu⟩ := ih a b c (by omega) (by omega)
    obtain ⟨r, hr, ht⟩ : ∃ r : ℤ, r ^ 2 = u ^ 2 ∧ (r + v + w) % 3 ≠ 0 := by
      by_cases h : (u + v + w) % 3 = 0
      · exact ⟨-u, neg_sq u, by omega⟩
      · exact ⟨u, rfl, h⟩
    let m := r + v + w
    refine ⟨3 * r - 2 * m, 3 * v - 2 * m, 3 * w - 2 * m, ?_, ?_⟩
    · rw [cfReflect (3 * r) (3 * v) (3 * w) m (by unfold m; ring), hs, ← he, ← hr]
      ring
    · unfold m
      omega

private theorem cfSign (x : ℤ) :
    ∃ a : ℤ, a ^ 2 = x ^ 2 ∧ (a % 3 = 1 ∨ a % 3 = 0 ∧ 0 ≤ a) := by
  by_cases h : x % 3 = 1 ∨ x % 3 = 0 ∧ 0 ≤ x
  · exact ⟨x, rfl, h⟩
  · exact ⟨-x, neg_sq x, by omega⟩

private theorem cfThree (x : ℤ) : cfAvoid (49 + 49 + 49 + x ^ 2) := by
  by_cases hx : x ^ 2 = 49
  · rw [hx]
    exact ⟨0, 0, 0, 14, by decide⟩
  · exact ⟨1, 5, 11, x, by decide, by decide, by decide, hx, by ring⟩

private theorem cfSmall (x y : ℤ) (hx : x ^ 2 ≠ 49) (hy : y ^ 2 ≠ 49)
    (hn : ¬ cfAvoid (49 + 49 + x ^ 2 + y ^ 2)) :
    x ^ 2 = 0 ∨ x ^ 2 = 196 ∨ x ^ 2 = 441 ∨ x ^ 2 = 2401 := by
  obtain ⟨a, ha, h⟩ := cfSign x
  rw [← ha] at hx hn ⊢
  rw [cfSafe] at hx
  rcases h with h | h
  · have h' := cfBlocked 7 a y (by omega) hy (by simpa using hn)
    unfold cfLine at h'
    obtain rfl | rfl : a = -14 ∨ a = 49 := by omega
    all_goals decide
  · have h' := cfBlocked (-7) a y (by omega) hy (by norm_num; exact hn)
    unfold cfLine at h'
    obtain rfl | rfl : a = 0 ∨ a = 21 := by omega
    all_goals decide

private theorem cfTwo (x y : ℤ) : cfAvoid (49 + 49 + x ^ 2 + y ^ 2) := by
  by_cases hx : x ^ 2 = 49
  · rw [hx]
    exact cfThree y
  by_cases hy : y ^ 2 = 49
  · rw [hy, add_right_comm]
    exact cfThree x
  by_contra hn
  have sx := cfSmall x y hx hy hn
  have sy := cfSmall y x hy hx (by rw [add_right_comm]; exact hn)
  apply hn
  rcases sx with h | h | h | h <;> rcases sy with g | g | g | g <;> rw [h, g]
  · exact ⟨0, 1, 4, 9, by decide⟩
  · exact ⟨0, 1, 2, 17, by decide⟩
  · exact ⟨0, 1, 3, 23, by decide⟩
  · exact ⟨1, 4, 9, 49, by decide⟩
  · exact ⟨0, 1, 2, 17, by decide⟩
  · exact ⟨1, 1, 2, 22, by decide⟩
  · exact ⟨1, 1, 2, 27, by decide⟩
  · exact ⟨2, 3, 9, 51, by decide⟩
  · exact ⟨0, 1, 3, 23, by decide⟩
  · exact ⟨1, 1, 2, 27, by decide⟩
  · exact ⟨1, 3, 3, 31, by decide⟩
  · exact ⟨2, 2, 4, 54, by decide⟩
  · exact ⟨1, 4, 9, 49, by decide⟩
  · exact ⟨2, 3, 9, 51, by decide⟩
  · exact ⟨2, 2, 4, 54, by decide⟩
  · exact ⟨0, 0, 0, 70, by decide⟩
private def cfCross (x y : ℤ) : Prop :=
  ((x = -35 ∨ x = -14) ∧ (y = 0 ∨ y = 21)) ∨
    x = 28 ∧ y = 21 ∨ x = 49 ∧ (y = 42 ∨ y = 63)

private theorem cfCrossLine (x y z : ℤ) (hx : x % 3 = 1) (hy : y % 3 = 0 ∧ 0 ≤ y)
    (hs : x ^ 2 ≠ 49) (ht : z ^ 2 ≠ 49)
    (hn : ¬ cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2)) : cfCross x y := by
  have h := cfBlocked (-x) y z (by omega) ht (by rw [neg_sq]; exact hn)
  have g := cfBlocked (-x) (-y) z (by omega) ht (by rw [neg_sq, neg_sq]; exact hn)
  clear hn ht
  rw [cfSafe] at hs
  unfold cfLine at h g
  unfold cfCross
  omega

private theorem cfMixOne (x y z : ℤ) (h : cfCross x y) (g : cfCross x z) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold cfCross at h g
  rcases h with ⟨(rfl | rfl), (rfl | rfl)⟩ | ⟨rfl, rfl⟩ | ⟨rfl, (rfl | rfl)⟩
  · obtain rfl | rfl : z = 0 ∨ z = 21 := by omega
    · exact ⟨2, 3, 6, 35, by decide⟩
    · exact ⟨0, 3, 5, 41, by decide⟩
  · obtain rfl | rfl : z = 0 ∨ z = 21 := by omega
    · exact ⟨0, 3, 5, 41, by decide⟩
    · exact ⟨0, 2, 6, 46, by decide⟩
  · obtain rfl | rfl : z = 0 ∨ z = 21 := by omega
    · exact ⟨0, 2, 4, 15, by decide⟩
    · exact ⟨0, 1, 3, 26, by decide⟩
  · obtain rfl | rfl : z = 0 ∨ z = 21 := by omega
    · exact ⟨0, 1, 3, 26, by decide⟩
    · exact ⟨1, 1, 6, 33, by decide⟩
  · obtain rfl : z = 21 := by omega
    · exact ⟨0, 3, 5, 41, by decide⟩
  · obtain rfl | rfl : z = 42 ∨ z = 63 := by omega
    · exact ⟨2, 3, 6, 77, by decide⟩
    · exact ⟨1, 1, 9, 90, by decide⟩
  · obtain rfl | rfl : z = 42 ∨ z = 63 := by omega
    · exact ⟨1, 1, 9, 90, by decide⟩
    · exact ⟨3, 3, 13, 101, by decide⟩

private theorem cfMixTwo (x y z : ℤ) (h : cfCross x z) (g : cfCross y z) (p : cfLine x y) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold cfCross at h g
  unfold cfLine at p
  rcases h with ⟨(rfl | rfl), (rfl | rfl)⟩ | ⟨rfl, rfl⟩ | ⟨rfl, (rfl | rfl)⟩
  · obtain rfl | rfl : y = -35 ∨ y = -14 := by omega
    · exact ⟨1, 4, 9, 49, by decide⟩
    · exact ⟨0, 1, 5, 38, by decide⟩
  · obtain rfl | rfl | rfl : y = -35 ∨ y = -14 ∨ y = 28 := by omega
    · exact ⟨2, 2, 4, 54, by decide⟩
    · exact ⟨1, 5, 6, 43, by decide⟩
    · exact ⟨1, 4, 9, 49, by decide⟩
  · obtain rfl : y = -35 := by omega
    · exact ⟨0, 1, 5, 38, by decide⟩
  · obtain rfl | rfl : y = -35 ∨ y = 28 := by omega
    · exact ⟨1, 5, 6, 43, by decide⟩
    · exact ⟨0, 1, 5, 38, by decide⟩
  · obtain rfl | rfl : y = -35 ∨ y = -14 := by omega
    · exact ⟨1, 4, 9, 49, by decide⟩
    · exact ⟨0, 1, 5, 38, by decide⟩
  · omega
  · omega

private theorem cfEdge1 (x y z : ℤ) (l : x ≤ y) (r : y ≤ z) (n : y ≠ 7)
    (p : x + y = -7) (q : cfLine x z) (s : cfLine y z) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold cfLine at s
  rcases q with q | q | q | q | q | q
  · omega
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = 28 ∧ z = 49) := by omega
    · exact ⟨0, 3, 15, 65, by decide⟩
  · omega
  · omega
  · omega
  · omega

private theorem cfEdge2 (x y z : ℤ) (l : x ≤ y) (r : y ≤ z) (n : y ≠ 7)
    (p : x + y = 14) (q : cfLine x z) (s : cfLine y z) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold cfLine at s
  rcases q with q | q | q | q | q | q
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem cfEdge3 (x y z : ℤ) (l : x ≤ y) (r : y ≤ z) (n : y ≠ 7)
    (p : x - 2 * y = 35) (q : cfLine x z) (s : cfLine y z) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold cfLine at s
  rcases q with q | q | q | q | q | q
  · obtain ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ :
        (x = -77 ∧ y = -56 ∧ z = 70) ∨
        (x = -35 ∧ y = -35 ∧ z = 28) := by omega
    · exact ⟨0, 3, 9, 118, by decide⟩
    · exact ⟨0, 3, 5, 57, by decide⟩
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = -35 ∧ z = 49) := by omega
    · exact ⟨0, 0, 0, 70, by decide⟩
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = -35 ∧ z = -35) := by omega
    · exact ⟨1, 1, 1, 61, by decide⟩
  · obtain ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ :
        (x = -119 ∧ y = -77 ∧ z = -56) ∨
        (x = -35 ∧ y = -35 ∧ z = -14) := by omega
    · exact ⟨1, 1, 13, 152, by decide⟩
    · exact ⟨2, 3, 9, 51, by decide⟩
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = -35 ∧ z = -35) := by omega
    · exact ⟨1, 1, 1, 61, by decide⟩
  · omega

private theorem cfEdge4 (x y z : ℤ) (l : x ≤ y) (r : y ≤ z) (n : y ≠ 7)
    (p : x - 2 * y = -7) (q : cfLine x z) (s : cfLine y z) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold cfLine at s
  rcases q with q | q | q | q | q | q
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = -14 ∧ z = 28) := by omega
    · exact ⟨0, 3, 6, 47, by decide⟩
  · omega
  · omega
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -77 ∧ y = -35 ∧ z = -35) := by omega
    · exact ⟨1, 5, 11, 91, by decide⟩
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -17 ∧ y = -5 ∧ z = 1) := by omega
    · exact ⟨1, 1, 1, 19, by decide⟩
  · omega

private theorem cfEdge5 (x y z : ℤ) (l : x ≤ y) (r : y ≤ z) (n : y ≠ 7)
    (p : y - 2 * x = 35) (q : cfLine x z) (s : cfLine y z) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold cfLine at s
  rcases q with q | q | q | q | q | q
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = -35 ∧ z = 28) := by omega
    · exact ⟨0, 3, 5, 57, by decide⟩
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = -35 ∧ z = 49) := by omega
    · exact ⟨0, 0, 0, 70, by decide⟩
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = -35 ∧ z = -35) := by omega
    · exact ⟨1, 1, 1, 61, by decide⟩
  · obtain ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = -35 ∧ z = -14) ∨
        (x = -29 ∧ y = -23 ∧ z = -11) := by omega
    · exact ⟨2, 3, 9, 51, by decide⟩
    · exact ⟨1, 3, 3, 39, by decide⟩
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = -35 ∧ y = -35 ∧ z = -35) := by omega
    · exact ⟨1, 1, 1, 61, by decide⟩
  · omega

private theorem cfEdge6 (x y z : ℤ) (l : x ≤ y) (r : y ≤ z) (n : y ≠ 7)
    (p : y - 2 * x = -7) (q : cfLine x z) (s : cfLine y z) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold cfLine at s
  rcases q with q | q | q | q | q | q
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨rfl, rfl, rfl⟩ :
        (x = 28 ∧ y = 49 ∧ z = 91) := by omega
    · exact ⟨1, 1, 8, 107, by decide⟩
  · omega

private theorem cfSorted (x y z : ℤ) (l : x ≤ y) (r : y ≤ z) (n : y ≠ 7)
    (p : cfLine x y) (q : cfLine x z) (s : cfLine y z) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  rcases p with p | p | p | p | p | p
  · exact cfEdge1 x y z l r n p q s
  · exact cfEdge2 x y z l r n p q s
  · exact cfEdge3 x y z l r n p q s
  · exact cfEdge4 x y z l r n p q s
  · exact cfEdge5 x y z l r n p q s
  · exact cfEdge6 x y z l r n p q s
private theorem cfFlip (x y : ℤ) (p : cfLine x y) : cfLine y x := by
  unfold cfLine at *
  omega

private theorem cfFirst (x y z : ℤ) (l : x ≤ y) (ny : y ≠ 7) (nx : x ≠ 7) (nz : z ≠ 7)
    (p : cfLine x y) (q : cfLine x z) (s : cfLine y z) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  rcases le_total y z with r | r
  · exact cfSorted x y z l r ny p q s
  rcases le_total x z with t | t
  · rw [add_right_comm]
    exact cfSorted x z y t r nz q p (cfFlip _ _ s)
  rw [add_right_comm, add_right_comm 49]
  exact cfSorted z x y t l nx (cfFlip _ _ q) (cfFlip _ _ s) p

private theorem cfAll (x y z : ℤ) (hx : x % 3 = 1) (hy : y % 3 = 1) (hz : z % 3 = 1)
    (sx : x ^ 2 ≠ 49) (sy : y ^ 2 ≠ 49) (sz : z ^ 2 ≠ 49) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  by_contra hn
  have p := cfBlocked x y z (by omega) sz hn
  have q := cfBlocked x z y (by omega) sy (by rw [add_right_comm]; exact hn)
  have s := cfBlocked y z x (by omega) sx (by rw [add_right_comm, add_right_comm 49]; exact hn)
  apply hn
  rw [cfSafe] at sx sy sz
  rcases le_total x y with l | l
  · exact cfFirst x y z l sy.1 sx.1 sz.1 p q s
  · rw [add_right_comm 49]
    exact cfFirst y x z l sx.1 sy.1 sz.1 (cfFlip _ _ p) s q

private theorem cfSingles (x y z : ℤ) (hx : x % 3 = 1) (hy : y % 3 = 0 ∧ 0 ≤ y)
    (hz : z % 3 = 0 ∧ 0 ≤ z) (sx : x ^ 2 ≠ 49) (sy : y ^ 2 ≠ 49) (sz : z ^ 2 ≠ 49) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  by_contra hn
  have h := cfCrossLine x y z hx hy sx sz hn
  have g := cfCrossLine x z y hx hz sx sy (by rw [add_right_comm]; exact hn)
  exact hn (cfMixOne x y z h g)

private theorem cfDoubles (x y z : ℤ) (hx : x % 3 = 1) (hy : y % 3 = 1)
    (hz : z % 3 = 0 ∧ 0 ≤ z) (sx : x ^ 2 ≠ 49) (sy : y ^ 2 ≠ 49) (sz : z ^ 2 ≠ 49) :
    cfAvoid (49 + x ^ 2 + y ^ 2 + z ^ 2) := by
  by_contra hn
  have h := cfCrossLine x z y hx hz sx sy (by rw [add_right_comm]; exact hn)
  have g := cfCrossLine y z x hy hz sy sx (by rw [add_right_comm, add_right_comm 49]; exact hn)
  have p := cfBlocked x y z (by omega) sz hn
  exact hn (cfMixTwo x y z h g p)

private theorem cfSingle (a b c : ℤ) : cfAvoid (49 + a ^ 2 + b ^ 2 + c ^ 2) := by
  by_cases hp : 0 < a ^ 2 + b ^ 2 + c ^ 2
  case neg =>
    have ha := sq_nonneg a
    have hb := sq_nonneg b
    have hc := sq_nonneg c
    rw [show 49 + a ^ 2 + b ^ 2 + c ^ 2 = 49 by omega]
    exact ⟨0, 2, 3, 6, by decide⟩
  obtain ⟨u, v, w, h, hu⟩ :=
    cfReduce (a ^ 2 + b ^ 2 + c ^ 2).toNat.succ a b c hp (by omega)
  obtain ⟨x, ex, hx⟩ := cfSign u
  obtain ⟨y, ey, hy⟩ := cfSign v
  obtain ⟨z, ez, hz⟩ := cfSign w
  have rx : x % 3 = 1 := by
    rcases hx with hx | hx
    · exact hx
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp ex with h | h <;> omega
  rw [show 49 + a ^ 2 + b ^ 2 + c ^ 2 = 49 + x ^ 2 + y ^ 2 + z ^ 2 by
    rw [ex, ey, ez]; omega]
  by_cases sx : x ^ 2 = 49
  · rw [sx]
    exact cfTwo y z
  by_cases sy : y ^ 2 = 49
  · rw [sy, add_right_comm 49]
    exact cfTwo x z
  by_cases sz : z ^ 2 = 49
  · rw [sz, add_right_comm, add_right_comm 49]
    exact cfTwo x y
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact cfAll x y z rx hy hz sx sy sz
  · exact cfDoubles x y z rx hy hz sx sy sz
  · rw [add_right_comm]
    exact cfDoubles x z y rx hz hy sx sz sy
  · exact cfSingles x y z rx hy hz sx sy sz

private theorem cfGeneral (a b c d : ℤ) : cfAvoid (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  by_cases ha : a ^ 2 = 49
  · rw [ha]
    exact cfSingle b c d
  by_cases hb : b ^ 2 = 49
  · rw [hb, add_comm _ 49]
    exact cfSingle a c d
  by_cases hc : c ^ 2 = 49
  · rw [hc, add_right_comm _ _ 49, add_comm _ 49]
    exact cfSingle a b d
  by_cases hd : d ^ 2 = 49
  · rw [hd, add_right_comm, add_right_comm _ _ 49, add_comm _ 49]
    exact cfSingle a b c
  exact ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩

private theorem cfNat (x : ℤ) (hx : x ^ 2 ≠ 49) : x.natAbs ≠ 7 := by
  intro he
  have hh : |x| = 7 := by rw [← Int.natCast_natAbs, he]; rfl
  apply hx
  rw [← sq_abs, hh]
  decide


theorem Opn.conjecture_2 :
    ∀ n : ℕ, ∃ a b c d : ℕ,
      a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  intro n
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  obtain ⟨r, s, t, u, hr, hs, ht, hu, e⟩ := cfGeneral a b c d
  refine ⟨r.natAbs, s.natAbs, t.natAbs, u.natAbs,
    cfNat r hr, cfNat s hs, cfNat t ht, cfNat u hu, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [Int.natCast_natAbs, sq_abs] using e

