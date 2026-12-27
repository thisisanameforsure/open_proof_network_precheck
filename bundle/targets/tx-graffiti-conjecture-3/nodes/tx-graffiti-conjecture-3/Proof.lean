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
import Defs.CombinatoricsSimpleGraphDomination
import Defs.CombinatoricsSimpleGraphMatching
import Defs.CombinatoricsSimpleGraphSaturation

/-! TxGraffiti Conjecture 3: independent domination versus saturation (regular) — imported from google-deepmind/formal-conjectures (FormalConjectures/Arxiv/2507.17780/3.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open SimpleGraph

/-
The 50-vertex graph is an existing mathematical example. See the formula
incidence construction in K. Afrasyab, arXiv:2609.10783, section 2 and
the earlier release doi:10.5281/zenodo.21852504. This is a separate
formal proof. The lower bound uses cardinality inequalities inside the
closed-neighborhood hypergraph, including a split along a four-edge cut.
Rule txStep is a case split on how a given vertex is dominated. Rule
txSum adds inequalities supported on disjoint vertex sets. The 502
applications below are independently generated for this proof. Each
numerical set check is evaluated by the kernel.
The three numbers encode the sorted neighbor columns in radix 64, low
digits first. Vertices 0,...,29 form pairs. Vertices 30,...,49 are clauses.
-/
private abbrev TxV := Fin 50
private def txColumn (n : ℕ) (v : TxV) : TxV :=
  ⟨(n >>> (6 * v.val)) % 64 % 50, Nat.mod_lt _ (by decide)⟩
private def txA : TxV → TxV := txColumn 9068868063972543568843615541881608587359329847437581456510384257540718468729476928253953
private def txB : TxV → TxV := txColumn 266218147225560833226975912363900752997808899885434335918988773532860062139606265303041958
private def txC : TxV → TxV := txColumn 362730573663629750347304582007777109469005424661469911732584105746294769867018685543012401

private def txAdj (v w : TxV) : Prop := w = txA v ∨ w = txB v ∨ w = txC v
private abbrev txDec : DecidableRel txAdj := by
  intro v w
  unfold txAdj
  infer_instance

private theorem txColumns : ∀ v : TxV, v ≠ txA v ∧ v ≠ txB v ∧ v ≠ txC v ∧
    txA v ≠ txB v ∧ txA v ≠ txC v ∧ txB v ≠ txC v ∧
    txAdj (txA v) v ∧ txAdj (txB v) v ∧ txAdj (txC v) v := by
  unfold txAdj
  decide +kernel

private def txG : SimpleGraph TxV where
  Adj := txAdj
  symm := by
    constructor
    rintro v w (rfl | rfl | rfl)
    · exact (txColumns v).2.2.2.2.2.2.1
    · exact (txColumns v).2.2.2.2.2.2.2.1
    · exact (txColumns v).2.2.2.2.2.2.2.2
  loopless := by
    constructor
    intro v h
    rcases txColumns v with ⟨a, b, c, _⟩
    exact h.elim a (fun h' => h'.elim b c)


private theorem txReg [DecidableRel txG.Adj] (x : TxV) : txG.degree x = 3 := by
  have ne : txG.neighborFinset x = {txA x, txB x, txC x} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    change txAdj x y ↔ _
    simp [txAdj]
  obtain ⟨_, _, _, ab, ac, bc, _⟩ := txColumns x
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ne,
    Finset.card_insert_of_notMem (by simp [ab, ac]),
    Finset.card_insert_of_notMem (by simp [bc]), Finset.card_singleton]

/- The mask S records a set of candidate vertices. Every dominating set
has at least k members in S. We never enumerate all dominating sets. -/
private def txBag (D : Finset TxV) (S : ℕ) :=
  D.filter (fun v => S.testBit v.val = true)
private def txBound (k S : ℕ) : Prop :=
  ∀ D : Finset TxV, txG.IsDominating ↑D → k ≤ (txBag D S).card

private theorem txZero : txBound 0 0 := fun _ _ => Nat.zero_le _

private abbrev txSub (v : TxV) (a z : ℕ) :=
  (a &&& z) = a ∧ a.testBit v.val = false ∧ z.testBit v.val = true

private theorem txRise {v : TxV} {k a z : ℕ} {D : Finset TxV} (hd : txG.IsDominating ↑D)
    (hv : v ∈ D) (h : txBound k a) (t : txSub v a z) :
    k+1 ≤ (txBag D z).card := by
  have sub : txBag D a ⊆ txBag D z := by
    intro i hi
    obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    have aux := congrArg (fun s : ℕ => s.testBit i.val) t.1
    rw [Nat.testBit_and, ht] at aux
    simpa using aux
  have strict : txBag D a ⊂ txBag D z := by
    refine (Finset.ssubset_iff_of_subset sub).mpr ⟨v, Finset.mem_filter.mpr ⟨hv, t.2.2⟩, ?_⟩
    intro hv'
    have hh := (Finset.mem_filter.mp hv').2
    simp [t.2.1] at hh
  exact Nat.lt_of_le_of_lt (h D hd) (Finset.card_lt_card strict)

private theorem txStep (v : TxV) {k a b c d z : ℕ}
    (ha : txBound k a) (hb : txBound k b) (hc : txBound k c) (hd : txBound k d)
    (checks : txSub v a z ∧ txSub (txA v) b z ∧ txSub (txB v) c z ∧ txSub (txC v) d z) :
    txBound (k+1) z := by
  intro D h
  rcases h v with hin | ⟨y, hy, ht⟩
  · exact txRise h hin ha checks.1
  · change txAdj v y at ht
    rcases ht with rfl | rfl | rfl
    · exact txRise h hy hb checks.2.1
    · exact txRise h hy hc checks.2.2.1
    · exact txRise h hy hd checks.2.2.2


private theorem txSum {k l a b z : ℕ} (ha : txBound k a) (hb : txBound l b)
    (checks : (a &&& b) = 0 ∧ (a ||| b) = z) : txBound (k+l) z := by
  intro D h
  have dis : Disjoint (txBag D a) (txBag D b) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have aux := congrArg (fun s : ℕ => s.testBit x.val) checks.1
    rw [Nat.testBit_and, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at aux
    simp at aux
  have eq : txBag D a ∪ txBag D b = txBag D z := by
    ext i
    simp [txBag, ← checks.2, Nat.testBit_or, and_or_left]
  rw [← eq, Finset.card_union_of_disjoint dis]
  exact Nat.add_le_add (ha D h) (hb D h)


private theorem tx001 : txBound 1 4362141698 := txStep 32 txZero txZero txZero txZero (by decide +kernel)
private theorem tx002 : txBound 2 347959526146 := txStep 9 tx001 tx001 tx001 tx001 (by decide +kernel)
private theorem tx003 : txBound 3 70751063442226 := txStep 4 tx002 tx002 tx002 tx002 (by decide +kernel)
private theorem tx004 : txBound 1 70368813383696 := txStep 46 txZero txZero txZero txZero (by decide +kernel)
private theorem tx005 : txBound 2 70437532926512 := txStep 36 tx004 tx004 tx004 tx004 (by decide +kernel)
private theorem tx006 : txBound 3 70438607847986 := txStep 30 tx005 tx005 tx005 tx005 (by decide +kernel)
private theorem tx007 : txBound 4 70752140460850 := txStep 20 tx003 tx003 tx003 tx006 (by decide +kernel)
private theorem tx008 : txBound 2 72572132720642 := txStep 21 tx001 tx001 tx001 tx001 (by decide +kernel)
private theorem tx009 : txBound 2 70369888305170 := txStep 30 tx004 tx004 tx004 tx004 (by decide +kernel)
private theorem tx010 : txBound 3 72573206593554 := txStep 17 tx008 tx009 tx008 tx009 (by decide +kernel)
private theorem tx011 : txBound 4 72916803978002 := txStep 9 tx010 tx010 tx010 tx010 (by decide +kernel)
private theorem tx012 : txBound 1 72567770578944 := txStep 21 txZero txZero txZero txZero (by decide +kernel)
private theorem tx013 : txBound 2 72911367963392 := txStep 9 tx012 tx012 tx012 tx012 (by decide +kernel)
private theorem tx014 : txBound 1 275954794496 := txStep 20 txZero txZero txZero txZero (by decide +kernel)
private theorem tx015 : txBound 2 70679058710576 := txStep 4 tx014 tx014 tx014 tx014 (by decide +kernel)
private theorem tx016 : txBound 3 72946801443632 := txStep 5 tx013 tx013 tx015 tx015 (by decide +kernel)
private theorem tx017 : txBound 4 72951163585330 := txStep 32 tx016 tx016 tx016 tx016 (by decide +kernel)
private theorem tx018 : txBound 1 1074921474 := txStep 30 txZero txZero txZero txZero (by decide +kernel)
private theorem tx019 : txBound 2 2204460318722 := txStep 17 tx001 tx018 tx001 tx018 (by decide +kernel)
private theorem tx020 : txBound 3 2548057703170 := txStep 9 tx019 tx019 tx019 tx019 (by decide +kernel)
private theorem tx021 : txBound 4 72951161619250 := txStep 4 tx020 tx020 tx020 tx020 (by decide +kernel)
private theorem tx022 : txBound 5 72951163716402 := txStep 41 tx007 tx011 tx017 tx021 (by decide +kernel)
private theorem tx023 : txBound 2 70643692339729 := txStep 38 tx004 tx004 tx004 tx004 (by decide +kernel)
private theorem tx024 : txBound 3 72848084369939 := txStep 1 tx023 tx008 tx008 tx023 (by decide +kernel)
private theorem tx025 : txBound 1 68719542816 := txStep 36 txZero txZero txZero txZero (by decide +kernel)
private theorem tx026 : txBound 2 72636490121760 := txStep 21 tx025 tx025 tx025 tx025 (by decide +kernel)
private theorem tx027 : txBound 3 72641858830883 := txStep 1 tx026 tx026 tx026 tx026 (by decide +kernel)
private theorem tx028 : txBound 3 70442901635635 := txStep 1 tx005 tx005 tx005 tx005 (by decide +kernel)
private theorem tx029 : txBound 4 72916803846707 := txStep 5 tx024 tx027 tx024 tx028 (by decide +kernel)
private theorem tx030 : txBound 1 2199025483808 := txStep 41 txZero txZero txZero txZero (by decide +kernel)
private theorem tx031 : txBound 2 72636556247088 := txStep 5 tx004 tx030 tx030 tx004 (by decide +kernel)
private theorem tx032 : txBound 3 72911435203121 := txStep 38 tx031 tx031 tx031 tx031 (by decide +kernel)
private theorem tx033 : txBound 2 72636557164592 := txStep 5 tx012 tx012 tx012 tx004 (by decide +kernel)
private theorem tx034 : txBound 3 72641925873715 := txStep 1 tx033 tx033 tx033 tx033 (by decide +kernel)
private theorem tx035 : txBound 3 72641924956211 := txStep 1 tx031 tx031 tx031 tx031 (by decide +kernel)
private theorem tx036 : txBound 4 72916803912243 := txStep 30 tx032 tx032 tx034 tx035 (by decide +kernel)
private theorem tx037 : txBound 2 70441828024336 := txStep 16 tx004 tx004 tx004 tx004 (by decide +kernel)
private theorem tx038 : txBound 2 2203387625506 := txStep 32 tx030 tx030 tx030 tx030 (by decide +kernel)
private theorem tx039 : txBound 3 72640851279922 := txStep 5 tx037 tx038 tx038 tx037 (by decide +kernel)
private theorem tx040 : txBound 4 72915730235955 := txStep 38 tx039 tx039 tx039 tx039 (by decide +kernel)
private theorem tx041 : txBound 1 274878956033 := txStep 38 txZero txZero txZero txZero (by decide +kernel)
private theorem tx042 : txBound 2 347893596673 := txStep 16 tx041 tx041 tx041 tx041 (by decide +kernel)
private theorem tx043 : txBound 2 69794464290 := txStep 30 tx025 tx025 tx025 tx025 (by decide +kernel)
private theorem tx044 : txBound 3 348967338531 := txStep 1 tx042 tx043 tx042 tx043 (by decide +kernel)
private theorem tx045 : txBound 4 70717780722227 := txStep 46 tx044 tx044 tx044 tx044 (by decide +kernel)
private theorem tx046 : txBound 5 72916803977779 := txStep 17 tx029 tx036 tx040 tx045 (by decide +kernel)
private theorem tx047 : txBound 6 635901117139763 := txStep 49 tx022 tx022 tx046 tx022 (by decide +kernel)
private theorem tx048 : txBound 1 290271120064512 := txStep 25 txZero txZero txZero txZero (by decide +kernel)
private theorem tx049 : txBound 1 17592202829952 := txStep 44 txZero txZero txZero txZero (by decide +kernel)
private theorem tx050 : txBound 2 307863306121344 := txStep 13 tx048 tx049 tx049 tx048 (by decide +kernel)
private theorem tx051 : txBound 1 17594383859712 := txStep 24 txZero txZero txZero txZero (by decide +kernel)
private theorem tx052 : txBound 2 307865453604864 := txStep 13 tx048 tx048 tx051 tx048 (by decide +kernel)
private theorem tx053 : txBound 3 312263500116160 := txStep 6 tx050 tx052 tx050 tx050 (by decide +kernel)
private theorem tx054 : txBound 4 453000997417152 := txStep 47 tx053 tx053 tx053 tx053 (by decide +kernel)
private theorem tx055 : txBound 1 2164523072 := txStep 31 txZero txZero txZero txZero (by decide +kernel)
private theorem tx056 : txBound 1 281475018915840 := txStep 48 txZero txZero txZero txZero (by decide +kernel)
private theorem tx057 : txBound 2 290273276198976 := txStep 25 tx055 tx056 tx056 tx055 (by decide +kernel)
private theorem tx058 : txBound 2 299069369221184 := txStep 24 tx056 tx055 tx056 tx056 (by decide +kernel)
private theorem tx059 : txBound 3 307865462255680 := txStep 13 tx057 tx057 tx058 tx057 (by decide +kernel)
private theorem tx060 : txBound 2 21992430379200 := txStep 6 tx049 tx051 tx049 tx049 (by decide +kernel)
private theorem tx061 : txBound 2 21992397086912 := txStep 6 tx049 tx055 tx049 tx049 (by decide +kernel)
private theorem tx062 : txBound 3 303467415740608 := txStep 48 tx060 tx060 tx060 tx061 (by decide +kernel)
private theorem tx063 : txBound 4 312263508816064 := txStep 14 tx053 tx053 tx059 tx062 (by decide +kernel)
private theorem tx064 : txBound 1 140737497300992 := txStep 47 txZero txZero txZero txZero (by decide +kernel)
private theorem tx065 : txBound 1 145135535652864 := txStep 19 txZero txZero txZero txZero (by decide +kernel)
private theorem tx066 : txBound 2 153931637112832 := txStep 14 tx064 tx065 tx064 tx064 (by decide +kernel)
private theorem tx067 : txBound 3 171523839942784 := txStep 44 tx066 tx066 tx066 tx066 (by decide +kernel)
private theorem tx068 : txBound 2 426610554339328 := txStep 19 tx056 tx064 tx056 tx056 (by decide +kernel)
private theorem tx069 : txBound 3 452998833418240 := txStep 13 tx068 tx068 tx068 tx068 (by decide +kernel)
private theorem tx070 : txBound 3 444202757169280 := txStep 44 tx068 tx068 tx068 tx068 (by decide +kernel)
private theorem tx071 : txBound 4 452998850211968 := txStep 25 tx067 tx069 tx070 tx067 (by decide +kernel)
private theorem tx072 : txBound 2 140739661824064 := txStep 31 tx064 tx064 tx064 tx064 (by decide +kernel)
private theorem tx073 : txBound 3 167127940902976 := txStep 13 tx072 tx072 tx072 tx072 (by decide +kernel)
private theorem tx074 : txBound 4 171525987430592 := txStep 6 tx067 tx073 tx067 tx073 (by decide +kernel)
private theorem tx075 : txBound 5 453000997695680 := txStep 18 tx054 tx063 tx071 tx074 (by decide +kernel)
private theorem tx076 : txBound 1 4398047051840 := txStep 42 txZero txZero txZero txZero (by decide +kernel)
private theorem tx077 : txBound 2 146235047329856 := txStep 15 tx065 tx065 tx065 tx076 (by decide +kernel)
private theorem tx078 : txBound 3 436506167394368 := txStep 25 tx077 tx077 tx077 tx077 (by decide +kernel)
private theorem tx079 : txBound 3 163827250159808 := txStep 44 tx077 tx077 tx077 tx077 (by decide +kernel)
private theorem tx080 : txBound 4 454098353451200 := txStep 13 tx078 tx079 tx079 tx078 (by decide +kernel)
private theorem tx081 : txBound 3 452998841774208 := txStep 19 tx050 tx050 tx050 tx050 (by decide +kernel)
private theorem tx082 : txBound 3 449700306153600 := txStep 15 tx050 tx050 tx050 tx050 (by decide +kernel)
private theorem tx083 : txBound 2 299069327810688 := txStep 18 tx049 tx049 tx049 tx049 (by decide +kernel)
private theorem tx084 : txBound 3 440906327842944 := txStep 15 tx083 tx083 tx083 tx083 (by decide +kernel)
private theorem tx085 : txBound 4 454100500934784 := txStep 14 tx081 tx081 tx082 tx084 (by decide +kernel)
private theorem tx086 : txBound 4 454100500148416 := txStep 15 tx053 tx053 tx053 tx053 (by decide +kernel)
private theorem tx087 : txBound 1 281477124980736 := txStep 18 txZero txZero txZero txZero (by decide +kernel)
private theorem tx088 : txBound 2 426612659847360 := txStep 6 tx065 tx065 tx065 tx087 (by decide +kernel)
private theorem tx089 : txBound 2 285875171508416 := txStep 6 tx087 tx087 tx076 tx087 (by decide +kernel)
private theorem tx090 : txBound 3 427712171524288 := txStep 15 tx088 tx088 tx088 tx089 (by decide +kernel)
private theorem tx091 : txBound 4 454100450603200 := txStep 13 tx090 tx090 tx090 tx090 (by decide +kernel)
private theorem tx092 : txBound 5 454100500934848 := txStep 31 tx080 tx085 tx086 tx091 (by decide +kernel)
private theorem tx093 : txBound 6 454237952471232 := txStep 22 tx075 tx092 tx075 tx075 (by decide +kernel)
private theorem tx094 : txBound 12 1090139069610995 := txSum tx047 tx093 (by decide +kernel)
private theorem tx095 : txBound 2 280316936194 := txStep 20 tx001 tx001 tx001 tx001 (by decide +kernel)
private theorem tx096 : txBound 3 2548059668530 := txStep 5 tx095 tx095 tx095 tx095 (by decide +kernel)
private theorem tx097 : txBound 2 2268817653810 := txStep 5 tx018 tx018 tx018 tx018 (by decide +kernel)
private theorem tx098 : txBound 3 72637631037490 := txStep 41 tx009 tx009 tx033 tx097 (by decide +kernel)
private theorem tx099 : txBound 3 70717780721682 := txStep 30 tx037 tx037 tx095 tx037 (by decide +kernel)
private theorem tx100 : txBound 4 72916803977266 := txStep 17 tx096 tx098 tx039 tx099 (by decide +kernel)
private theorem tx101 : txBound 5 635866757400883 := txStep 49 tx100 tx100 tx100 tx100 (by decide +kernel)
private theorem tx102 : txBound 6 635883937270579 := txStep 8 tx046 tx101 tx046 tx046 (by decide +kernel)
private theorem tx103 : txBound 11 1088884934966259 := txSum tx102 tx075 (by decide +kernel)
private theorem tx104 : txBound 12 1089572935039987 := txStep 28 tx103 tx103 tx103 tx103 (by decide +kernel)
private theorem tx105 : txBound 13 1090706810600435 := txStep 29 tx094 tx094 tx094 tx104 (by decide +kernel)
private theorem tx106 : txBound 2 344674337312 := txStep 20 tx025 tx025 tx025 tx025 (by decide +kernel)
private theorem tx107 : txBound 2 2542622868256 := txStep 9 tx030 tx030 tx030 tx030 (by decide +kernel)
private theorem tx108 : txBound 3 2543697724192 := txStep 17 tx106 tx107 tx107 tx106 (by decide +kernel)
private theorem tx109 : txBound 2 2272039993888 := txStep 16 tx030 tx025 tx030 tx030 (by decide +kernel)
private theorem tx110 : txBound 3 565496871322147 := txStep 0 tx109 tx109 tx109 tx109 (by decide +kernel)
private theorem tx111 : txBound 4 565497946112803 := txStep 1 tx108 tx108 tx110 tx108 (by decide +kernel)
private theorem tx112 : txBound 1 2200097193984 := txStep 17 txZero txZero txZero txZero (by decide +kernel)
private theorem tx113 : txBound 1 73014640640 := txStep 16 txZero txZero txZero txZero (by decide +kernel)
private theorem tx114 : txBound 2 2273111638019 := txStep 1 tx112 tx112 tx113 tx112 (by decide +kernel)
private theorem tx115 : txBound 2 74089431043 := txStep 1 tx113 tx113 tx113 tx018 (by decide +kernel)
private theorem tx116 : txBound 3 72641858961411 := txStep 21 tx114 tx114 tx115 tx114 (by decide +kernel)
private theorem tx117 : txBound 2 72568844517378 := txStep 17 tx012 tx018 tx012 tx018 (by decide +kernel)
private theorem tx118 : txBound 2 72843722424320 := txStep 17 tx012 tx012 tx012 tx014 (by decide +kernel)
private theorem tx119 : txBound 3 635793675845635 := txStep 0 tx117 tx118 tx117 tx117 (by decide +kernel)
private theorem tx120 : txBound 4 635866690290435 := txStep 9 tx116 tx116 tx119 tx116 (by decide +kernel)
private theorem tx121 : txBound 5 635901050028851 := txStep 4 tx111 tx120 tx111 tx111 (by decide +kernel)
private theorem tx122 : txBound 11 1090139002500083 := txSum tx121 tx093 (by decide +kernel)
private theorem tx123 : txBound 2 299067221745792 := txStep 44 tx056 tx056 tx056 tx056 (by decide +kernel)
private theorem tx124 : txBound 3 312261361328256 := txStep 14 tx123 tx123 tx123 tx123 (by decide +kernel)
private theorem tx125 : txBound 1 8796126601216 := txStep 43 txZero txZero txZero txZero (by decide +kernel)
private theorem tx126 : txBound 2 307863306133632 := txStep 25 tx049 tx125 tx049 tx049 (by decide +kernel)
private theorem tx127 : txBound 3 308962821988484 := txStep 40 tx126 tx126 tx126 tx126 (by decide +kernel)
private theorem tx128 : txBound 4 313498316103812 := txStep 22 tx124 tx127 tx127 tx124 (by decide +kernel)
private theorem tx129 : txBound 2 431008604250112 := txStep 23 tx125 tx125 tx125 tx125 (by decide +kernel)
private theorem tx130 : txBound 1 1099515854852 := txStep 40 txZero txZero txZero txZero (by decide +kernel)
private theorem tx131 : txBound 2 291370635919364 := txStep 25 tx130 tx130 tx130 tx130 (by decide +kernel)
private theorem tx132 : txBound 3 432108132687876 := txStep 15 tx129 tx131 tx129 tx131 (by decide +kernel)
private theorem tx133 : txBound 4 436508326682820 := txStep 6 tx132 tx132 tx132 tx132 (by decide +kernel)
private theorem tx134 : txBound 2 282574534770692 := txStep 40 tx056 tx056 tx056 tx056 (by decide +kernel)
private theorem tx135 : txBound 3 432108116172804 := txStep 15 tx129 tx134 tx129 tx134 (by decide +kernel)
private theorem tx136 : txBound 4 436508310167748 := txStep 6 tx135 tx135 tx135 tx135 (by decide +kernel)
private theorem tx137 : txBound 5 454237951942852 := txStep 31 tx128 tx128 tx133 tx136 (by decide +kernel)
private theorem tx138 : txBound 3 448600803434624 := txStep 47 tx126 tx126 tx126 tx126 (by decide +kernel)
private theorem tx139 : txBound 4 449837758210180 := txStep 22 tx138 tx127 tx138 tx138 (by decide +kernel)
private theorem tx140 : txBound 2 141974452076548 := txStep 22 tx064 tx130 tx064 tx064 (by decide +kernel)
private theorem tx141 : txBound 3 432245572141060 := txStep 25 tx140 tx140 tx140 tx140 (by decide +kernel)
private theorem tx142 : txBound 4 436645766136004 := txStep 6 tx141 tx141 tx141 tx141 (by decide +kernel)
private theorem tx143 : txBound 5 454237952204996 := txStep 42 tx139 tx139 tx142 tx133 (by decide +kernel)
private theorem tx144 : txBound 2 423311989833732 := txStep 23 tx130 tx064 tx130 tx064 (by decide +kernel)
private theorem tx145 : txBound 3 432108116434948 := txStep 43 tx144 tx144 tx144 tx144 (by decide +kernel)
private theorem tx146 : txBound 4 432110280958020 := txStep 31 tx145 tx145 tx145 tx145 (by decide +kernel)
private theorem tx147 : txBound 2 290273268334656 := txStep 18 tx048 tx048 tx048 tx055 (by decide +kernel)
private theorem tx148 : txBound 3 431010765111360 := txStep 47 tx057 tx057 tx057 tx147 (by decide +kernel)
private theorem tx149 : txBound 3 291372784189508 := txStep 40 tx147 tx147 tx147 tx147 (by decide +kernel)
private theorem tx150 : txBound 4 432247719886916 := txStep 22 tx148 tx149 tx148 tx148 (by decide +kernel)
private theorem tx151 : txBound 2 422214655311872 := txStep 18 tx064 tx056 tx056 tx064 (by decide +kernel)
private theorem tx152 : txBound 2 282576640835588 := txStep 18 tx130 tx130 tx130 tx130 (by decide +kernel)
private theorem tx153 : txBound 3 423451610087428 := txStep 22 tx151 tx152 tx151 tx151 (by decide +kernel)
private theorem tx154 : txBound 1 1236963164160 := txStep 22 txZero txZero txZero txZero (by decide +kernel)
private theorem tx155 : txBound 2 141974452092928 := txStep 15 tx154 tx064 tx064 tx154 (by decide +kernel)
private theorem tx156 : txBound 1 422212477648896 := txStep 23 txZero txZero txZero txZero (by decide +kernel)
private theorem tx157 : txBound 2 423449428279296 := txStep 15 tx154 tx154 tx156 tx154 (by decide +kernel)
private theorem tx158 : txBound 3 423451576549376 := txStep 18 tx155 tx157 tx155 tx155 (by decide +kernel)
private theorem tx159 : txBound 4 432247703134212 := txStep 43 tx153 tx153 tx153 tx158 (by decide +kernel)
private theorem tx160 : txBound 5 449839905956036 := txStep 44 tx146 tx146 tx150 tx159 (by decide +kernel)
private theorem tx161 : txBound 2 285875188285504 := txStep 18 tx076 tx055 tx076 tx055 (by decide +kernel)
private theorem tx162 : txBound 3 303467374338240 := txStep 44 tx089 tx161 tx089 tx089 (by decide +kernel)
private theorem tx163 : txBound 2 13196320596160 := txStep 6 tx125 tx125 tx125 tx125 (by decide +kernel)
private theorem tx164 : txBound 2 285873065967680 := txStep 42 tx056 tx056 tx056 tx056 (by decide +kernel)
private theorem tx165 : txBound 3 294671306481856 := txStep 18 tx163 tx163 tx164 tx163 (by decide +kernel)
private theorem tx166 : txBound 2 30786342412416 := txStep 14 tx049 tx049 tx049 tx049 (by decide +kernel)
private theorem tx167 : txBound 2 8798291124288 := txStep 31 tx125 tx125 tx125 tx125 (by decide +kernel)
private theorem tx168 : txBound 3 30788523712704 := txStep 6 tx166 tx167 tx166 tx167 (by decide +kernel)
private theorem tx169 : txBound 4 312263509336256 := txStep 25 tx162 tx165 tx062 tx168 (by decide +kernel)
private theorem tx170 : txBound 2 294669167116352 := txStep 25 tx076 tx076 tx076 tx076 (by decide +kernel)
private theorem tx171 : txBound 3 294671314870336 := txStep 18 tx170 tx167 tx170 tx167 (by decide +kernel)
private theorem tx172 : txBound 4 295770830725188 := txStep 40 tx171 tx171 tx171 tx171 (by decide +kernel)
private theorem tx173 : txBound 5 313500464111812 := txStep 22 tx169 tx172 tx169 tx169 (by decide +kernel)
private theorem tx174 : txBound 6 454237952467140 := txStep 19 tx137 tx143 tx160 tx173 (by decide +kernel)
private theorem tx175 : txBound 11 1090139002495991 := txSum tx121 tx174 (by decide +kernel)
private theorem tx176 : txBound 12 1125323508806647 := txStep 45 tx122 tx122 tx175 tx122 (by decide +kernel)
private theorem tx177 : txBound 2 2268818768416 := txStep 17 tx025 tx030 tx030 tx025 (by decide +kernel)
private theorem tx178 : txBound 3 2273113735715 := txStep 1 tx109 tx109 tx109 tx177 (by decide +kernel)
private theorem tx179 : txBound 2 2273111638064 := txStep 5 tx112 tx112 tx112 tx113 (by decide +kernel)
private theorem tx180 : txBound 3 2547990594097 := txStep 38 tx179 tx179 tx179 tx179 (by decide +kernel)
private theorem tx181 : txBound 2 2272039993392 := txStep 5 tx113 tx030 tx030 tx113 (by decide +kernel)
private theorem tx182 : txBound 3 2546918949425 := txStep 38 tx181 tx181 tx181 tx181 (by decide +kernel)
private theorem tx183 : txBound 4 2547992691251 := txStep 20 tx178 tx180 tx182 tx178 (by decide +kernel)
private theorem tx184 : txBound 1 5368709123 := txStep 1 txZero txZero txZero txZero (by decide +kernel)
private theorem tx185 : txBound 2 563230203183107 := txStep 0 tx014 tx014 tx184 tx014 (by decide +kernel)
private theorem tx186 : txBound 3 565497945915443 := txStep 5 tx185 tx185 tx185 tx185 (by decide +kernel)
private theorem tx187 : txBound 2 563225908346883 := txStep 0 tx018 tx014 tx018 tx018 (by decide +kernel)
private theorem tx188 : txBound 3 565493651079219 := txStep 5 tx187 tx187 tx187 tx187 (by decide +kernel)
private theorem tx189 : txBound 3 565496871321651 := txStep 0 tx181 tx181 tx181 tx181 (by decide +kernel)
private theorem tx190 : txBound 3 563298922856451 := txStep 16 tx187 tx185 tx187 tx187 (by decide +kernel)
private theorem tx191 : txBound 4 565497946112051 := txStep 17 tx186 tx188 tx189 tx190 (by decide +kernel)
private theorem tx192 : txBound 5 565515125982003 := txStep 8 tx183 tx191 tx183 tx183 (by decide +kernel)
private theorem tx193 : txBound 11 1019753078453235 := txSum tx192 tx093 (by decide +kernel)
private theorem tx194 : txBound 2 423312018948096 := txStep 15 tx056 tx056 tx056 tx056 (by decide +kernel)
private theorem tx195 : txBound 3 427710065983552 := txStep 47 tx164 tx164 tx194 tx077 (by decide +kernel)
private theorem tx196 : txBound 4 428260090237120 := txStep 39 tx195 tx195 tx195 tx195 (by decide +kernel)
private theorem tx197 : txBound 3 448602934390784 := txStep 13 tx151 tx151 tx151 tx151 (by decide +kernel)
private theorem tx198 : txBound 3 422764679565440 := txStep 39 tx151 tx151 tx151 tx151 (by decide +kernel)
private theorem tx199 : txBound 4 449152958640320 := txStep 7 tx197 tx198 tx197 tx198 (by decide +kernel)
private theorem tx200 : txBound 5 454650516795584 := txStep 43 tx196 tx196 tx199 tx091 (by decide +kernel)
private theorem tx201 : txBound 2 146235055456320 := txStep 15 tx076 tx064 tx064 tx076 (by decide +kernel)
private theorem tx202 : txBound 3 146785079709888 := txStep 39 tx201 tx201 tx201 tx201 (by decide +kernel)
private theorem tx203 : txBound 3 163827258286272 := txStep 44 tx201 tx201 tx201 tx201 (by decide +kernel)
private theorem tx204 : txBound 4 173173375561920 := txStep 13 tx202 tx203 tx203 tx202 (by decide +kernel)
private theorem tx205 : txBound 1 550024253568 := txStep 39 txZero txZero txZero txZero (by decide +kernel)
private theorem tx206 : txBound 2 26938320105600 := txStep 13 tx205 tx049 tx049 tx205 (by decide +kernel)
private theorem tx207 : txBound 3 308415445086336 := txStep 18 tx206 tx206 tx206 tx206 (by decide +kernel)
private theorem tx208 : txBound 4 450252445118592 := txStep 15 tx207 tx207 tx207 tx207 (by decide +kernel)
private theorem tx209 : txBound 5 454650500018368 := txStep 31 tx204 tx208 tx204 tx091 (by decide +kernel)
private theorem tx210 : txBound 4 445302268813504 := txStep 44 tx195 tx195 tx195 tx195 (by decide +kernel)
private theorem tx211 : txBound 5 454648386089152 := txStep 13 tx196 tx210 tx196 tx196 (by decide +kernel)
private theorem tx212 : txBound 3 432110276231232 := txStep 15 tx057 tx057 tx057 tx057 (by decide +kernel)
private theorem tx213 : txBound 4 436508323274816 := txStep 47 tx171 tx171 tx212 tx078 (by decide +kernel)
private theorem tx214 : txBound 5 437058347528384 := txStep 39 tx213 tx213 tx213 tx213 (by decide +kernel)
private theorem tx215 : txBound 6 454650533572800 := txStep 24 tx200 tx209 tx211 tx214 (by decide +kernel)
private theorem tx216 : txBound 11 1020165659554803 := txSum tx192 tx215 (by decide +kernel)
private theorem tx217 : txBound 12 1020303639573491 := txStep 28 tx193 tx193 tx216 tx193 (by decide +kernel)
private theorem tx218 : txBound 13 1125891249796087 := txStep 29 tx176 tx176 tx176 tx217 (by decide +kernel)
private theorem tx219 : txBound 14 1125899906841591 := txStep 27 tx105 tx218 tx105 tx105 (by decide +kernel)
private theorem tx220 : txBound 11 1090551583601651 := txSum tx121 tx215 (by decide +kernel)
private theorem tx221 : txBound 12 1090689026750451 := txStep 37 tx220 tx122 tx220 tx122 (by decide +kernel)
private theorem tx222 : txBound 6 72934520719155 := txStep 34 tx046 tx046 tx046 tx046 (by decide +kernel)
private theorem tx223 : txBound 12 527172473190387 := txSum tx222 tx093 (by decide +kernel)
private theorem tx224 : txBound 13 1090706810599411 := txStep 29 tx221 tx223 tx221 tx217 (by decide +kernel)
private theorem tx225 : txBound 14 1125899906840567 := txStep 27 tx224 tx218 tx218 tx224 (by decide +kernel)
private theorem tx226 : txBound 12 1090551650712563 := txSum tx047 tx215 (by decide +kernel)
private theorem tx227 : txBound 13 1090689630731251 := txStep 28 tx094 tx094 tx226 tx094 (by decide +kernel)
private theorem tx228 : txBound 2 26390476906624 := txStep 24 tx125 tx049 tx049 tx125 (by decide +kernel)
private theorem tx229 : txBound 3 27489992761476 := txStep 40 tx228 tx228 tx228 tx228 (by decide +kernel)
private theorem tx230 : txBound 3 167127974207616 := txStep 47 tx228 tx228 tx228 tx228 (by decide +kernel)
private theorem tx231 : txBound 4 449702466740356 := txStep 23 tx229 tx230 tx229 tx230 (by decide +kernel)
private theorem tx232 : txBound 3 440904192663684 := txStep 44 tx144 tx144 tx144 tx144 (by decide +kernel)
private theorem tx233 : txBound 3 440906373693444 := txStep 24 tx144 tx144 tx144 tx144 (by decide +kernel)
private theorem tx234 : txBound 4 445304420212932 := txStep 6 tx232 tx233 tx232 tx232 (by decide +kernel)
private theorem tx235 : txBound 5 454100513251524 := txStep 42 tx231 tx231 tx234 tx133 (by decide +kernel)
private theorem tx236 : txBound 2 18144139935936 := txStep 7 tx051 tx051 tx051 tx055 (by decide +kernel)
private theorem tx237 : txBound 2 18144106389696 := txStep 7 tx055 tx049 tx049 tx055 (by decide +kernel)
private theorem tx238 : txBound 3 26940232982720 := txStep 43 tx236 tx236 tx236 tx237 (by decide +kernel)
private theorem tx239 : txBound 4 28039748837572 := txStep 40 tx238 tx238 tx238 tx238 (by decide +kernel)
private theorem tx240 : txBound 2 423311989325828 := txStep 15 tx156 tx130 tx156 tx130 (by decide +kernel)
private theorem tx241 : txBound 3 423314153848900 := txStep 31 tx240 tx240 tx240 tx240 (by decide +kernel)
private theorem tx242 : txBound 3 440904192155780 := txStep 44 tx240 tx240 tx240 tx240 (by decide +kernel)
private theorem tx243 : txBound 4 441456095715524 := txStep 7 tx241 tx242 tx242 tx241 (by decide +kernel)
private theorem tx244 : txBound 5 454650268803268 := txStep 48 tx239 tx133 tx239 tx243 (by decide +kernel)
private theorem tx245 : txBound 2 426610558500864 := txStep 19 tx056 tx156 tx056 tx056 (by decide +kernel)
private theorem tx246 : txBound 3 427710070161412 := txStep 40 tx068 tx068 tx245 tx068 (by decide +kernel)
private theorem tx247 : txBound 3 427710036361284 := txStep 42 tx144 tx144 tx144 tx240 (by decide +kernel)
private theorem tx248 : txBound 4 436506163208260 := txStep 43 tx195 tx195 tx246 tx247 (by decide +kernel)
private theorem tx249 : txBound 4 445302272991364 := txStep 44 tx246 tx246 tx246 tx246 (by decide +kernel)
private theorem tx250 : txBound 5 454648121843908 := txStep 7 tx248 tx249 tx210 tx248 (by decide +kernel)
private theorem tx251 : txBound 3 171526012559488 := txStep 19 tx228 tx228 tx228 tx228 (by decide +kernel)
private theorem tx252 : txBound 2 153931662254080 := txStep 19 tx125 tx125 tx125 tx125 (by decide +kernel)
private theorem tx253 : txBound 2 21992430911552 := txStep 24 tx076 tx076 tx076 tx076 (by decide +kernel)
private theorem tx254 : txBound 3 171526012559424 := txStep 31 tx252 tx252 tx253 tx252 (by decide +kernel)
private theorem tx255 : txBound 3 172073604112576 := txStep 7 tx252 tx252 tx252 tx252 (by decide +kernel)
private theorem tx256 : txBound 4 172075768373440 := txStep 6 tx251 tx254 tx255 tx238 (by decide +kernel)
private theorem tx257 : txBound 5 173175284228292 := txStep 40 tx256 tx256 tx256 tx256 (by decide +kernel)
private theorem tx258 : txBound 6 454650269327556 := txStep 18 tx235 tx244 tx250 tx257 (by decide +kernel)
private theorem tx259 : txBound 11 1090551319356407 := txSum tx121 tx258 (by decide +kernel)
private theorem tx260 : txBound 12 1125736094102519 := txStep 45 tx220 tx220 tx259 tx220 (by decide +kernel)
private theorem tx261 : txBound 13 1125874069927927 := txStep 28 tx176 tx221 tx260 tx176 (by decide +kernel)
private theorem tx262 : txBound 14 1125882726973431 := txStep 27 tx227 tx261 tx227 tx227 (by decide +kernel)
private theorem tx263 : txBound 1 17716741376 := txStep 34 txZero txZero txZero txZero (by decide +kernel)
private theorem tx264 : txBound 1 562949953423617 := txStep 49 txZero txZero txZero txZero (by decide +kernel)
private theorem tx265 : txBound 2 562976260099329 := txStep 11 tx263 tx264 tx263 tx263 (by decide +kernel)
private theorem tx266 : txBound 3 633345073483025 := txStep 46 tx265 tx265 tx265 tx265 (by decide +kernel)
private theorem tx267 : txBound 4 633413793025841 := txStep 36 tx266 tx266 tx266 tx266 (by decide +kernel)
private theorem tx268 : txBound 1 562958543358976 := txStep 11 txZero txZero txZero txZero (by decide +kernel)
private theorem tx269 : txBound 2 562976260099840 := txStep 8 tx268 tx268 tx268 tx263 (by decide +kernel)
private theorem tx270 : txBound 3 633345073483536 := txStep 46 tx269 tx269 tx269 tx269 (by decide +kernel)
private theorem tx271 : txBound 4 633350442192659 := txStep 1 tx270 tx270 tx270 tx270 (by decide +kernel)
private theorem tx272 : txBound 3 565244002832176 := txStep 5 tx269 tx269 tx269 tx269 (by decide +kernel)
private theorem tx273 : txBound 4 565249371541299 := txStep 1 tx272 tx272 tx272 tx272 (by decide +kernel)
private theorem tx274 : txBound 5 635618184990515 := txStep 32 tx267 tx267 tx271 tx273 (by decide +kernel)
private theorem tx275 : txBound 3 562980622241538 := txStep 32 tx269 tx269 tx269 tx269 (by decide +kernel)
private theorem tx276 : txBound 4 563256577036034 := txStep 20 tx275 tx275 tx275 tx275 (by decide +kernel)
private theorem tx277 : txBound 5 565524319768370 := txStep 5 tx276 tx276 tx276 tx276 (by decide +kernel)
private theorem tx278 : txBound 3 562980622241027 := txStep 32 tx265 tx265 tx265 tx265 (by decide +kernel)
private theorem tx279 : txBound 4 563256577035523 := txStep 20 tx278 tx278 tx278 tx278 (by decide +kernel)
private theorem tx280 : txBound 5 565524319767859 := txStep 5 tx279 tx279 tx279 tx279 (by decide +kernel)
private theorem tx281 : txBound 6 635893063946035 := txStep 38 tx274 tx277 tx280 tx274 (by decide +kernel)
private theorem tx282 : txBound 3 563251139055361 := txStep 38 tx269 tx269 tx265 tx269 (by decide +kernel)
private theorem tx283 : txBound 3 562977335021314 := txStep 30 tx269 tx269 tx269 tx269 (by decide +kernel)
private theorem tx284 : txBound 4 563256507895555 := txStep 1 tx282 tx283 tx282 tx283 (by decide +kernel)
private theorem tx285 : txBound 5 633625321279251 := txStep 46 tx284 tx284 tx284 tx284 (by decide +kernel)
private theorem tx286 : txBound 3 562981628808963 := txStep 1 tx269 tx269 tx269 tx269 (by decide +kernel)
private theorem tx287 : txBound 3 563252214894336 := txStep 20 tx269 tx269 tx269 tx269 (by decide +kernel)
private theorem tx288 : txBound 3 563252214893825 := txStep 20 tx265 tx265 tx265 tx265 (by decide +kernel)
private theorem tx289 : txBound 4 563256509861635 := txStep 38 tx286 tx287 tx288 tx286 (by decide +kernel)
private theorem tx290 : txBound 5 565524252593971 := txStep 5 tx289 tx289 tx289 tx289 (by decide +kernel)
private theorem tx291 : txBound 5 565524250627891 := txStep 5 tx284 tx284 tx284 tx284 (by decide +kernel)
private theorem tx292 : txBound 6 635893064011571 := txStep 41 tx285 tx285 tx290 tx291 (by decide +kernel)
private theorem tx293 : txBound 4 633619952439057 := txStep 46 tx282 tx282 tx282 tx282 (by decide +kernel)
private theorem tx294 : txBound 5 633692967079697 := txStep 16 tx293 tx293 tx293 tx293 (by decide +kernel)
private theorem tx295 : txBound 4 565450164539169 := txStep 41 tx282 tx282 tx282 tx282 (by decide +kernel)
private theorem tx296 : txBound 5 565454526680867 := txStep 32 tx295 tx295 tx295 tx295 (by decide +kernel)
private theorem tx297 : txBound 6 635891990335283 := txStep 5 tx294 tx296 tx296 tx294 (by decide +kernel)
private theorem tx298 : txBound 4 563324153696001 := txStep 16 tx282 tx282 tx282 tx282 (by decide +kernel)
private theorem tx299 : txBound 2 74156539906 := txStep 16 tx018 tx001 tx018 tx018 (by decide +kernel)
private theorem tx300 : txBound 3 563032699898882 := txStep 11 tx299 tx299 tx299 tx299 (by decide +kernel)
private theorem tx301 : txBound 3 91873281282 := txStep 34 tx299 tx299 tx299 tx299 (by decide +kernel)
private theorem tx302 : txBound 4 563050416639746 := txStep 8 tx300 tx300 tx300 tx301 (by decide +kernel)
private theorem tx303 : txBound 3 563044979642145 := txStep 36 tx265 tx265 tx265 tx265 (by decide +kernel)
private theorem tx304 : txBound 4 563046054563619 := txStep 30 tx303 tx303 tx303 tx303 (by decide +kernel)
private theorem tx305 : txBound 5 563325294546723 := txStep 1 tx298 tx302 tx298 tx304 (by decide +kernel)
private theorem tx306 : txBound 3 563049274740480 := txStep 16 tx269 tx269 tx269 tx269 (by decide +kernel)
private theorem tx307 : txBound 4 563050348482339 := txStep 1 tx303 tx306 tx303 tx303 (by decide +kernel)
private theorem tx308 : txBound 4 563325229534976 := txStep 16 tx287 tx287 tx287 tx287 (by decide +kernel)
private theorem tx309 : txBound 4 563325229534465 := txStep 16 tx288 tx288 tx288 tx288 (by decide +kernel)
private theorem tx310 : txBound 5 563325229535011 := txStep 38 tx307 tx308 tx309 tx307 (by decide +kernel)
private theorem tx311 : txBound 6 633694040821555 := txStep 46 tx305 tx305 tx305 tx310 (by decide +kernel)
private theorem tx312 : txBound 7 635893064077107 := txStep 17 tx281 tx292 tx297 tx311 (by decide +kernel)
private theorem tx313 : txBound 12 1088894061772787 := txSum tx312 tx075 (by decide +kernel)
private theorem tx314 : txBound 13 1090577957388275 := txStep 29 tx226 tx313 tx226 tx313 (by decide +kernel)
private theorem tx315 : txBound 3 2286535509792 := txStep 34 tx177 tx177 tx177 tx177 (by decide +kernel)
private theorem tx316 : txBound 3 565218772192033 := txStep 49 tx177 tx177 tx177 tx177 (by decide +kernel)
private theorem tx317 : txBound 4 565245078867745 := txStep 11 tx315 tx316 tx316 tx315 (by decide +kernel)
private theorem tx318 : txBound 3 565175285583648 := txStep 41 tx269 tx269 tx269 tx269 (by decide +kernel)
private theorem tx319 : txBound 4 565180654292771 := txStep 1 tx318 tx318 tx318 tx318 (by decide +kernel)
private theorem tx320 : txBound 5 565249373835059 := txStep 16 tx273 tx273 tx317 tx319 (by decide +kernel)
private theorem tx321 : txBound 3 2547992690736 := txStep 20 tx179 tx179 tx181 tx179 (by decide +kernel)
private theorem tx322 : txBound 4 565506536049712 := txStep 11 tx321 tx321 tx321 tx321 (by decide +kernel)
private theorem tx323 : txBound 4 2565709432112 := txStep 34 tx321 tx321 tx321 tx321 (by decide +kernel)
private theorem tx324 : txBound 5 565524252790576 := txStep 8 tx322 tx322 tx322 tx323 (by decide +kernel)
private theorem tx325 : txBound 4 565497946114353 := txStep 49 tx321 tx321 tx321 tx321 (by decide +kernel)
private theorem tx326 : txBound 5 565524252790065 := txStep 11 tx323 tx325 tx323 tx323 (by decide +kernel)
private theorem tx327 : txBound 6 565524252790579 := txStep 38 tx320 tx324 tx326 tx320 (by decide +kernel)
private theorem tx328 : txBound 11 1018525250486259 := txSum tx327 tx075 (by decide +kernel)
private theorem tx329 : txBound 12 1125762132344823 := txStep 45 tx259 tx328 tx259 tx259 (by decide +kernel)
private theorem tx330 : txBound 11 1019624766042103 := txSum tx327 tx235 (by decide +kernel)
private theorem tx331 : txBound 12 1055359296864247 := txStep 45 tx216 tx216 tx330 tx216 (by decide +kernel)
private theorem tx332 : txBound 13 1125762400780279 := txStep 29 tx260 tx329 tx260 tx331 (by decide +kernel)
private theorem tx333 : txBound 12 1125753072647159 := txStep 45 tx103 tx103 tx259 tx103 (by decide +kernel)
private theorem tx334 : txBound 12 1090534470843379 := txSum tx102 tx215 (by decide +kernel)
private theorem tx335 : txBound 13 1125753877953527 := txStep 29 tx226 tx333 tx226 tx334 (by decide +kernel)
private theorem tx336 : txBound 14 1125762467889143 := txStep 27 tx314 tx332 tx335 tx314 (by decide +kernel)
private theorem tx337 : txBound 15 1125899906842615 := txStep 10 tx219 tx225 tx262 tx336 (by decide +kernel)
private theorem tx338 : txBound 6 635909774183227 := txStep 33 tx121 tx121 tx121 tx121 (by decide +kernel)
private theorem tx339 : txBound 12 1090147726654459 := txSum tx338 tx093 (by decide +kernel)
private theorem tx340 : txBound 6 565523850136379 := txStep 33 tx192 tx192 tx192 tx192 (by decide +kernel)
private theorem tx341 : txBound 11 1018524847832059 := txSum tx340 tx075 (by decide +kernel)
private theorem tx342 : txBound 12 1019212847905787 := txStep 28 tx341 tx341 tx341 tx341 (by decide +kernel)
private theorem tx343 : txBound 13 1090715467643899 := txStep 29 tx339 tx339 tx339 tx342 (by decide +kernel)
private theorem tx344 : txBound 14 1125899906841595 := txStep 27 tx105 tx343 tx105 tx343 (by decide +kernel)
private theorem tx345 : txBound 2 2473904439841 := txStep 38 tx030 tx030 tx030 tx030 (by decide +kernel)
private theorem tx346 : txBound 2 72573139288067 := txStep 1 tx012 tx012 tx012 tx012 (by decide +kernel)
private theorem tx347 : txBound 2 2204394192931 := txStep 1 tx030 tx030 tx030 tx030 (by decide +kernel)
private theorem tx348 : txBound 3 72848017326627 := txStep 30 tx345 tx345 tx346 tx347 (by decide +kernel)
private theorem tx349 : txBound 2 72640785219584 := txStep 16 tx012 tx012 tx012 tx012 (by decide +kernel)
private theorem tx350 : txBound 3 72915663127073 := txStep 36 tx345 tx042 tx349 tx345 (by decide +kernel)
private theorem tx351 : txBound 4 72916736868899 := txStep 17 tx027 tx348 tx350 tx044 (by decide +kernel)
private theorem tx352 : txBound 5 72951633478203 := txStep 35 tx351 tx351 tx351 tx351 (by decide +kernel)
private theorem tx353 : txBound 1 2267742732336 := txStep 5 txZero txZero txZero txZero (by decide +kernel)
private theorem tx354 : txBound 2 72670849794096 := txStep 4 tx012 tx012 tx012 tx353 (by decide +kernel)
private theorem tx355 : txBound 3 72676218503219 := txStep 1 tx354 tx354 tx354 tx354 (by decide +kernel)
private theorem tx356 : txBound 2 72602130448432 := txStep 4 tx030 tx012 tx030 tx030 (by decide +kernel)
private theorem tx357 : txBound 3 72607499157555 := txStep 1 tx356 tx356 tx356 tx356 (by decide +kernel)
private theorem tx358 : txBound 3 72675144958000 := txStep 16 tx356 tx354 tx356 tx356 (by decide +kernel)
private theorem tx359 : txBound 3 70477193347123 := txStep 4 tx115 tx115 tx115 tx115 (by decide +kernel)
private theorem tx360 : txBound 4 72676218699827 := txStep 17 tx355 tx357 tx358 tx359 (by decide +kernel)
private theorem tx361 : txBound 5 72693935441203 := txStep 34 tx360 tx360 tx360 tx360 (by decide +kernel)
private theorem tx362 : txBound 6 635918766769979 := txStep 8 tx352 tx361 tx352 tx352 (by decide +kernel)
private theorem tx363 : txBound 12 1090156719241211 := txSum tx362 tx093 (by decide +kernel)
private theorem tx364 : txBound 13 1090706743490555 := txStep 29 tx221 tx363 tx221 tx217 (by decide +kernel)
private theorem tx365 : txBound 14 1125899906840571 := txStep 27 tx364 tx364 tx364 tx364 (by decide +kernel)
private theorem tx366 : txBound 12 1090560307756027 := txSum tx338 tx215 (by decide +kernel)
private theorem tx367 : txBound 13 1090698287774715 := txStep 28 tx339 tx339 tx366 tx339 (by decide +kernel)
private theorem tx368 : txBound 14 1125882726972411 := txStep 27 tx227 tx367 tx227 tx367 (by decide +kernel)
private theorem tx369 : txBound 6 635910176837179 := txStep 11 tx352 tx352 tx352 tx352 (by decide +kernel)
private theorem tx370 : txBound 6 72702659595579 := txStep 33 tx361 tx361 tx361 tx361 (by decide +kernel)
private theorem tx371 : txBound 7 635927490924347 := txStep 8 tx369 tx370 tx369 tx370 (by decide +kernel)
private theorem tx372 : txBound 12 1088928488620027 := txSum tx371 tx075 (by decide +kernel)
private theorem tx373 : txBound 12 1020174383709179 := txSum tx340 tx215 (by decide +kernel)
private theorem tx374 : txBound 13 1090578024497147 := txStep 29 tx366 tx372 tx366 tx373 (by decide +kernel)
private theorem tx375 : txBound 3 565493650096675 := txStep 0 tx177 tx177 tx177 tx177 (by decide +kernel)
private theorem tx376 : txBound 2 563293550871075 := txStep 0 tx025 tx025 tx025 tx025 (by decide +kernel)
private theorem tx377 : txBound 2 2474976150017 := txStep 17 tx041 tx041 tx041 tx041 (by decide +kernel)
private theorem tx378 : txBound 3 565493649048099 := txStep 30 tx376 tx377 tx376 tx376 (by decide +kernel)
private theorem tx379 : txBound 3 635861321450019 := txStep 0 tx026 tx026 tx026 tx026 (by decide +kernel)
private theorem tx380 : txBound 2 72568844451874 := txStep 21 tx018 tx030 tx018 tx030 (by decide +kernel)
private theorem tx381 : txBound 3 72637563994658 := txStep 36 tx117 tx117 tx117 tx380 (by decide +kernel)
private theorem tx382 : txBound 4 635862395322915 := txStep 20 tx375 tx378 tx379 tx381 (by decide +kernel)
private theorem tx383 : txBound 2 280247796227 := txStep 1 tx041 tx018 tx041 tx018 (by decide +kernel)
private theorem tx384 : txBound 2 280249762307 := txStep 1 tx014 tx014 tx041 tx014 (by decide +kernel)
private theorem tx385 : txBound 3 2479273148963 := txStep 41 tx383 tx383 tx384 tx383 (by decide +kernel)
private theorem tx386 : txBound 3 563298922725923 := txStep 36 tx185 tx185 tx185 tx185 (by decide +kernel)
private theorem tx387 : txBound 4 565497946112547 := txStep 16 tx385 tx386 tx375 tx385 (by decide +kernel)
private theorem tx388 : txBound 5 635866891616803 := txStep 26 tx351 tx351 tx382 tx387 (by decide +kernel)
private theorem tx389 : txBound 6 635901788226107 := txStep 35 tx388 tx388 tx388 tx388 (by decide +kernel)
private theorem tx390 : txBound 3 633629012262963 := txStep 4 tx187 tx187 tx187 tx187 (by decide +kernel)
private theorem tx391 : txBound 4 635896755060787 := txStep 5 tx119 tx119 tx119 tx390 (by decide +kernel)
private theorem tx392 : txBound 5 635901251354675 := txStep 26 tx191 tx191 tx391 tx191 (by decide +kernel)
private theorem tx393 : txBound 6 635918968096051 := txStep 34 tx392 tx392 tx392 tx392 (by decide +kernel)
private theorem tx394 : txBound 7 635918968096571 := txStep 8 tx389 tx393 tx389 tx222 (by decide +kernel)
private theorem tx395 : txBound 12 1088919965792251 := txSum tx394 tx075 (by decide +kernel)
private theorem tx396 : txBound 13 1090569501671419 := txStep 29 tx226 tx395 tx226 tx334 (by decide +kernel)
private theorem tx397 : txBound 14 1125762463694843 := txStep 27 tx314 tx374 tx396 tx374 (by decide +kernel)
private theorem tx398 : txBound 15 1125899906842619 := txStep 10 tx344 tx365 tx368 tx397 (by decide +kernel)
private theorem tx399 : txBound 2 21990249881792 := txStep 42 tx049 tx049 tx049 tx049 (by decide +kernel)
private theorem tx400 : txBound 3 444202727530688 := txStep 23 tx399 tx399 tx399 tx399 (by decide +kernel)
private theorem tx401 : txBound 2 149533623902208 := txStep 43 tx064 tx064 tx064 tx064 (by decide +kernel)
private theorem tx402 : txBound 3 153933817897152 := txStep 6 tx401 tx401 tx401 tx401 (by decide +kernel)
private theorem tx403 : txBound 4 453001001623744 := txStep 25 tx400 tx402 tx400 tx230 (by decide +kernel)
private theorem tx404 : txBound 4 453001001361600 := txStep 23 tx168 tx168 tx168 tx168 (by decide +kernel)
private theorem tx405 : txBound 4 452998850207872 := txStep 19 tx124 tx138 tx138 tx124 (by decide +kernel)
private theorem tx406 : txBound 3 149535788425280 := txStep 31 tx401 tx401 tx401 tx401 (by decide +kernel)
private theorem tx407 : txBound 4 171526020980928 := txStep 6 tx067 tx406 tx067 tx230 (by decide +kernel)
private theorem tx408 : txBound 5 453001001885888 := txStep 18 tx403 tx404 tx405 tx407 (by decide +kernel)
private theorem tx409 : txBound 11 1088902119025651 := txSum tx047 tx408 (by decide +kernel)
private theorem tx410 : txBound 12 1124103805205495 := txStep 45 tx103 tx103 tx409 tx103 (by decide +kernel)
private theorem tx411 : txBound 13 1125340755786751 := txStep 2 tx094 tx094 tx410 tx094 (by decide +kernel)
private theorem tx412 : txBound 13 1125856818756607 := txStep 2 tx104 tx104 tx104 tx104 (by decide +kernel)
private theorem tx413 : txBound 14 1125891316907007 := txStep 29 tx411 tx411 tx227 tx412 (by decide +kernel)
private theorem tx414 : txBound 2 70374315393026 := txStep 26 tx018 tx018 tx018 tx018 (by decide +kernel)
private theorem tx415 : txBound 3 72573340811266 := txStep 17 tx008 tx414 tx008 tx414 (by decide +kernel)
private theorem tx416 : txBound 2 2474978246688 := txStep 17 tx014 tx030 tx030 tx014 (by decide +kernel)
private theorem tx417 : txBound 2 2474978181154 := txStep 20 tx030 tx018 tx030 tx030 (by decide +kernel)
private theorem tx418 : txBound 3 2479340322850 := txStep 32 tx416 tx416 tx417 tx416 (by decide +kernel)
private theorem tx419 : txBound 4 72882578456626 := txStep 4 tx415 tx415 tx415 tx418 (by decide +kernel)
private theorem tx420 : txBound 5 635849711747890 := txStep 8 tx419 tx419 tx419 tx419 (by decide +kernel)
private theorem tx421 : txBound 3 70477260455986 := txStep 4 tx299 tx299 tx299 tx299 (by decide +kernel)
private theorem tx422 : txBound 4 72676420026418 := txStep 5 tx415 tx415 tx010 tx421 (by decide +kernel)
private theorem tx423 : txBound 5 635643553317682 := txStep 8 tx422 tx422 tx422 tx422 (by decide +kernel)
private theorem tx424 : txBound 6 635918431224627 := txStep 9 tx392 tx392 tx420 tx423 (by decide +kernel)
private theorem tx425 : txBound 10 1088919428641779 := txSum tx424 tx054 (by decide +kernel)
private theorem tx426 : txBound 10 948181940560883 := txSum tx424 tx169 (by decide +kernel)
private theorem tx427 : txBound 10 1088902047724531 := txSum tx121 tx075 (by decide +kernel)
private theorem tx428 : txBound 11 1124103801009143 := txStep 45 tx425 tx425 tx426 tx427 (by decide +kernel)
private theorem tx429 : txBound 12 1124241512593399 := txStep 37 tx428 tx428 tx428 tx428 (by decide +kernel)
private theorem tx430 : txBound 13 1125890780035071 := txStep 2 tx221 tx221 tx429 tx221 (by decide +kernel)
private theorem tx431 : txBound 13 1125341292656639 := txStep 2 tx363 tx176 tx395 tx363 (by decide +kernel)
private theorem tx432 : txBound 10 525935518136307 := txSum tx222 tx054 (by decide +kernel)
private theorem tx433 : txBound 10 385198030055411 := txSum tx222 tx169 (by decide +kernel)
private theorem tx434 : txBound 11 561120024721399 := txStep 45 tx432 tx432 tx433 tx432 (by decide +kernel)
private theorem tx435 : txBound 9 1018516123399155 := txSum tx192 tx054 (by decide +kernel)
private theorem tx436 : txBound 9 877778635318259 := txSum tx192 tx169 (by decide +kernel)
private theorem tx437 : txBound 10 1053700629984247 := txStep 45 tx435 tx435 tx436 tx435 (by decide +kernel)
private theorem tx438 : txBound 11 1053838341568503 := txStep 37 tx437 tx437 tx437 tx437 (by decide +kernel)
private theorem tx439 : txBound 12 1124757445539831 := txStep 28 tx434 tx438 tx434 tx434 (by decide +kernel)
private theorem tx440 : txBound 13 1125856957167615 := txStep 2 tx217 tx217 tx439 tx217 (by decide +kernel)
private theorem tx441 : txBound 14 1125891316905983 := txStep 29 tx430 tx431 tx261 tx440 (by decide +kernel)
private theorem tx442 : txBound 12 1124086625336311 := txStep 45 tx409 tx409 tx409 tx409 (by decide +kernel)
private theorem tx443 : txBound 13 1124774625410039 := txStep 28 tx442 tx442 tx442 tx442 (by decide +kernel)
private theorem tx444 : txBound 14 1125874137037823 := txStep 2 tx227 tx227 tx443 tx227 (by decide +kernel)
private theorem tx445 : txBound 13 1125753341082623 := txStep 2 tx226 tx226 tx410 tx226 (by decide +kernel)
private theorem tx446 : txBound 13 1125753609519103 := txStep 2 tx395 tx333 tx395 tx395 (by decide +kernel)
private theorem tx447 : txBound 13 1125736161213439 := txStep 2 tx226 tx226 tx442 tx226 (by decide +kernel)
private theorem tx448 : txBound 11 1088884939156467 := txSum tx102 tx408 (by decide +kernel)
private theorem tx449 : txBound 12 1124069445467127 := txStep 45 tx103 tx103 tx448 tx103 (by decide +kernel)
private theorem tx450 : txBound 13 1125718981344255 := txStep 2 tx334 tx334 tx449 tx334 (by decide +kernel)
private theorem tx451 : txBound 14 1125753877954559 := txStep 29 tx445 tx446 tx447 tx450 (by decide +kernel)
private theorem tx452 : txBound 15 1125891316908031 := txStep 10 tx413 tx441 tx444 tx451 (by decide +kernel)
private theorem tx453 : txBound 13 1055496735816703 := txStep 2 tx342 tx217 tx342 tx342 (by decide +kernel)
private theorem tx454 : txBound 12 1019761802607611 := txSum tx340 tx093 (by decide +kernel)
private theorem tx455 : txBound 13 1020312363727867 := txStep 28 tx454 tx373 tx373 tx454 (by decide +kernel)
private theorem tx456 : txBound 14 1125865547103231 := txStep 27 tx412 tx453 tx412 tx455 (by decide +kernel)
private theorem tx457 : txBound 11 525935518414835 := txSum tx222 tx075 (by decide +kernel)
private theorem tx458 : txBound 10 1018516123677683 := txSum tx192 tx075 (by decide +kernel)
private theorem tx459 : txBound 11 1018653835261939 := txStep 37 tx458 tx458 tx458 tx458 (by decide +kernel)
private theorem tx460 : txBound 12 1089572939233267 := txStep 28 tx457 tx459 tx457 tx457 (by decide +kernel)
private theorem tx461 : txBound 13 1125856822949887 := txStep 2 tx217 tx217 tx460 tx217 (by decide +kernel)
private theorem tx462 : txBound 10 1018516127867891 := txSum tx192 tx408 (by decide +kernel)
private theorem tx463 : txBound 11 1053700634178551 := txStep 45 tx458 tx458 tx462 tx458 (by decide +kernel)
private theorem tx464 : txBound 12 1054388634253303 := txStep 28 tx463 tx438 tx463 tx438 (by decide +kernel)
private theorem tx465 : txBound 13 1055488145881087 := txStep 2 tx217 tx217 tx464 tx217 (by decide +kernel)
private theorem tx466 : txBound 12 1020303102703603 := txStep 37 tx216 tx193 tx216 tx193 (by decide +kernel)
private theorem tx467 : txBound 12 527585054291955 := txSum tx222 tx215 (by decide +kernel)
private theorem tx468 : txBound 13 1090672450861043 := txStep 28 tx223 tx466 tx467 tx223 (by decide +kernel)
private theorem tx469 : txBound 14 1125865547102207 := txStep 27 tx461 tx465 tx440 tx468 (by decide +kernel)
private theorem tx470 : txBound 5 635875280227875 := txStep 11 tx351 tx351 tx351 tx351 (by decide +kernel)
private theorem tx471 : txBound 11 1090113232699107 := txSum tx470 tx093 (by decide +kernel)
private theorem tx472 : txBound 11 1090525813800675 := txSum tx470 tx215 (by decide +kernel)
private theorem tx473 : txBound 12 1090663793819363 := txStep 28 tx471 tx471 tx472 tx471 (by decide +kernel)
private theorem tx474 : txBound 6 635875347336755 := txStep 11 tx046 tx046 tx046 tx046 (by decide +kernel)
private theorem tx475 : txBound 11 1088876345032435 := txSum tx474 tx075 (by decide +kernel)
private theorem tx476 : txBound 12 1089564345106163 := txStep 28 tx475 tx475 tx475 tx475 (by decide +kernel)
private theorem tx477 : txBound 13 1125848233017087 := txStep 2 tx473 tx473 tx476 tx473 (by decide +kernel)
private theorem tx478 : txBound 10 1088876277923555 := txSum tx470 tx075 (by decide +kernel)
private theorem tx479 : txBound 10 1088876282113763 := txSum tx470 tx408 (by decide +kernel)
private theorem tx480 : txBound 11 1124060788424423 := txStep 45 tx478 tx478 tx479 tx478 (by decide +kernel)
private theorem tx481 : txBound 12 1124748788498151 := txStep 28 tx480 tx480 tx480 tx480 (by decide +kernel)
private theorem tx482 : txBound 13 1125848300125935 := txStep 2 tx473 tx473 tx481 tx473 (by decide +kernel)
private theorem tx483 : txBound 11 527154756449011 := txSum tx046 tx093 (by decide +kernel)
private theorem tx484 : txBound 11 527567337550579 := txSum tx046 tx215 (by decide +kernel)
private theorem tx485 : txBound 12 527705317569267 := txStep 28 tx483 tx483 tx484 tx483 (by decide +kernel)
private theorem tx486 : txBound 10 525917801673459 := txSum tx046 tx075 (by decide +kernel)
private theorem tx487 : txBound 10 525917805863667 := txSum tx046 tx408 (by decide +kernel)
private theorem tx488 : txBound 11 561102312174327 := txStep 45 tx486 tx486 tx487 tx486 (by decide +kernel)
private theorem tx489 : txBound 12 561790312248055 := txStep 28 tx488 tx488 tx488 tx488 (by decide +kernel)
private theorem tx490 : txBound 13 562889823875839 := txStep 2 tx485 tx485 tx489 tx485 (by decide +kernel)
private theorem tx491 : txBound 12 1090113299807987 := txSum tx474 tx093 (by decide +kernel)
private theorem tx492 : txBound 12 1090525880909555 := txSum tx474 tx215 (by decide +kernel)
private theorem tx493 : txBound 13 1090663860928243 := txStep 28 tx491 tx491 tx492 tx491 (by decide +kernel)
private theorem tx494 : txBound 14 1125848367234815 := txStep 27 tx477 tx482 tx490 tx493 (by decide +kernel)
private theorem tx495 : txBound 13 1125177945489407 := txStep 2 tx313 tx313 tx313 tx313 (by decide +kernel)
private theorem tx496 : txBound 11 1018524852022267 := txSum tx340 tx408 (by decide +kernel)
private theorem tx497 : txBound 12 1053709760987135 := txStep 45 tx341 tx341 tx496 tx328 (by decide +kernel)
private theorem tx498 : txBound 13 1055359296864255 := txStep 2 tx373 tx331 tx497 tx373 (by decide +kernel)
private theorem tx499 : txBound 13 1090543597649907 := txSum tx312 tx215 (by decide +kernel)
private theorem tx500 : txBound 14 1125728108150783 := txStep 27 tx495 tx498 tx450 tx499 (by decide +kernel)
private theorem tx501 : txBound 15 1125865547104255 := txStep 10 tx456 tx469 tx494 tx500 (by decide +kernel)
private theorem txFull : txBound 16 1125899906842623 := txStep 3 tx337 tx398 tx452 tx501 (by decide +kernel)

private theorem txClause : ∀ v : TxV,
    (v.val < 30 → 30 ≤ (txC v).val) ∧
    (30 ≤ v.val → (txA v).val < 30 ∧ (txB v).val < 30 ∧ (txC v).val < 30) := by
  decide +kernel

private theorem txLit {v w : TxV} (h : txG.Adj v w) : v.val < 30 ∨ w.val < 30 := by
  by_cases hl : v.val < 30
  · exact Or.inl hl
  right
  have u := (txClause v).2 (Nat.le_of_not_lt hl)
  change txAdj v w at h
  rcases h with rfl | rfl | rfl
  · exact u.1
  · exact u.2.1
  · exact u.2.2

private theorem txLower : 16 ≤ txG.indepDominationNumber := by
  let D := Finset.univ.filter (fun v : TxV => 30 ≤ v.val)
  have hD : ∀ v : TxV, v ∈ D ↔ 30 ≤ v.val := by simp [D]
  have ind : txG.IsIndepSet ↑D := by
    intro x hx y hy _ h
    rcases txLit h with h | h
    · exact Nat.not_lt_of_le ((hD x).mp hx) h
    · exact Nat.not_lt_of_le ((hD y).mp hy) h
  have dom : txG.IsDominating ↑D := by
    intro x
    by_cases h : 30 ≤ x.val
    · exact Or.inl ((hD x).mpr h)
    · exact Or.inr ⟨txC x, (hD _).mpr ((txClause x).1 (Nat.lt_of_not_ge h)),
        Or.inr (Or.inr rfl)⟩
  have hne : {n | ∃ d : Finset TxV, txG.IsNIndepDominatingSet n d}.Nonempty :=
    ⟨D.card, D, ind, dom, rfl⟩
  obtain ⟨d, hd⟩ := Nat.sInf_mem hne
  have low : 16 ≤ d.card := (txFull d hd.isDominating).trans
    (Finset.card_le_card (Finset.filter_subset _ d))
  exact low.trans_eq hd.card_eq

private def txL (i : Fin 15) : TxV := ⟨2*i.val, by omega⟩
private def txR (i : Fin 15) : TxV := ⟨2*i.val+1, by omega⟩
private def txE (i : Fin 15) := s(txL i, txR i)
private def txMatch := Finset.univ.image txE

private theorem txEdges : ∀ i : Fin 15, txAdj (txL i) (txR i) := by
  unfold txAdj
  decide +kernel

private theorem txMatching : txG.IsEdgeMatching txMatch := by
  constructor
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact txG.mem_edgeSet.mpr (txEdges i)
  · intro e he f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    by_cases h : i = j
    · exact Or.inl (congrArg txE h)
    right
    intro v h1
    have a := Sym2.mem_iff.mp h1.1
    have b := Sym2.mem_iff.mp h1.2
    apply h
    apply Fin.ext
    rcases a with ha | ha <;> rcases b with hb | hb <;>
      have eq := congrArg Fin.val (ha.symm.trans hb) <;> simp [txL, txR] at eq <;> omega


private theorem txCovers {v : TxV} (hv : v.val < 30) : ∃ f ∈ txMatch, v ∈ f := by
  let i : Fin 15 := ⟨v.val/2, by omega⟩
  refine ⟨txE i, Finset.mem_image_of_mem _ (Finset.mem_univ i), Sym2.mem_iff.mpr ?_⟩
  by_cases h : v.val = 2*(v.val/2)
  · exact Or.inl (Fin.ext h)
  · right
    apply Fin.ext
    simp [txR, i]
    omega

private theorem txUpper : txG.saturationNumber ≤ 15 := by
  have maxM : txG.IsMaximalEdgeMatching txMatch := by
    refine ⟨txMatching, ?_⟩
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he fresh ins
      have cut : ∀ v : TxV, v ∈ s(x, y) → v.val < 30 → False := by
        intro v hmem hv
        obtain ⟨f, hf, hf'⟩ := txCovers hv
        rcases ins.2 _ (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hf) with eq | dis
        · exact fresh (eq ▸ hf)
        · exact dis v ⟨hmem, hf'⟩
      rcases txLit (txG.mem_edgeSet.mp he) with h | h
      · exact cut x (Sym2.mem_iff.mpr (Or.inl rfl)) h
      · exact cut y (Sym2.mem_iff.mpr (Or.inr rfl)) h
  have sz : txMatch.card ≤ 15 :=
    Finset.card_image_le.trans (by simp)
  exact (Nat.sInf_le (s := {n | ∃ M, txG.IsMaximalEdgeMatching M ∧ M.card = n})
    ⟨txMatch, maxM, rfl⟩).trans sz

theorem Opn.tx_graffiti_conjecture_3_refuted :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
       (r : ℕ) (_hReg : ∀ v, G.degree v = r) (_hr : 1 ≤ r),
       G.indepDominationNumber ≤ G.saturationNumber) := by
  intro h
  let _ : DecidableRel txG.Adj := txDec
  have bad : 16 ≤ 15 := (txLower.trans (h TxV txG 3 txReg (by decide))).trans txUpper
  exact (by decide : ¬ 16 ≤ 15) bad

