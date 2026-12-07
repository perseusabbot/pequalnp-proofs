import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin

/-!
The list below is copied verbatim from DPS0340's merged upstream construction
`PEqualNP.Outside.L_meta_9351.cover`. Labels and positions start at zero.
-/

namespace Checkpoint147.Sharpness

abbrev Point := Fin 21
abbrev Box := Finset Point × Finset Point

def cover : List (Finset (Fin 21) × Finset (Fin 21)) := [
    ({0, 6, 9}, {1, 3, 4, 10, 12, 15, 18, 19}),
    ({7, 13, 16}, {1, 4, 5, 8, 10, 11, 17, 19}),
    ({2, 14, 20}, {3, 5, 8, 11, 12, 15, 17, 18}),
    ({0, 2, 6, 15, 19}, {4, 8, 10, 12, 16}),
    ({1, 5, 7, 9, 13}, {2, 11, 15, 17, 19}),
    ({8, 12, 14, 16, 20}, {1, 3, 5, 9, 18}),
    ({2, 3, 11, 12, 13, 17}, {0, 4, 5, 6, 14, 15}),
    ({3, 9, 10, 18, 19, 20}, {0, 1, 7, 11, 12, 13}),
    ({4, 5, 6, 10, 16, 17}, {7, 8, 14, 18, 19, 20}),
    ({0, 1, 8, 17, 19, 20}, {2, 9, 10, 11, 12, 14}),
    ({3, 5, 6, 7, 8, 15}, {0, 9, 16, 17, 18, 19}),
    ({1, 10, 12, 13, 14, 15}, {2, 3, 4, 5, 7, 16}),
    ({4, 8, 9, 11, 14, 19}, {1, 2, 6, 12, 17, 20}),
    ({0, 5, 11, 15, 16, 18}, {3, 6, 8, 9, 13, 19}),
    ({1, 2, 4, 7, 12, 18}, {5, 10, 13, 15, 16, 20})]

def zeroAt (i j : Point) : Bool :=
  !(([1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List ℕ).getD i.val 0).testBit j.val

def boxAt (k : Fin 15) : Box := cover.getD k.val (∅, ∅)

abbrev Mark := Point × Point × Finset (Fin 15)

/-- Each record gives a row, a column and three positions in the displayed cover. -/
def marks : List Mark :=
  [ (3, 0, {6, 7, 10}),
    (4, 20, {8, 12, 14}),
    (10, 7, {7, 8, 11}),
    (11, 6, {6, 12, 13}),
    (17, 14, {6, 8, 9}),
    (18, 13, {7, 13, 14}) ]

def validMark (m : Mark) : Prop :=
  let (r, c, ks) := m
  ks.card = 3 ∧
  (∀ k ∈ ks, (boxAt k).1.card = 6 ∧ (boxAt k).2.card = 6 ∧
     r ∈ (boxAt k).1 ∧ c ∈ (boxAt k).2) ∧
  (∀ j : Point, zeroAt r j = true → ∃ k ∈ ks, j ∈ (boxAt k).2) ∧
  (∀ i : Point, zeroAt i c = true → ∃ k ∈ ks, i ∈ (boxAt k).1)

theorem cover_size_distinct : cover.length = 15 ∧ cover.Nodup := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem covers_board :
    (∀ b ∈ cover, ∀ i ∈ b.1, ∀ j ∈ b.2, zeroAt i j = true) ∧
    (∀ i j : Point, zeroAt i j = true → ∃ b ∈ cover, i ∈ b.1 ∧ j ∈ b.2) := by
  have sound : ∀ k : Fin cover.length, ∀ i j : Point,
      i ∈ (cover.get k).1 → j ∈ (cover.get k).2 → zeroAt i j = true := by decide +kernel
  have hits : ∀ i j : Point, zeroAt i j = true →
      ∃ k : Fin cover.length, i ∈ (cover.get k).1 ∧ j ∈ (cover.get k).2 := by decide +kernel
  constructor
  · intro b hb i hi j hj
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
    exact sound k i j hi hj
  · intro i j hz
    obtain ⟨k, hi, hj⟩ := hits i j hz
    exact ⟨cover.get k, List.get_mem cover k, hi, hj⟩

set_option maxHeartbeats 4000000 in
theorem six_distinct_covering_triples :
    marks.length = 6 ∧ (marks.map (fun m => m.2.2)).Nodup ∧
    (∀ k : Fin 15, boxAt k ∈ cover) ∧
    ∀ m ∈ marks, validMark m := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  intro m hm
  have h : ∀ k : Fin marks.length, validMark (marks.get k) := by
    unfold validMark
    decide +kernel
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hm
  exact h k

#print axioms cover_size_distinct
#print axioms covers_board
#print axioms six_distinct_covering_triples

end Checkpoint147.Sharpness
