import Mathlib.Data.Fintype.Fin

namespace Checkpoint147.NearSeeds

abbrev Point := Fin 21
abbrev BoxMask := ℕ × ℕ

def forbiddenRows : List ℕ := [1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480]

def legalCell (i j : Point) : Bool :=
  !(forbiddenRows.getD i.val 0).testBit j.val

def covered (family : List BoxMask) (i j : Point) : Bool :=
  family.any fun w => w.1.testBit i.val && w.2.testBit j.val

def sideSize (word : ℕ) : ℕ :=
  ((List.range 21).filter fun x => word.testBit x).length

def maximumCount (family : List BoxMask) : ℕ :=
  (family.filter fun w => sideSize w.1 == 6 && sideSize w.2 == 6).length

def coveredCount (family : List BoxMask) : ℕ :=
  ((List.finRange 21).map fun i => ((List.finRange 21).filter (covered family i)).length).sum

def family7 : List BoxMask := [
  (295235, 595464), (100490, 664112), (131121, 835908),
  (1053333, 304128), (290840, 98530), (75401, 526354),
  (1058880, 180491), (543504, 1183814), (787620, 1124609),
  (114692, 393592), (1065122, 166404), (1095200, 141),
  (725058, 1066640), (1180940, 284705)]

def family8 : List BoxMask := [
  (295235, 595464), (141361, 573764), (290840, 98530),
  (543504, 1183814), (787620, 1124609), (1087008, 270477),
  (725058, 1066640), (1180940, 284705), (1048722, 173092),
  (8708, 167001), (1050856, 164353), (1131729, 262402),
  (116736, 131960), (67211, 534544)]

def family9 : List BoxMask := [
  (295235, 595464), (100490, 664112), (141361, 573764),
  (1053333, 304128), (290840, 98530), (75401, 526354),
  (1058880, 180491), (543504, 1183814), (787620, 1124609),
  (114692, 393592), (1065122, 166404), (1087008, 270477),
  (725058, 1066640), (1180940, 284705)]

/-- In each case the two listed holes are required cells, and every other required
cell is covered. The six-by-six count distinguishes the three families. -/
def verifies (family : List BoxMask) (holes : List (Point × Point)) (large : ℕ) : Prop :=
  family.length = 14 ∧ family.Nodup ∧ maximumCount family = large ∧
  coveredCount family = 334 ∧ holes.length = 2 ∧ holes.Nodup ∧
  (holes.all fun p => legalCell p.1 p.2) = true ∧
  ∀ i j : Point, (covered family i j = true ↔ legalCell i j = true ∧ (i,j) ∉ holes)

instance (family : List BoxMask) (holes : List (Point × Point)) (large : ℕ) :
    Decidable (verifies family holes large) := by unfold verifies; infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem seven_maximum : verifies family7 [(6,18), (13,10)] 7 := by decide +kernel
theorem eight_maximum : verifies family8 [(11,13), (14,11)] 8 := by decide +kernel
theorem nine_maximum : verifies family9 [(6,18), (13,10)] 9 := by decide +kernel

#print axioms seven_maximum
#print axioms eight_maximum
#print axioms nine_maximum

end Checkpoint147.NearSeeds
