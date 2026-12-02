import ReductionSeven
import SevenFinish

namespace Checkpoint143.Reduction
open PEqualNP.Outside.L_meta_9338 Checkpoint142.Reduction

private theorem lengthSeven {A : List H} : A.length = 7 → ∃ a b c d x y z, A = [a,b,c,d,x,y,z] :=
  fun _ => let [a,b,c,d,x,y,z] := A; ⟨a,b,c,d,x,y,z,rfl⟩

/-- Any hypothetical thirteen-cover normalizes to a family containing at least eight maxima. -/
theorem deskEightNormalized : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ Normalized 8 := by
  apply deskSevenNormalized.trans
  apply raiseMinimum
  intro A dist len T ct ok ex
  obtain ⟨a,b,c,d,x,y,z,rfl⟩ := lengthSeven len
  obtain ⟨ab,ac,bc,fresh⟩ := firstFourDistinct dist
  exact Checkpoint143.Seven.noSevenMaximum a b c d x y z ab ac bc fresh T ct ok ex

/-- In the desk's cover formulation, eight distinct six-by-six rectangles leave at most
    five further legal rectangles. -/
theorem deskEight : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔
    ∃ A : List H, A.Nodup ∧ A.length = 8 ∧
      ∃ T : Finset Box, T.card ≤ 5 ∧ family T ∧ covered A T := deskSeeds (by decide) deskEightNormalized

#print axioms deskEightNormalized
#print axioms deskEight
end Checkpoint143.Reduction
