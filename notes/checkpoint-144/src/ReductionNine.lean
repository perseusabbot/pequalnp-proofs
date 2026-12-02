import ReductionEight
import EightFinish

namespace Checkpoint144.Reduction
open PEqualNP.Outside.L_meta_9338 Checkpoint142.Reduction

private theorem lengthEight {A : List H} : A.length = 8 → ∃ a b c d x y z t, A = [a,b,c,d,x,y,z,t] :=
  fun _ => let [a,b,c,d,x,y,z,t] := A; ⟨a,b,c,d,x,y,z,t,rfl⟩

/-- Any hypothetical thirteen-cover can be normalized to contain at least nine maxima. -/
theorem deskNineNormalized : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ Normalized 9 := by
  apply Checkpoint143.Reduction.deskEightNormalized.trans
  apply raiseMinimum
  intro A dist len T ct ok ex
  obtain ⟨a,b,c,d,x,y,z,t,rfl⟩ := lengthEight len
  obtain ⟨ab,ac,bc,fresh⟩ := firstFourDistinct dist
  exact Checkpoint144.Eight.noEightMaximum a b c d x y z t ab ac bc fresh T ct ok ex

/-- Nine distinct six-by-six rectangles leave at most four legal companions. -/
theorem deskNine : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔
    ∃ A : List H, A.Nodup ∧ A.length = 9 ∧
      ∃ T : Finset Box, T.card ≤ 4 ∧ family T ∧ covered A T :=
  deskSeeds (by decide) deskNineNormalized

#print axioms deskNineNormalized
#print axioms deskNine
end Checkpoint144.Reduction
