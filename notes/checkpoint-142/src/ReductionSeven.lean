import ReductionFinish
import QuadSix

namespace Checkpoint142.Reduction
open Finset PEqualNP.Outside.L_meta_9338

private theorem lengthSix {A : List H} : A.length = 6 → ∃ a b c d h j, A = [a,b,c,d,h,j] :=
  fun _ => let [a,b,c,d,h,j] := A; ⟨a,b,c,d,h,j,rfl⟩

/-- Every cover of size at most thirteen normalizes to a family with seven or more distinct maxima. -/
theorem deskSevenNormalized : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ Normalized 7 := by
  apply deskSixNormalized.trans
  apply raiseMinimum
  intro A dist len T ct ok ex
  obtain ⟨a,b,c,d,h,j,rfl⟩ := lengthSix len
  obtain ⟨ab,ac,bc,fresh⟩ := firstFourDistinct dist
  exact Checkpoint142.QuadSix.noSixMaximum a b c d h j ab ac bc fresh T ct ok ex

/-- Seven designated maxima leave at most six arbitrary legal companions. -/
theorem deskSeven : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔
    ∃ A : List H, A.Nodup ∧ A.length = 7 ∧
      ∃ T : Finset Box, T.card ≤ 6 ∧ family T ∧ covered A T := deskSeeds (by decide) deskSevenNormalized

#print axioms deskSevenNormalized
#print axioms deskSeven
end Checkpoint142.Reduction
