import RectangleLowerBound
import PEqualNP.Outside.L_meta_9351

namespace Checkpoint146
open PEqualNP.Outside.L_meta_9338 Checkpoint142.Reduction

/-- The existing fifteen-box construction and the lower bound refer to the same board. -/
theorem optimalCoverSize :
    ∃ L : List Box, DeskCover L ∧ (L.length = 14 ∨ L.length = 15) ∧
      ∀ R : List Box, DeskCover R → L.length ≤ R.length := by
  classical
  obtain ⟨U,short,legal,hits⟩ := PEqualNP.Outside.L_meta_9351
  have cover : DeskCover U := ⟨legal,hits⟩
  by_cases ex : ∃ R : List Box, R.length = 14 ∧ DeskCover R
  · obtain ⟨R,len,cv⟩ := ex
    exact ⟨R,cv,Or.inl len,fun S ok => len ▸ minimumFourteen S ok⟩
  · have large (R : List Box) (ok : DeskCover R) : 15 ≤ R.length := by
      have lower := minimumFourteen R ok
      have neq : 14 ≠ R.length := fun eq => ex ⟨R,eq.symm,ok⟩
      exact Nat.lt_of_le_of_ne lower neq
    have len := Nat.le_antisymm short (large U cover)
    exact ⟨U,cover,Or.inr len,fun R ok => len ▸ large R ok⟩

#print axioms optimalCoverSize
end Checkpoint146
