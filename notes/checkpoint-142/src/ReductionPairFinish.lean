import Reduction
import PairFinish

namespace Checkpoint142.Reduction
open Finset PEqualNP.Outside.L_meta_9338

/-- Four designated ovals plus at most nine arbitrary legal rectangles exactly capture the desk problem. -/
theorem deskFour : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ FourOvalCase := by
  rw [deskCases]
  refine or_iff_right (fun ⟨i,T,ct,ok,ex,h⟩ => ?_)
  exact Checkpoint142.Pairs.pairRepresentatives i T ct ok ex h

theorem deskFourNormalized : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ Normalized 4 := by
  have first : Normalized 2 ↔ Normalized 3 := by
    apply raiseMinimum
    intro A dist len T ct ok ex
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
    exact Checkpoint142.Pairs.noTwoMaxima a b (by simpa using dist) T ct ok ex
  have second : Normalized 3 ↔ Normalized 4 := by
    apply raiseMinimum
    intro A dist len T ct ok ex
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp len
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at dist
    exact Checkpoint141.Triples.noThreeMaximum a b c dist.1.1 dist.1.2 dist.2.1 T ct ok ex
  exact deskNormalized.trans (first.trans second)

#print axioms deskFour
#print axioms deskFourNormalized
end Checkpoint142.Reduction
