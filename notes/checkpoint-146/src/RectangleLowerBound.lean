import Count10
import Count11
import Count12
import Count13

namespace Checkpoint146
open PEqualNP.Outside.L_meta_9338 Checkpoint142.Reduction

theorem noDeskCover : ¬ ∃ L : List Box, L.length ≤ 13 ∧ DeskCover L := by
  intro cover
  obtain ⟨s,k,c,_⟩ := Checkpoint145.Higher.deskRemaining.mp cover
  have blocked : ∀ t : Fin 4, Impossible t := by
    intro t
    fin_cases t
    · exact Count10.impossible
    · exact Count11.impossible
    · exact Count12.impossible
    · exact Count13.impossible
  exact blocked s ⟨k,c⟩

theorem minimumFourteen (L : List Box) (cv : DeskCover L) : 14 ≤ L.length := by
  by_contra! short
  exact noDeskCover ⟨L,by omega,cv⟩

#print axioms noDeskCover
#print axioms minimumFourteen
end Checkpoint146

theorem PEqualNP.Outside.L_meta_9345 : (¬ (∃ L : List (Finset (Fin 21) × Finset (Fin 21)), L.length ≤ 13 ∧ (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, (([1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List ℕ).getD i.val 0).testBit j.val = false) ∧ ∀ (i : Fin 21) (j : Fin 21), (([1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List ℕ).getD i.val 0).testBit j.val = false → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2)) := by
  rintro ⟨L,size,legal,covers⟩
  exact Checkpoint146.noDeskCover ⟨L,size,legal,covers⟩

open PEqualNP.Outside
#print axioms L_meta_9345
