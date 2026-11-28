import ReductionPairFinish
import QuadCover

namespace Checkpoint142.Reduction
open Finset PEqualNP.Outside.L_meta_9338

private theorem lengthFive {A : List H} : A.length = 5 → ∃ a b c d e, A = [a,b,c,d,e] :=
  fun _ => let [a,b,c,d,e] := A; ⟨a,b,c,d,e,rfl⟩

/-- Any cover of size at most thirteen normalizes to exactly thirteen boxes, at least six of them distinct ovals. -/
theorem deskSixNormalized : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ Normalized 6 := by
  have first : Normalized 4 ↔ Normalized 5 := by
    apply raiseMinimum
    intro A dist len T ct ok ex
    obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
    obtain ⟨ab,ac,bc,fresh⟩ := firstFourDistinct dist
    exact Checkpoint142.Quad.noFourMaximum a b c d ab ac bc fresh T ct ok ex
  have second : Normalized 5 ↔ Normalized 6 := by
    apply raiseMinimum
    intro A dist len T ct ok ex
    obtain ⟨a,b,c,d,e,rfl⟩ := lengthFive len
    obtain ⟨ab,ac,bc,fresh⟩ := firstFourDistinct dist
    exact Checkpoint142.Quad.noFiveMaximum a b c d e ab ac bc fresh T ct ok ex
  exact deskFourNormalized.trans (first.trans second)

/-- Equivalently, fix six distinct maximum rectangles and allow any seven legal companions. -/
theorem deskSix : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔
    ∃ A : List H, A.Nodup ∧ A.length = 6 ∧
      ∃ T : Finset Box, T.card ≤ 7 ∧ family T ∧ covered A T := deskSeeds (by decide) deskSixNormalized

/-- The desk's literal L-meta-9345 statement is equivalent to excluding the remaining normalized covers. -/
theorem deskTargetIff : (¬ (∃ L : List (Finset (Fin 21) × Finset (Fin 21)), L.length ≤ 13 ∧ (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, (([1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List ℕ).getD i.val 0).testBit j.val = false) ∧ ∀ (i : Fin 21) (j : Fin 21), (([1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List ℕ).getD i.val 0).testBit j.val = false → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2)) ↔ ¬Normalized 6 := not_congr deskSixNormalized

#print axioms deskTargetIff
#print axioms deskSix
#print axioms deskSixNormalized
end Checkpoint142.Reduction
