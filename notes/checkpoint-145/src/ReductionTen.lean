import ReductionNine
import NineWeights
import NineMoves0
import NineMoves40
import NineMoves80
import NineMoves120
import NineMoves160
import NineMoves200

namespace Checkpoint145.Result
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint145
open Checkpoint142.Reduction
open Checkpoint145.Descent (Candidate initial extra leastCandidate excludeFive)

private theorem allMoves : ValidOn Moves.moveTest 0 235 :=
  combine (combine (combine Moves.moves0 Moves.moves40) Moves.moves80)
    (combine (combine Moves.moves120 Moves.moves160) Moves.moves200)

theorem noNineCandidate : ¬ ∃ k, Nonempty (Candidate 5 4 k) := by
  intro any
  obtain ⟨k,c,minimal⟩ := leastCandidate Fin.val any
  apply excludeFive c (fun h => Moves.permitted k h = true) _ (Parent.measure k)
    (Weights.positive k) (Weights.refinement k)
  intro h mem
  cases flag : Moves.permitted k h with
  | true => rfl
  | false =>
    obtain ⟨j,w,lt,sub⟩ := Moves.fromScan k h (allMoves k.val (by omega) k.isLt) flag
    exact False.elim (minimal j lt (c.redirect (mem_sdiff.mp mem).1 w sub))

private theorem lengthNine {A : List H} : A.length = 9 →
    ∃ a b c d x y z t v, A = [a,b,c,d,x,y,z,t,v] :=
  fun _ => let [a,b,c,d,x,y,z,t,v] := A; ⟨a,b,c,d,x,y,z,t,v,rfl⟩

theorem deskTenNormalized : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ Normalized 10 := by
  apply Checkpoint144.Reduction.deskNineNormalized.trans
  apply raiseMinimum
  intro A dist len T ct ok ex cv
  obtain ⟨a,b,c,d,x,y,z,t,v,rfl⟩ := lengthNine len
  obtain ⟨ab,ac,bc,fresh⟩ := firstFourDistinct dist
  exact noNineCandidate (initial ab ac bc fresh [x,y,z,t,v] T (by simp) ct
    (by simp only [List.length_cons,List.length_nil]; omega) ok ex cv)

theorem deskTen : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔
    ∃ A : List H, A.Nodup ∧ A.length = 10 ∧
      ∃ T : Finset Box, T.card ≤ 3 ∧ family T ∧ covered A T :=
  deskSeeds (by decide) deskTenNormalized

#print axioms noNineCandidate
#print axioms deskTenNormalized
#print axioms deskTen
end Checkpoint145.Result
