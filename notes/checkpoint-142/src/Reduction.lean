import ReductionCore
import ReductionPair

namespace Checkpoint142.Reduction
open Finset PEqualNP.Outside.L_meta_9338

def TwoOvalCase := ∃ i : Fin 4, ∃ U : Finset Box, U.card ≤ 11 ∧ family U ∧
    (∀ t ∈ U, ∀ h : H, ¬fits t (oval h)) ∧ covered (pairMarks i) U

def FourOvalCase := ∃ A : List H, A.Nodup ∧ A.length = 4 ∧
    ∃ U : Finset Box, U.card ≤ 9 ∧ family U ∧ covered A U

/-- A list of at most thirteen boxes exists precisely when a normalized pair or quadruple covers. -/
theorem deskCases : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ TwoOvalCase ∨ FourOvalCase := by
  classical
  constructor
  · intro ds
    obtain ⟨S,T,low,full,leg,ex,hits⟩ := deskNormalized.mp ds
    have bound := full.le
    by_cases two : S.card = 2
    · obtain ⟨a,b,ab,sp⟩ := card_eq_two.mp two
      have hits' := moreSeeds hits (U := [a,b]) (by simp [sp])
      exact Or.inl (pairRepresentative a b ab T (by omega) leg ex hits')
    by_cases three : S.card = 3
    · obtain ⟨a,b,c,ab,ac,bc,sp⟩ := card_eq_three.mp three
      have hits' := moreSeeds hits (U := [a,b,c]) (by simp [sp])
      exact False.elim (Checkpoint141.Triples.noThreeMaximum a b c ab ac bc T (by omega) leg ex hits')
    exact Or.inr (keepSeeds 4 S T bound leg hits (by omega))
  · rintro (⟨i,U,ct,ok,_,cv⟩ | ⟨A,_,four,U,ct,ok,cv⟩)
    · refine ⟨_,?_,toDeskCover ok cv⟩
      simp [pairMarks]
      omega
    · refine ⟨_,?_,toDeskCover ok cv⟩
      simp [four]
      omega

#print axioms deskCases
end Checkpoint142.Reduction
