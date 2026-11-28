import PairWeights
import ReductionAction

namespace Checkpoint142.Pairs
open Finset PEqualNP.Outside.L_meta_9338

theorem markedImpossible (k : Leaf) :
    ¬Checkpoint142.Reduction.Possible 10 (rootMarks (leafRoot k)) [markedBox k] := by
  rintro ⟨T,ct,ok,ex,cv⟩
  have lo : tally (univ,univ) (tWeight k) ≤ ∑ b ∈ T, tally b (tWeight k) := by
    apply weightCovered
    intro p q pos
    have z : bit p q = false := by
      cases h : bit p q with
      | false => rfl
      | true => simp [tWeight,tSlot,leafFacts.1 p q h] at pos
    have miss (b : Box) (mem : b ∈ markedBox k :: (rootMarks (leafRoot k)).map oval) (yes : hit b p q) : False := by
      have none := List.all_eq_true.mp (leafFacts.2.1 k) b mem
      have eq : tally b (tWeight k) = 0 := by simpa only [beq_iff_eq,tReadTally] using none
      have := oneCell (tWeight k) yes
      omega
    rcases cv p q z with ⟨h,hj,yes⟩ | ⟨e,he,yes⟩ | yes
    · exact False.elim (miss (oval h) (List.mem_cons_of_mem _ (List.mem_map_of_mem hj)) yes)
    · simp only [List.mem_singleton] at he
      exact False.elim (miss (markedBox k) List.mem_cons_self (he ▸ yes))
    · exact yes
  have bound (b : Box) (hb : b ∈ T) : tally b (tWeight k) ≤ tLim k := by
    obtain ⟨o,s,sub⟩ := containingTile b.1 b.2 (ok b hb)
    cases h : ovalType o with
    | none => exact (tallyMono sub _).trans (tOrdinaryBound o s h k)
    | some j => rw [specialTile h s] at sub; exact False.elim (ex b hb _ sub)
  have hi := (boundedSupply bound).trans (Nat.mul_le_mul_right (tLim k) ct)
  have large := leafFacts.2.2 k
  rw [tReadTally] at large
  omega

#print axioms markedImpossible
end Checkpoint142.Pairs
