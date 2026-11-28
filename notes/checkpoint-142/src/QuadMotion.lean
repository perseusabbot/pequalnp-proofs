import ReductionSymmetry

namespace Checkpoint142.QuadSymmetry
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint142.Reduction

/-- Transport maximum labels using the ten board symmetries. -/
def moveBy (w : List (Fin 10)) (h : H) : H := travel w h

theorem moveBy_injective (w : List (Fin 10)) : Function.Injective (moveBy w) := injTravel w

theorem transportBy {n : Nat} (w : List (Fin 10)) (S : List H) (T : Finset Box)
    (ct : T.card ≤ n) (ok : family T) (ex : ∀ r ∈ T, ∀ h : H, ¬fits r (oval h))
    (cv : covered S T) : ∃ U : Finset Box, U.card ≤ n ∧ family U ∧
      (∀ r ∈ U, ∀ h : H, ¬fits r (oval h)) ∧ covered (S.map (moveBy w)) U := by
  have possible : Possible n S [] := by
    refine ⟨T,ct,ok,ex,?_⟩
    simpa [covered] using cv
  obtain ⟨U,budget,legal,exceptional,hit⟩ := follow w possible
  exact ⟨U,budget,legal,exceptional,by simpa [covered,moveBy] using hit⟩

#print axioms transportBy
end Checkpoint142.QuadSymmetry
