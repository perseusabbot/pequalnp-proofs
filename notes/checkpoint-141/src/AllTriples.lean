import TripleCover
import TripleSymmetry

namespace Checkpoint141.Triples
open Finset PEqualNP.Outside.L_meta_9338

/-- Three distinct legal six-by-six rectangles and at most ten exceptional companions cannot cover the board. -/
theorem noThreeMaximum (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (T : Finset Box) (budget : T.card ≤ 10) (ok : family T)
    (exceptional : ∀ r ∈ T, ∀ h : H, ¬fits r (oval h)) : ¬covered [a,b,c] T := by
  intro cv
  obtain ⟨j,U,size,legal,ex,hits⟩ := TripleSymmetry.normalize a b c ab ac bc T budget ok exceptional cv
  exact tripleRepresentatives j U size legal ex hits

#print axioms noThreeMaximum
end Checkpoint141.Triples
