import QuadSixEscape
import QuadSymmetry

namespace Checkpoint142.QuadSix
open PEqualNP.Outside.L_meta_9338 Checkpoint142.QuadSymmetry Checkpoint142.Quad

private theorem rootsAgree (k : Fin 235) : quadMarks k = markedIds k := rfl

/-- Four distinct maximum rectangles, two further maximum labels, and at most seven
exceptional rectangles cannot cover the board. Repeated further labels are allowed. -/
theorem noSixMaximum (a b c d h j : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : d ∉ [a,b,c]) (T : Finset Box) (size : T.card ≤ 7) (ok : family T)
    (ex : ∀ r ∈ T, ∀ s : H, ¬fits r (oval s)) : ¬covered [a,b,c,d,h,j] T := by
  intro cv
  obtain ⟨k,Q,l,U,ct,fam,exc,hits⟩ := normalizeCover a b c d ab ac bc fresh [h,j] T size ok ex cv
  rcases Q with _ | ⟨x,Q⟩
  · simp at l
  rcases Q with _ | ⟨y,Q⟩
  · simp at l
  have nil : Q = [] := List.length_eq_zero_iff.mp (by simpa using l)
  subst Q
  by_cases first : k = 159
  · subst k; exact exceptionalRepresentatives 0 x y U ct fam exc hits
  by_cases second : k = 229
  · subst k; exact exceptionalRepresentatives 1 x y U ct fam exc hits
  exact sixRepresentatives k ⟨first,second⟩ x y U ct fam exc (by rwa [← rootsAgree])

#print axioms noSixMaximum
end Checkpoint142.QuadSix
