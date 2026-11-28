import QuadWeights
import QuadSymmetry

namespace Checkpoint142.Quad
open Finset PEqualNP.Outside.L_meta_9338
open Checkpoint142.QuadSymmetry

private theorem rootsAgree (k : tK) : quadMarks k = markedIds k := rfl

/-- Four distinct maximum rectangles and nine exceptional companions leave a cell uncovered. -/
theorem noFourMaximum (a b c d : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : d ∉ [a,b,c]) (T : Finset Box) (size : T.card ≤ 9) (ok : family T)
    (ex : ∀ r ∈ T, ∀ h : H, ¬fits r (oval h)) : ¬covered [a,b,c,d] T := by
  intro cv
  obtain ⟨k,Q,ct,U,budget,fam,exc,hits⟩ :=
    normalizeCover a b c d ab ac bc fresh [] T size ok ex (by simpa using cv)
  have hq : Q = [] := List.length_eq_zero_iff.mp ct
  subst Q
  apply fourRepresentatives k U budget fam exc
  simpa only [List.append_nil,rootsAgree] using hits

/-- Four distinct maximum rectangles, any fifth maximum, and eight exceptional companions cannot cover the board. -/
theorem noFiveMaximum (a b c d e : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : d ∉ [a,b,c]) (T : Finset Box) (size : T.card ≤ 8) (ok : family T)
    (ex : ∀ r ∈ T, ∀ h : H, ¬fits r (oval h)) : ¬covered [a,b,c,d,e] T := by
  intro cv
  obtain ⟨k,Q,ct,U,budget,fam,exc,hits⟩ :=
    normalizeCover a b c d ab ac bc fresh [e] T size ok ex cv
  rcases Q with _ | ⟨h,Q⟩
  · simp at ct
  have hq : Q = [] := List.length_eq_zero_iff.mp (by simpa using ct)
  subst Q
  rw [rootsAgree] at hits
  exact fiveRepresentatives k h U budget fam exc hits

#print axioms noFourMaximum
#print axioms noFiveMaximum
end Checkpoint142.Quad
