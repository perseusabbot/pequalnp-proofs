import EightRule
import EightRoutes
import QuadSymmetry

namespace Checkpoint144.Eight
open PEqualNP.Outside.L_meta_9338 Checkpoint142.QuadSymmetry
open Checkpoint142.Quad (markedIds)
open Checkpoint144

theorem eightRepresentatives (k : Fin 235) (x y z t : H) (T : Finset Box) (size : T.card ≤ 5)
    (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) :
    ¬covered (markedIds k ++ [x,y,z,t]) T := by
  intro cv
  apply splitFour (Parent.measure k) (refinement k) x y z t
  exact fun m => requiredFour m T size ok ex cv

private theorem lengthFour {Q : List H} : Q.length = 4 → ∃ x y z t, Q = [x,y,z,t] :=
  fun _ => let [x,y,z,t] := Q; ⟨x,y,z,t,rfl⟩

/-- Four distinct starting maxima, four more maxima and at most five exceptional
    rectangles cannot cover the 336 zero entries. -/
theorem noEightMaximum (a b c d x y z t : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : d ∉ [a,b,c]) (T : Finset Box) (size : T.card ≤ 5) (ok : family T)
    (ex : ∀ r ∈ T, ∀ h : H, ¬fits r (oval h)) : ¬covered [a,b,c,d,x,y,z,t] T := by
  intro cv
  obtain ⟨k,Q,len,U,ct,fam,exc,hits⟩ := normalizeCover a b c d ab ac bc fresh [x,y,z,t] T size ok ex cv
  obtain ⟨u,v,w,s,rfl⟩ := lengthFour len
  exact eightRepresentatives k u v w s U ct fam exc hits

#print axioms eightRepresentatives
#print axioms noEightMaximum
end Checkpoint144.Eight
