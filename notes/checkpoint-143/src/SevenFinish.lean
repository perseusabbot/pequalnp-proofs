import SevenRoutes
import QuadSymmetry

namespace Checkpoint143.Seven
open PEqualNP.Outside.L_meta_9338 Checkpoint142.QuadSymmetry
open Checkpoint142.Quad (markedIds)
open Checkpoint143

/-- The 235 normalized quartets exhaust the choices of four starting maxima.
    For each quartet, the certificates bound every choice of three further maxima. -/
theorem sevenRepresentatives (k : Fin 235) (x y z : H) (T : Finset Box) (size : T.card ≤ 6)
    (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) :
    ¬covered (markedIds k ++ [x,y,z]) T := by
  intro cv
  let p : Measure (markedIds k) := Parent.measure k
  apply splitThree p 6 Measure.mass Measure.cap Measure.top Measure.load
    (fun m h => m.maximumCap h) _ x y z (fun m => m.required T size ok ex cv)
  intro h
  rcases refinement k h with light | ⟨i,owner,heavy⟩
  · exact Or.inl light
  · subst k
    exact Or.inr ⟨Child.measure i, heavy⟩

private theorem lengthThree {Q : List H} : Q.length = 3 → ∃ x y z, Q = [x,y,z] :=
  fun _ => let [x,y,z] := Q; ⟨x,y,z,rfl⟩

/-- Four distinct maximum labels, three additional maxima, and at most six rectangles
    contained in no maximum cannot cover the posted board. -/
theorem noSevenMaximum (a b c d x y z : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : d ∉ [a,b,c]) (T : Finset Box) (size : T.card ≤ 6) (ok : family T)
    (ex : ∀ r ∈ T, ∀ h : H, ¬fits r (oval h)) : ¬covered [a,b,c,d,x,y,z] T := by
  intro cv
  obtain ⟨k,Q,len,U,ct,fam,exc,hits⟩ := normalizeCover a b c d ab ac bc fresh [x,y,z] T size ok ex cv
  obtain ⟨u,v,w,rfl⟩ := lengthThree len
  exact sevenRepresentatives k u v w U ct fam exc hits

#print axioms sevenRepresentatives
#print axioms noSevenMaximum
end Checkpoint143.Seven
