import SevenRule

namespace Checkpoint144.Eight
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint142.Pairs Checkpoint143.Seven

theorem requiredFour {S : List H} (m : Measure S) {x y z t : H} (T : Finset Box)
    (size : T.card ≤ 5) (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h))
    (cv : covered (S ++ [x,y,z,t]) T) :
    m.mass ≤ 5*m.cap + m.load x + m.load y + m.load z + m.load t := by
  have supply := mixedSupply m.support [x,y,z,t] T cv
  have ordinary := (boundedSupply (fun b hb => m.exceptionalCap b (ok b hb) (ex b hb))).trans
    (Nat.mul_le_mul_right m.cap size)
  rw [m.board,m.maximumLoad,m.maximumLoad,m.maximumLoad,m.maximumLoad]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at supply
  omega

/-- The necessary weight interval on each of the other three maxima depends on
    the parent weight of the heaviest maximum. The second measure only needs
    to bound the loads in that interval. -/
theorem splitFour {S : List H} (p : Measure S)
    (split : ∀ h, 5*p.cap + 4*p.load h < p.mass ∨
      ∃ (m : Measure S) (u : Nat), 5*m.cap + m.load h + 3*u < m.mass ∧
        ∀ v, p.mass-5*p.cap-3*p.load h ≤ p.load v → p.load v ≤ p.load h → m.load v ≤ u)
    (x y z t : H)
    (required : ∀ m : Measure S, m.mass ≤ 5*m.cap + m.load x + m.load y + m.load z + m.load t) :
    False := by
  classical
  let F : Finset H := {x,y,z,t}
  obtain ⟨h,mem,heaviest⟩ := exists_max_image F p.load ⟨x,by simp [F]⟩
  have hx := heaviest x (by simp [F])
  have hy := heaviest y (by simp [F])
  have hz := heaviest z (by simp [F])
  have ht := heaviest t (by simp [F])
  have need := required p
  rcases split h with light | ⟨m,u,heavy,bound⟩
  · omega
  · have cx := bound x (by omega) hx
    have cy := bound y (by omega) hy
    have cz := bound z (by omega) hz
    have ct := bound t (by omega) ht
    have supply := required m
    rcases (show h = x ∨ h = y ∨ h = z ∨ h = t by simpa [F] using mem) with
      rfl | rfl | rfl | rfl <;> omega

#print axioms requiredFour
#print axioms splitFour
end Checkpoint144.Eight
