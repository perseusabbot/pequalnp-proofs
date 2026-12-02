import PairCover

namespace Checkpoint143.Seven
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint142.Pairs

/-- Each unmarked maximum contributes at most its own weight. Repetitions are allowed. -/
theorem mixedSupply {S : List H} {w : V → V → Nat} (support : Outside S w)
    (R : List H) (T : Finset Box) (cv : covered (S ++ R) T) :
    tally (univ,univ) w ≤ (∑ b ∈ T, tally b w) + (R.map (fun h => tally (oval h) w)).sum := by
  classical
  induction R generalizing T with
  | nil =>
    simpa using supply support (by simpa using cv : covered S T)
  | cons h R ih =>
    have moved : covered (S ++ R) (insert (oval h) T) := by
      intro p q zero
      rcases cv p q zero with ⟨j,hj,hitj⟩ | ⟨b,hb,hitb⟩
      · rcases List.mem_append.mp hj with fixed | more
        · exact Or.inl ⟨j,List.mem_append_left _ fixed,hitj⟩
        rcases List.mem_cons.mp more with rfl | rest
        · exact Or.inr ⟨_,mem_insert_self _ _,hitj⟩
        · exact Or.inl ⟨j,List.mem_append_right _ rest,hitj⟩
      · exact Or.inr ⟨b,mem_insert_of_mem hb,hitb⟩
    have bound : (∑ b ∈ insert (oval h) T, tally b w) ≤ tally (oval h) w + ∑ b ∈ T, tally b w := by
      by_cases old : oval h ∈ T
      · simp [old]
      · rw [sum_insert old]
    have total := ih (insert (oval h) T) moved
    simp only [List.map_cons,List.sum_cons]
    omega

/-- A cover certificate records the board mass and an upper bound on each exceptional
    rectangle. Maximum rectangles may have different loads. -/
structure Measure (S : List H) where
  weight : V → V → Nat
  mass : Nat
  cap : Nat
  top : Nat
  load : H → Nat
  support : Outside S weight
  board : mass = tally (univ,univ) weight
  maximumLoad : ∀ h, load h = tally (oval h) weight
  maximumCap : ∀ h, load h ≤ top
  exceptionalCap : ∀ b : Box, legal b → (∀ h : H, ¬fits b (oval h)) → tally b weight ≤ cap

theorem Measure.required {S : List H} (m : Measure S) {x y z : H} (T : Finset Box)
    (size : T.card ≤ 6) (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h))
    (cv : covered (S ++ [x,y,z]) T) :
    m.mass ≤ 6 * m.cap + m.load x + m.load y + m.load z := by
  have supply := mixedSupply m.support [x,y,z] T cv
  have ordinary := (boundedSupply (fun b hb => m.exceptionalCap b (ok b hb) (ex b hb))).trans
    (Nat.mul_le_mul_right m.cap size)
  rw [m.board,m.maximumLoad,m.maximumLoad,m.maximumLoad]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at supply
  omega

/-- The heaviest of three supplementary maxima selects one more weighting.
    The weight bounds may depend on the chosen maximum. -/
theorem splitThree {I : Type} (parent : I) (budget : Nat)
    (mass cap top : I → Nat) (load : I → H → Nat)
    (ceiling : ∀ i h, load i h ≤ top i)
    (split : ∀ h, budget * cap parent + 3 * load parent h < mass parent ∨
      ∃ i, budget * cap i + load i h + 2 * top i < mass i)
    (x y z : H)
    (required : ∀ i, mass i ≤ budget * cap i + load i x + load i y + load i z) : False := by
  classical
  let F : Finset H := {x,y,z}
  have nonempty : F.Nonempty := ⟨x,by simp [F]⟩
  obtain ⟨h,mem,heaviest⟩ := exists_max_image F (load parent) nonempty
  have hx := heaviest x (by simp [F])
  have hy := heaviest y (by simp [F])
  have hz := heaviest z (by simp [F])
  rcases split h with low | ⟨i,high⟩
  · have need := required parent
    omega
  · have need := required i
    have cx := ceiling i x
    have cy := ceiling i y
    have cz := ceiling i z
    rcases (show h = x ∨ h = y ∨ h = z by simpa [F] using mem) with rfl | rfl | rfl <;> omega

#print axioms mixedSupply
#print axioms Measure.required
#print axioms splitThree
end Checkpoint143.Seven
