import PairCover

namespace Checkpoint142.UnionBound
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint142.Pairs

/-- The residual weight after taking the union of the selected maximum rectangles. -/
noncomputable def residual (Q : List H) (w : V → V → Nat) (p q : V) : Nat := by
  classical
  exact if ∃ h ∈ Q, hit (oval h) p q then 0 else w p q

private theorem monotone (Q : List H) (w : V → V → Nat) (b : Box) :
    tally b (residual Q w) ≤ tally b w := by
  classical
  unfold tally
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro q _
  unfold residual
  split <;> omega

private theorem supported {A : List H} {w : V → V → Nat} (s : Outside A w) (Q : List H) :
    Outside (A ++ Q) (residual Q w) := by
  classical
  intro p q pos
  unfold residual at pos
  split at pos
  · exact False.elim (Nat.not_lt_zero _ pos)
  · rename_i miss
    obtain ⟨zero, before⟩ := s p q pos
    refine ⟨zero,fun j hj hitj => ?_⟩
    rcases List.mem_append.mp hj with old | new
    · exact before j old hitj
    · exact miss ⟨j,new,hitj⟩

/-- For any completion, the current residual mass is bounded by the exceptional budget
and the sum of the new weight the chosen additional rectangles can supply. -/
theorem extensionBound {A Q : List H} {T B : Finset Box} {w : V → V → Nat} {s C : Nat}
    (support : Outside A w) (cv : covered (A ++ Q) (T ∪ B))
    (budget : T.card ≤ s) (cap : ∀ b ∈ T, tally b w ≤ C) :
    tally (univ,univ) (residual Q w) ≤ s*C + ∑ b ∈ B, tally b (residual Q w) := by
  classical
  let f := fun b => tally b (residual Q w)
  have coveredMass := supply (supported support Q) cv
  have ordinary : (∑ b ∈ T, f b) ≤ s*C :=
    (boundedSupply (fun b hb => (monotone Q w b).trans (cap b hb))).trans (Nat.mul_le_mul_right C budget)
  have overlapping : (∑ b ∈ T ∪ B, f b) + (∑ b ∈ T ∩ B, f b) = (∑ b ∈ T, f b) + ∑ b ∈ B, f b := sum_union_inter
  change tally (univ,univ) (residual Q w) ≤ ∑ b ∈ T ∪ B, f b at coveredMass
  change tally (univ,univ) (residual Q w) ≤ s*C + ∑ b ∈ B, f b
  omega

/-- With the additional maxima fixed, the ordinary rectangles alone must cover the residual. -/
theorem fixedUnionBound {A Q : List H} {T : Finset Box} {w : V → V → Nat} {s C : Nat}
    (support : Outside A w) (cv : covered (A ++ Q) T)
    (budget : T.card ≤ s) (cap : ∀ b ∈ T, tally b w ≤ C) :
    tally (univ,univ) (residual Q w) ≤ s*C := by
  have cv' : covered (A ++ Q) (T ∪ ∅) := by simpa using cv
  simpa using extensionBound support cv' budget cap

#print axioms extensionBound
#print axioms fixedUnionBound
end Checkpoint142.UnionBound
