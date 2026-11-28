import QuadWeights

namespace Checkpoint142.QuadSix
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint142.Quad

set_option maxHeartbeats 0 in
private theorem twoMaximumMass : ∀ k : tK, k ≠ 159 → k ≠ 229 →
    7 * tLim k + 2 * heavyLim k < tSlot k (tally (univ,univ) tWord) := by decide +kernel

/-- Except for two quartet representatives, a single weighting excludes
    any two additional maxima and any seven exceptional rectangles. -/
theorem sixRepresentatives (k : Fin 235) (good : k ≠ 159 ∧ k ≠ 229) (u v : H) (T : Finset Box)
    (size : T.card ≤ 7) (ok : family T) (ex : ∀ r ∈ T, ∀ h : H, ¬fits r (oval h)) :
    ¬covered (markedIds k ++ [u,v]) T := by
  intro cv
  let Q : Finset Box := {oval u,oval v}
  have has (h : H) (hh : h ∈ [u,v]) : oval h ∈ Q := by
    rcases (show h = u ∨ h = v by simpa using hh) with rfl | rfl <;> simp [Q]
  have total := supply k [u,v] T cv Q has
  have separate : Disjoint T Q := by
    apply disjoint_left.mpr
    intro b hb hq
    rcases (show b = oval u ∨ b = oval v by simpa [Q] using hq) with rfl | rfl
    · exact ex (oval u) hb u ⟨Subset.rfl,Subset.rfl⟩
    · exact ex (oval v) hb v ⟨Subset.rfl,Subset.rfl⟩
  rw [sum_union separate] at total
  have limited : (∑ b ∈ Q, tally b (tWeight k)) ≤ Q.card * heavyLim k := calc
    _ ≤ ∑ _b ∈ Q, heavyLim k := by
      apply sum_le_sum
      intro b hb
      rcases (show b = oval u ∨ b = oval v by simpa [Q] using hb) with rfl | rfl
      · exact heavyBound k u
      · exact heavyBound k v
    _ = _ := by simp
  have count : Q.card ≤ 2 := by
    by_cases eq : oval u = oval v <;> simp [Q,eq]
  have m := limited.trans (Nat.mul_le_mul_right (heavyLim k) count)
  have o := (exceptionCap k T ok ex).trans (Nat.mul_le_mul_right (tLim k) size)
  have strict := twoMaximumMass k good.1 good.2
  rw [tReadTally] at strict
  omega

#print axioms sixRepresentatives
end Checkpoint142.QuadSix
