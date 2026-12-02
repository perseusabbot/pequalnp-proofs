import MoveBase

namespace Checkpoint145.Descent
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint143.Seven

/-- Each eligible label contributes the part of its load above the threshold once. -/
def eligibleExcess (k : K) (f : H → Nat) (d : Nat) : Nat :=
  ∑ h : H, if Moves.permitted k h then f h - d else 0

private theorem capped (k : K) (S : Finset H) (f : H → Nat) (d : Nat)
    (allowed : ∀ h ∈ S, Moves.permitted k h = true) :
    ∑ h ∈ S, f h ≤ S.card * d + eligibleExcess k f d := by
  let g (h : H) := if Moves.permitted k h then f h - d else 0
  have point (h : H) (mem : h ∈ S) : f h ≤ d + g h := by
    simp only [g, allowed h mem, ite_true]
    omega
  have bound := sum_le_sum point
  have enlarge : ∑ h ∈ S, g h ≤ ∑ h : H, g h :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
  rw [sum_add_distrib] at bound
  simpa [eligibleExcess,g] using bound.trans (Nat.add_le_add_left enlarge _)

theorem refuteLoad {q b : Nat} {k : K} (c : Candidate q b k)
    (allowed : ∀ h ∈ extra c, Moves.permitted k h = true) (m : Measure (marks k)) (d : Nat)
    (strict : b*m.cap + q*d + eligibleExcess k m.load d < m.mass) : False := by
  have a := capped k (extra c) m.load d allowed
  have o := Nat.mul_le_mul_right m.cap c.otherCount
  have e := Nat.mul_le_mul_right d (extraCounts c).1
  have need := supply c m
  omega

#print axioms refuteLoad
end Checkpoint145.Descent
