import PEqualNP.Outside.L_meta_9338

namespace Checkpoint142.Pairs
open Finset PEqualNP.Outside.L_meta_9338

def Outside (S : List H) (w : V → V → Nat) : Prop :=
  ∀ p q, 0 < w p q → bit p q = false ∧ ∀ j ∈ S, ¬hit (oval j) p q

theorem supply {S : List H} {T : Finset Box} {w : V → V → Nat}
    (support : Outside S w) (cv : covered S T) :
    tally (univ,univ) w ≤ ∑ b ∈ T, tally b w := by
  apply weightCovered
  intro p q pos
  obtain ⟨z,miss⟩ := support p q pos
  rcases cv p q z with ⟨j,hj,yes⟩|yes
  · exact False.elim (miss j hj yes)
  · exact yes

theorem boundedSupply {T : Finset Box} {w : V → V → Nat} {cap : Nat}
    (bound : ∀ b ∈ T, tally b w ≤ cap) : (∑ b ∈ T, tally b w) ≤ T.card * cap := by
  calc
    _ ≤ ∑ _b ∈ T, cap := sum_le_sum bound
    _ = _ := by simp

/-- Some member of a cover carries at least the mean parent weight. -/
theorem heavyCompanion {S : List H} {T : Finset Box} {w : V → V → Nat} {n : Nat}
    (support : Outside S w) (pos : 0 < tally (univ,univ) w)
    (budget : T.card ≤ n) (cv : covered S T) :
    ∃ e ∈ T, tally (univ,univ) w ≤ n * tally e w := by
  have total := supply support cv
  have nonempty : T.Nonempty := by
    by_contra! empty
    simp [empty] at total
    omega
  obtain ⟨e,he,top⟩ := exists_max_image T (fun b => tally b w) nonempty
  exact ⟨e,he,total.trans ((boundedSupply top).trans (Nat.mul_le_mul_right _ budget))⟩

#print axioms heavyCompanion
end Checkpoint142.Pairs
