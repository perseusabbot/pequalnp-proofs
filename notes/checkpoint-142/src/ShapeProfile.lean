import ShapeConcentration

namespace Checkpoint142.Concentration
open Checkpoint141

/-- Each legal box contributes up to 28 cells, plus at most eight extra when it is large. -/
theorem listAreaByLarge (L : List Box)
    (legal : ∀ b ∈ L, ∀ p ∈ b.1, ∀ q ∈ b.2, (incidence.getD p.val 0).testBit q.val = false) :
    (L.map (fun b => b.1.card * b.2.card)).sum ≤
      28 * L.length + 8 * L.countP (fun b => decide (28 < b.1.card * b.2.card)) := by
  induction L with
  | nil => simp
  | cons b tail ih =>
    have prior := ih (fun t ht => legal t (List.mem_cons_of_mem _ ht))
    have cap := oneArea b.1 b.2 (fun p hp q hq => by
      simp only [zeroEntry, legal b List.mem_cons_self p hp q hq, Bool.not_false])
    by_cases large : 28 < b.1.card * b.2.card
    · simp [large]
      omega
    · simp [large]
      omega

/-- In the original list, three or fewer positions of area above 28 force a triple hit. -/
theorem listTripleOfThreeLarge (L : List Box) (size : L.length ≤ 14)
    (large : L.countP (fun b => decide (28 < b.1.card * b.2.card)) ≤ 3)
    (legal : ∀ b ∈ L, ∀ p ∈ b.1, ∀ q ∈ b.2, (incidence.getD p.val 0).testBit q.val = false)
    (covers : ∀ p q : V, (incidence.getD p.val 0).testBit q.val = false →
      ∃ b ∈ L, p ∈ b.1 ∧ q ∈ b.2) :
    ∃ p q : V, 3 ≤ L.countP (fun b => decide (p ∈ b.1 ∧ q ∈ b.2)) := by
  have bound := listAreaByLarge L legal
  exact listFourteenTriple L size (by omega) legal covers

#print axioms listAreaByLarge
#print axioms listTripleOfThreeLarge
end Checkpoint142.Concentration
