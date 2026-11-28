import RankBound
import PEqualNP.Outside.L_meta_9338

namespace Checkpoint141.Geometry
open Finset PEqualNP.Outside.L_meta_9338

theorem comparison {b c : Box} (sub : fits b c) : area b ≤ area c :=
  Nat.mul_le_mul (card_le_card sub.1) (card_le_card sub.2)

theorem exceptionalArea {b : Box} (ok : legal b) (exceptional : ∀ h : H, ¬fits b (oval h)) :
    area b ≤ 28 := by
  obtain ⟨o,s,sub⟩ := containingTile b.1 b.2 ok
  cases h : ovalType o with
  | none => exact (comparison sub).trans (ordinaryShape h).1
  | some i => rw [specialTile h] at sub; exact False.elim (exceptional _ sub)

/-- At least two positions of every cover of size at most thirteen have area above 28. -/
theorem twoLarge {k : Nat} (L : Fin k → Box) (size : k ≤ 13)
    (ok : ∀ i, legal (L i))
    (cv : ∀ p q, bit p q = false → ∃ i, hit (L i) p q) :
    2 ≤ (univ.filter (fun i => 28 < area (L i))).card := by
  apply twoLargeAreas (fun i => (L i).1) (fun i => (L i).2) size
  · intro i p q hp hq
    unfold zeroEntry
    rw [show (Checkpoint141.incidence.getD p.val 0).testBit q.val = false from ok i p hp q hq]
    rfl
  · intro p q h
    apply cv
    change (Checkpoint141.incidence.getD p.val 0).testBit q.val = false
    simpa only [zeroEntry, Bool.not_eq_true'] using h

/-- After designating any one rectangle, another member still fits into a legal six by six. -/
theorem anotherOval {k : Nat} (L : Fin k → Box) (size : k ≤ 13) (ok : ∀ i, legal (L i))
    (cv : ∀ p q, bit p q = false → ∃ i, hit (L i) p q) (a : Fin k) :
    ∃ i, i ≠ a ∧ ∃ h : H, fits (L i) (oval h) := by
  classical
  by_contra! none
  have sub : univ.filter (fun i => 28 < area (L i)) ⊆ {a} := by
    intro i hi
    by_contra ih
    have ne : i ≠ a := by simpa using ih
    have small := exceptionalArea (ok i) (none i ne)
    have lg := (mem_filter.mp hi).2
    omega
  have cap := card_le_card sub
  simp only [card_singleton] at cap
  have := twoLarge L size ok cv
  omega

/-- Two designated positions leave at most five missing units of area among the other boxes. -/
theorem twoOvalDeficit {k : Nat} (L : Fin k → Box) (size : k ≤ 13) (ok : ∀ i, legal (L i))
    (cv : ∀ p q, bit p q = false → ∃ i, hit (L i) p q)
    (S : Finset (Fin k)) (two : S.card ≤ 2)
    (other : ∀ i ∉ S, ∀ h : H, ¬fits (L i) (oval h)) :
    (∑ i, if i ∈ S then 0 else 28 - area (L i)) ≤ 5 := by
  classical
  let deficit := fun i => if i ∈ S then 0 else 28 - area (L i)
  have lo := rankArea (fun i => (L i).1) (fun i => (L i).2)
    (fun i p q hr hc => by unfold zeroEntry; rw [show (Checkpoint141.incidence.getD p.val 0).testBit q.val = false
      from ok i p hr q hc]; rfl)
    (fun p q h => cv p q (by
      change (Checkpoint141.incidence.getD p.val 0).testBit q.val = false
      simpa only [zeroEntry, Bool.not_eq_true'] using h))
  have per (i : Fin k) : area (L i) + deficit i ≤ 28 + (if i ∈ S then 8 else 0) := by
    by_cases hi : i ∈ S
    · have bound := oneArea (L i).1 (L i).2 (fun p hp q hq => by
        unfold zeroEntry
        rw [show (Checkpoint141.incidence.getD p.val 0).testBit q.val = false from ok i p hp q hq]
        rfl)
      simpa only [deficit,hi,ite_true,Nat.add_zero,area] using bound
    · have bound := exceptionalArea (ok i) (other i hi)
      simp only [deficit,hi,ite_false,Nat.add_zero]
      omega
  have cap := sum_le_sum (s := univ) (fun i _ => per i)
  have extra : (∑ i : Fin k, if i ∈ S then 8 else 0) = S.card * 8 := by simp
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,extra] at cap
  change 2184 ≤ 5*(∑ i, area (L i)) + 24*k at lo
  change (∑ i, deficit i) ≤ 5
  omega

/-- Among the eleven exceptional companions of two maximum rectangles, at least six attain area 28. -/
theorem sixFullCompanions (L : Fin 13 → Box) (ok : ∀ i, legal (L i))
    (cv : ∀ p q, bit p q = false → ∃ i, hit (L i) p q)
    (S : Finset (Fin 13)) (two : S.card = 2)
    (other : ∀ i ∉ S, ∀ h : H, ¬fits (L i) (oval h)) :
    6 ≤ (univ.filter (fun i => i ∉ S ∧ area (L i) = 28)).card := by
  classical
  let full := univ.filter fun i => i ∉ S ∧ area (L i) = 28
  let loss := fun i => if i ∈ S then 0 else 28 - area (L i)
  have cap := twoOvalDeficit L (by decide) ok cv S two.le other
  change (∑ i, loss i) ≤ 5 at cap
  have per (i : Fin 13) : 1 ≤ (if i ∈ S then 1 else 0) + (if i ∈ full then 1 else 0) + loss i := by
    by_cases hi : i ∈ S
    · simp [full,loss,hi]
    · have small := exceptionalArea (ok i) (other i hi)
      by_cases eq : area (L i) = 28
      · simp [full,loss,hi,eq]
      · simp [full,loss,hi,eq]; omega
  have count := sum_le_sum (s := univ) (fun i _ => per i)
  have a : (∑ i : Fin 13, if i ∈ S then 1 else 0) = S.card := by simp
  have b : (∑ i : Fin 13, if i ∈ full then 1 else 0) = full.card := by simp
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_add_distrib,a,b,two] at count
  change 6 ≤ full.card
  omega

#print axioms sixFullCompanions
#print axioms twoOvalDeficit
#print axioms exceptionalArea
#print axioms twoLarge
#print axioms anotherOval
end Checkpoint141.Geometry
