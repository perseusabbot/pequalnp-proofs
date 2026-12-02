import HigherQuartets

namespace Checkpoint146
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint143.Seven
open Checkpoint145.Descent (Candidate extra marks supply extraCounts)
open Checkpoint145
open Checkpoint144.Packed (packed half)

/-- With at most q distinct labels, removing any one of them leaves at most q-1. -/
private theorem bounded (S : Finset H) (f : H → Nat) (d : Nat) (cap : ∀ x ∈ S, f x ≤ d) :
    ∑ x ∈ S, f x ≤ S.card*d := by
  calc
    _ ≤ ∑ _x ∈ S, d := sum_le_sum cap
    _ = _ := by simp

private theorem oneBound {q : Nat} (S : Finset H) (size : S.card ≤ q) (f : H → Nat) (h : H)
    (mem : h ∈ S) (d : Nat) (cap : ∀ x ∈ S, x ≠ h → f x ≤ d) :
    ∑ x ∈ S, f x ≤ f h + (q-1)*d := by
  have small : (S.erase h).card ≤ q-1 := by rw [card_erase_of_mem mem]; omega
  have tail := (bounded _ f d (fun x hx => cap x (mem_erase.mp hx).2 (mem_erase.mp hx).1)).trans
    (Nat.mul_le_mul_right d small)
  rw [←add_sum_erase S f mem]
  omega

def refines {k : Fin 235} (q b : Nat) (p : Measure (marks k)) (h : H) : Prop :=
  b*p.cap + q*p.load h < p.mass ∨
  ∃ (m : Measure (marks k)) (u : Nat), b*m.cap + m.load h + (q-1)*u < m.mass ∧
    ∀ x, Moves.permitted k x = true → x ≠ h → p.mass-b*p.cap-(q-1)*p.load h ≤ p.load x →
      p.load x ≤ p.load h → m.load x ≤ u

theorem excludePartners {q b : Nat} {k : Fin 235} (c : Candidate q b k)
    (allowed : ∀ h ∈ extra c, Moves.permitted k h = true) (p : Measure (marks k))
    (pos : b*p.cap < p.mass) (cut : ∀ h, Moves.permitted k h = true → refines q b p h) : False := by
  classical
  let S := extra c
  have size : S.card ≤ q := (extraCounts c).1
  have need (m : Measure (marks k)) : m.mass ≤ b*m.cap + ∑ x ∈ S, m.load x :=
    (supply c m).trans (Nat.add_le_add_right (Nat.mul_le_mul_right m.cap c.otherCount) _)
  by_cases ne : S.Nonempty
  · obtain ⟨h,mem,heavy⟩ := exists_max_image S p.load ne
    rcases cut h (allowed h mem) with direct | ⟨m,u,last,limit⟩
    · have load := (bounded S p.load (p.load h) heavy).trans (Nat.mul_le_mul_right _ size)
      have req := need p
      omega
    · have partners (x : H) (hx : x ∈ S) (diff : x ≠ h) : m.load x ≤ u := by
        apply limit x (allowed x hx) diff _ (heavy x hx)
        have load := oneBound S size p.load x hx (p.load h) (fun z hz _ => heavy z hz)
        have req := need p
        omega
      have load := oneBound S size m.load h mem u partners
      have req := need m
      omega
  · have empty : S = ∅ := not_nonempty_iff_eq_empty.mp ne
    have req := need p
    simp [empty] at req
    omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
structure Weight where
  owner : Fin 235
  measure : Measure (Checkpoint142.Quad.markedIds owner)
  row : Nat
  encoded : row = packed measure.load
  small : ∀ h, measure.load h < half

private def lower (q b : Nat) (p : Weight) (h : H) :=
  p.measure.mass-b*p.measure.cap-(q-1)*p.measure.load h

private def upper (q b : Nat) (m : Weight) (h : H) :=
  (m.measure.mass-1-b*m.measure.cap-m.measure.load h)/(q-1)

private def childTest (k : Fin 235) (q b : Nat) (p m : Weight) (h : H) : Prop :=
  m.owner = k ∧ lower q b p h ≤ half ∧ upper q b m h < half ∧
    b*m.measure.cap + m.measure.load h + (q-1)*upper q b m h < m.measure.mass ∧
    Checkpoint145.Descent.window (Moves.permittedWord k) p.row m.row (lower q b p h)
      (p.measure.load h) (upper q b m h) h = true

private instance (k : Fin 235) (q b : Nat) (p m : Weight) (h : H) :
    Decidable (childTest k q b p m h) := by unfold childTest; infer_instance

private def passes (k : Fin 235) (q b : Nat) (p : Weight) (child : H → Option Weight) (h : H) :=
  if Moves.permitted k h then
    match child h with
    | none => decide (b*p.measure.cap+q*p.measure.load h < p.measure.mass)
    | some m => decide (childTest k q b p m h)
  else true

def test (s : Fin 4) (k : Fin 235) (p : Weight) (child : H → Option Weight) : Bool :=
  Higher.ruled s k || (decide (p.owner = k ∧ (3-s.val)*p.measure.cap < p.measure.mass) &&
    (List.finRange 168).all (passes k (6+s.val) (3-s.val) p child))

private theorem childSound (k : Fin 235) (q b : Nat) (p m : Weight) (h : H)
    (ok : childTest k q b p m h) :
    ∃ (a : Measure (marks k)) (u : Nat), b*a.cap+a.load h+(q-1)*u < a.mass ∧
      ∀ x, Moves.permitted k x = true → x ≠ h → lower q b p h ≤ p.measure.load x →
        p.measure.load x ≤ p.measure.load h → a.load x ≤ u := by
  obtain ⟨eq,bl,bu,gap,window⟩ := ok
  subst k
  refine ⟨m.measure,upper q b m h,gap,?_⟩
  intro x mem diff low high
  exact Checkpoint145.Descent.windowSound p.encoded m.encoded p.small m.small bl (p.small h) bu window
    mem diff low high

private theorem contradictionAt (s : Fin 4) (k : Fin 235) (p : Weight) (child : H → Option Weight)
    (c : Candidate (6+s.val) (3-s.val) k) (keep : Higher.ruled s k = false)
    (allowed : ∀ h ∈ extra c, Moves.permitted k h = true) (ok : test s k p child = true) : False := by
  simp only [test,keep,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨eq,pos⟩,checked⟩ := ok
  subst k
  apply excludePartners c allowed p.measure pos
  intro h mem
  have check := checked h (List.mem_finRange h)
  cases route : child h with
  | none =>
    left
    simpa [passes,mem,route] using check
  | some m =>
    right
    apply childSound _ _ _ p m h
    simpa [passes,mem,route] using check

private theorem allMoves : ValidOn Moves.moveTest 0 235 :=
  combine (combine (combine Moves.moves0 Moves.moves40) Moves.moves80)
    (combine (combine Moves.moves120 Moves.moves160) Moves.moves200)

def Impossible (s : Fin 4) :=
  ¬ ∃ k, Nonempty (Candidate (6+s.val) (3-s.val) k)

/-- The least quartet gives a common interpretation to every eligible label in a row. -/
theorem excludeCount (s : Fin 4) (parent : Fin 235 → Weight) (child : Fin 235 → H → Option Weight)
    (valid : ∀ k, test s k (parent k) (child k) = true) : Impossible s := by
  intro any
  obtain ⟨k,⟨c⟩,keep,minimal⟩ := Higher.remainingLeast s any
  apply contradictionAt s k (parent k) (child k) c keep _ (valid k)
  intro h mem
  cases flag : Moves.permitted k h with
  | true => rfl
  | false =>
    obtain ⟨j,w,lt,sub⟩ := Moves.fromScan k h (allMoves k.val (by omega) k.isLt) flag
    exact False.elim (minimal j lt (c.redirect (mem_sdiff.mp mem).1 w sub))

#print axioms excludePartners
#print axioms excludeCount
end Checkpoint146
