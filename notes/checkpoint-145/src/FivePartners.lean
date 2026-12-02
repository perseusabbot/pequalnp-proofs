import QuartetDescent
import PackedBounds

namespace Checkpoint145.Descent
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint143.Seven

private theorem bounded (S : Finset H) (f : H → Nat) (d : Nat) (cap : ∀ x ∈ S, f x ≤ d) :
    ∑ x ∈ S, f x ≤ S.card*d := by
  calc
    _ ≤ ∑ _x ∈ S, d := sum_le_sum cap
    _ = _ := by simp

private theorem oneBound (S : Finset H) (size : S.card ≤ 5) (f : H → Nat) (h : H) (mem : h ∈ S)
    (d : Nat) (cap : ∀ x ∈ S, x ≠ h → f x ≤ d) : ∑ x ∈ S, f x ≤ f h+4*d := by
  have small : (S.erase h).card ≤ 4 := by rw [card_erase_of_mem mem]; omega
  have tail := (bounded (S.erase h) f d (fun x hx => cap x (mem_erase.mp hx).2 (mem_erase.mp hx).1)).trans
    (Nat.mul_le_mul_right d small)
  rw [←add_sum_erase S f mem]
  omega

/-- In a minimal quartet, first-weight loads constrain all four partners of a heaviest
    fifth label. The second weight may use a different bound for each heaviest label. -/
theorem excludeFive {k : K} (c : Candidate 5 4 k) (ok : H → Prop)
    (allowed : ∀ h ∈ extra c, ok h) (p : Measure (marks k)) (pos : 4*p.cap < p.mass)
    (split : ∀ h, ok h → 4*p.cap + 5*p.load h < p.mass ∨
       ∃ (m : Measure (marks k)) (u : Nat), 4*m.cap+m.load h+4*u < m.mass ∧
         ∀ x, ok x → x ≠ h → p.mass-4*p.cap-4*p.load h ≤ p.load x →
           p.load x ≤ p.load h → m.load x ≤ u) : False := by
  classical
  let S := extra c
  have size : S.card ≤ 5 := (extraCounts c).1
  have need (m : Measure (marks k)) : m.mass ≤ 4*m.cap+∑ x ∈ S, m.load x :=
    (supply c m).trans (Nat.add_le_add_right (Nat.mul_le_mul_right m.cap c.otherCount) _)
  by_cases ne : S.Nonempty
  · obtain ⟨h,mem,heavy⟩ := exists_max_image S p.load ne
    rcases split h (allowed h mem) with first | ⟨m,u,last,limit⟩
    · have b := (bounded S p.load (p.load h) heavy).trans (Nat.mul_le_mul_right _ size)
      have req := need p
      omega
    · have partners (x : H) (hx : x ∈ S) (diff : x ≠ h) : m.load x ≤ u := by
        apply limit x (allowed x hx) diff _ (heavy x hx)
        have b := oneBound S size p.load x hx (p.load h) (fun z hz _ => heavy z hz)
        have req := need p
        omega
      have b := oneBound S size m.load h mem u partners
      have req := need m
      omega
  · have empty : S = ∅ := not_nonempty_iff_eq_empty.mp ne
    have req := need p
    simp [empty] at req
    omega

open Checkpoint144.Packed

/-- Each selected digit marks a label both eligible at the root and above the child cap.
    Such a label must be above the parent interval or be the pivot itself. -/
def window (allow parent child lo hi u : Nat) (h : H) : Bool :=
  let selected := allow &&& atLeast child (u+1) &&& atLeast parent lo
  (selected &&& (atLeast parent (hi+1) ||| (1 <<< (32*h.val+31)))) == selected

theorem windowSound {p c : H → Nat} {allow pr cr lo hi u : Nat} {h x : H}
    (ep : pr = packed p) (ec : cr = packed c) (sp : ∀ y, p y < half) (sc : ∀ y, c y < half)
    (bl : lo ≤ half) (bh : hi < half) (bu : u < half) (test : window allow pr cr lo hi u h = true)
    (member : allow.testBit (32*x.val+31) = true) (diff : x ≠ h)
    (low : lo ≤ p x) (high : p x ≤ hi) : c x ≤ u := by
  by_contra! fail
  have hc := bitAtLeast ec sc (cut := u+1) (by omega) x
  have hl := bitAtLeast ep sp bl x
  have hh := bitAtLeast ep sp (cut := hi+1) (by omega) x
  have bits := congrArg (fun n : Nat => n.testBit (32*x.val+31)) (beq_iff_eq.mp test)
  have left : u+1 ≤ c x := by omega
  have right : ¬ hi+1 ≤ p x := by omega
  have distinct : 32*x.val+31 ≠ 32*h.val+31 := by
    intro eq
    exact diff (Fin.ext (by omega))
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,member,hc,hl,hh,
    left,low,right,Ne.symm distinct,decide_true,decide_false] at bits
  contradiction

#print axioms excludeFive
#print axioms windowSound
end Checkpoint145.Descent
