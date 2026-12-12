import Motions
import PairData

namespace Checkpoint149
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem secondCases (y : Cell) (hy : good y) (ne : y ≠ base) :
    witness base y (avoid base y - 1) := by
  rcases secondReduces y.1 y.2 hy ne with p | p | p | p | p | desc
  · rw [show y = (1,2) from p]; exact oneCrossWitness
  · rw [show y = (17,0) from p]; exact twoCrossWitness
  · rw [show y = (3,4) from p]; exact clearAWitness
  · rw [show y = (8,2) from p]; exact clearBWitness
  · rw [show y = (0,2) from p]; exact singleLineWitness
  · let i := secondChoice y
    let s := secondDown i
    apply liftBack s (secondUp i) (secondDown_valid i) (secondUp_valid i)
      (secondInjective i) (secondRestore i)
    rw [show s.map base = base from fixes i]
    have ok : good (s.map y) := ((secondDown_valid i) y.1 y.2).trans hy
    have different : s.map y ≠ base := by
      intro eq
      apply ne
      have h : s.map y = s.map base := eq.trans (fixes i).symm
      exact ((secondRestore i y.1 y.2).symm.trans (congrArg (secondUp i).map h)).trans
        (secondRestore i 0 1)
    exact secondCases (s.map y) ok different
termination_by secondCost y
decreasing_by exact desc

theorem allCases (x y : Cell) (hx : good x) (hy : good y) (ne : y ≠ x) :
    witness x y (avoid x y - 1) := by
  rcases firstReduces x.1 x.2 hx with p | desc
  · have px : x = base := p
    subst x
    exact secondCases y hy ne
  · let i := firstChoice x
    let s := firstDown i
    apply liftBack s (firstUp i) (firstDown_valid i) (firstUp_valid i)
      (firstInjective i) (firstRestore i)
    have ok₁ : good (s.map x) := ((firstDown_valid i) x.1 x.2).trans hx
    have ok₂ : good (s.map y) := ((firstDown_valid i) y.1 y.2).trans hy
    have different : s.map y ≠ s.map x := by
      intro eq
      apply ne
      exact ((firstRestore i y.1 y.2).symm.trans (congrArg (firstUp i).map eq)).trans
        (firstRestore i x.1 x.2)
    exact allCases (s.map x) (s.map y) ok₁ ok₂ different
termination_by firstCost x
decreasing_by exact desc

/-- Any legal cover needs at least 5, 4 or 6 members missing both cells.
These count positions in the list, without any assumption of maximality. -/
theorem pairBound (bs : List Box) (legal : Legal bs) (cover : Covers bs)
    (x y : Cell) (hx : good x) (hy : good y) (ne : y ≠ x) :
    (bs.filter (touches x y)).length + avoid x y ≤ bs.length := by
  have miss := misses (allCases x y hx hy ne) bs legal cover
  have whole := partition (touches x y) bs
  omega

def count (bs : List Box) (x : Cell) := (bs.filter (fun b => containsCell b x)).length

theorem incompatible (bs : List Box) (legal : Legal bs) {x y : Cell}
    (bad : together x y = false) :
    count bs x + count bs y = (bs.filter (touches x y)).length := by
  unfold count
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have tail : Legal bs := fun a h => legal a (by simp [h])
    specialize ih tail
    have never (hx : containsCell b x) (hy : containsCell b y) : False := by
      have := common (legal b (by simp)) hx hy
      simp [bad] at this
    cases hx : containsCell b x <;> cases hy : containsCell b y <;>
      simp [touches,hx,hy] at ih ⊢ <;> first | omega | exact False.elim (never hx hy)

/-- The stronger sum bound when exactly one of the two crossed entries is forbidden. -/
theorem oneForbidden (bs : List Box) (legal : Legal bs) (cover : Covers bs)
    (x y : Cell) (hx : good x) (hy : good y) (one : across x y ≠ across y x) :
    count bs x + count bs y + 6 ≤ bs.length := by
  have nr : x.1 ≠ y.1 := by
    intro eq
    exact one ((show across x y = false by unfold across; rw [eq]; exact hy).trans
      (show across y x = false by unfold across; rw [← eq]; exact hx).symm)
  have nc : x.2 ≠ y.2 := by
    intro eq
    exact one ((show across x y = false by unfold across; rw [← eq]; exact hx).trans
      (show across y x = false by unfold across; rw [eq]; exact hy).symm)
  have ne : y ≠ x := fun eq => nr (congrArg Prod.fst eq.symm)
  have bad : together x y = false := by
    unfold together
    cases a : across x y <;> cases b : across y x <;> simp [a,b] at one ⊢
  have cost : avoid x y = 6 := by
    unfold avoid
    cases a : across x y <;> cases b : across y x <;> simp [nr,nc,a,b] at one ⊢
  rw [incompatible bs legal bad,← cost]
  exact pairBound bs legal cover x y hx hy ne

#print axioms pairBound
#print axioms oneForbidden
end Checkpoint149
