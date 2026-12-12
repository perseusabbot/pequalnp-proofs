import Motions
import PeakData
import PairBounds

namespace Checkpoint149
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- No rectangle containing x can contain any of the cells used by this witness. -/
theorem singleCase (x : Cell) (hx : good x) : witness x x 7 := by
  rcases firstReduces x.1 x.2 hx with p | desc
  · rw [show x = base from p]
    exact peakWitness
  · let i := firstChoice x
    let s := firstDown i
    have sub := move (firstUp_valid i) (singleCase ((firstDown (firstChoice x)).map x) (((firstDown_valid (firstChoice x)) x.1 x.2).trans hx))
    rw [show (firstUp i).map (s.map x) = x from firstRestore i x.1 x.2] at sub
    exact sub
termination_by firstCost x
decreasing_by exact desc

/-- Eight list positions miss a prescribed zero in every cover. -/
theorem singleBound (bs : List Box) (legal : Legal bs) (cover : Covers bs)
    (x : Cell) (hx : good x) : count bs x + 8 ≤ bs.length := by
  have miss := misses (singleCase x hx) bs legal cover
  have both := partition (touches x x) bs
  have eq : touches x x = (fun b => containsCell b x) := by funext b; simp [touches]
  unfold count
  rw [eq] at miss both
  omega

theorem fourteenAtMostSix (bs : List Box) (legal : Legal bs) (cover : Covers bs)
    (length : bs.length ≤ 14) (x : Cell) (hx : good x) : count bs x ≤ 6 := by
  have := singleBound bs legal cover x hx
  omega

/-- Every zero with a one-cross conflict against a sixfold hit is hit at most twice. -/
theorem sixLimitsNeighbor (bs : List Box) (legal : Legal bs) (cover : Covers bs)
    (length : bs.length ≤ 14) (x y : Cell) (hx : good x) (hy : good y)
    (one : across x y ≠ across y x) (six : 6 ≤ count bs x) : count bs y ≤ 2 := by
  have := oneForbidden bs legal cover x y hx hy one
  omega

#print axioms singleBound
#print axioms fourteenAtMostSix
#print axioms sixLimitsNeighbor
end Checkpoint149
