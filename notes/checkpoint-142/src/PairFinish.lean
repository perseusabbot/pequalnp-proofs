import PairRoots
import PairRoutes
import PairMarked
import ReductionPair
import Disjoint

namespace Checkpoint142.Pairs
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint142.Reduction

theorem rootImpossible (j : Root) (T : Finset Box) (budget : T.card ≤ 11)
    (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) : ¬covered (rootMarks j) T := by
  intro cv
  obtain ⟨support,mass,pos,_⟩ := rootFacts j
  obtain ⟨b,hb,large⟩ := heavyCompanion (n := 11) support (by rw [mass]; exact pos) budget cv
  obtain ⟨o,s,sub⟩ := containingTile b.1 b.2 (ok b hb)
  cases h : ovalType o with
  | some i => rw [specialTile h s] at sub; exact ex b hb _ sub
  | none =>
    have heavy : rootTotal j ≤ 11 * tally (tile o s) (rootWeight j) := by
      rw [mass] at large
      exact large.trans (Nat.mul_le_mul_left 11 (tallyMono sub _))
    let c := routeCode j o s
    obtain ⟨marks,box⟩ := routeCorrect j o s (heavyRoute j o s h heavy)
    have transport := follow (markedPath c) (promote (n := 10) hb sub budget ok ex cv)
    change Possible 10 ((rootMarks j).map (travel (markedPath c))) [travelBox (markedPath c) (tile o s)] at transport
    rw [marks,box] at transport
    exact markedImpossible (markedLeaf c) transport

/-- Each of the four pair representatives excludes eleven exceptional companions. -/
theorem pairRepresentatives (i : Fin 4) (T : Finset Box) (budget : T.card ≤ 11)
    (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) : ¬covered (pairMarks i) T := by
  fin_cases i
  · exact rootImpossible 0 T budget ok ex
  · exact rootImpossible 1 T budget ok ex
  · exact rootImpossible 2 T budget ok ex
  · exact Checkpoint140.disjointPairImpossible T budget ok ex

/-- No two distinct maximum rectangles cover the board with at most eleven exceptional companions. -/
theorem noTwoMaxima (a b : H) (ab : a ≠ b) (T : Finset Box) (budget : T.card ≤ 11)
    (ok : family T) (ex : ∀ e ∈ T, ∀ h : H, ¬fits e (oval h)) : ¬covered [a,b] T := by
  intro cv
  obtain ⟨j,U,size,legalU,extra,cu⟩ := pairRepresentative a b ab T budget ok ex cv
  exact pairRepresentatives j U size legalU extra cu

#print axioms rootImpossible
#print axioms pairRepresentatives
#print axioms noTwoMaxima
end Checkpoint142.Pairs
