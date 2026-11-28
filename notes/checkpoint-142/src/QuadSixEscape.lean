import QuadSixWeights
import QuadMotion

namespace Checkpoint142.QuadSix
open PEqualNP.Outside.L_meta_9338 Checkpoint142.QuadSymmetry Checkpoint142.Quad

private def exceptional (i : Fin 2) : Fin 235 := if i = 0 then 159 else 229
private def alternates : Array (Array (Fin 235 × H × List (Fin 10))) := #[
  #[(30,142,[2,6,6,2,1]),(56,51,[2,2,0,4,7]),(30,115,[6,8,2,8,9]),(69,98,[7,7,3,6,2]),(0,0,[]),(146,20,[4,1,4,6,0]),(81,62,[3,4,2,6,4,3]),(160,4,[]),(30,142,[6,6,0,3]),(143,20,[]),(69,98,[2,6,7,5]),(30,115,[6,7,9,8]),(146,20,[]),(61,113,[9,7,7,2,4]),(29,142,[6,6,0,3]),(0,0,[]),(160,4,[4,1,4,6,0]),(55,82,[9,6,7,5,4]),(29,115,[6,7,9,8]),(69,111,[9,1,4,4,2]),(0,0,[]),(31,142,[6,6,0,3]),(55,82,[7,9,3,6,7,2]),(92,98,[2,6,7,5]),(0,0,[]),(146,20,[7,7,7,8]),(81,62,[4,7,4,5]),(61,113,[6,4,6,8,9]),(56,51,[4,8,8,2,7]),(92,98,[8,6,3,5,4,1]),(146,20,[8,3,1]),(160,4,[8,3,1]),(30,142,[5,7,6,0,6]),(69,111,[2,0,9,3,0]),(33,115,[6,7,9,8]),(31,142,[6,3,0,1,0]),(28,115,[6,7,9,8]),(55,82,[8,8,5,1,9]),(163,134,[2,7,4,8,6]),(201,52,[4,1,8]),(148,140,[9,5,6,8,6,0]),(33,115,[9,5,0,0]),(148,63,[2,5,4,4,8]),(92,82,[3,9,2,3,4]),(77,47,[2,6,5,7,3]),(201,92,[0,1,2,0]),(163,111,[9,5,3,7,8,6]),(55,98,[8,2,3,1]),(70,47,[2,6,5,7,3]),(81,161,[0,4,3,7,9]),(69,47,[6,0,0,2]),(30,115,[9,5,0,0]),(31,115,[1,0,2,9,2]),(28,115,[1,0,2,9,2]),(33,154,[7,6,9,2]),(81,62,[6,4,0,1,6]),(148,140,[3,7,9,4,2]),(81,62,[9,0,9,4,6,0]),(33,142,[6,6,0,3]),(28,142,[6,6,0,3]),(33,142,[6,3,0,1,0]),(61,51,[2,2,0,4,7]),(30,115,[0,4,9,0,6]),(70,47,[6,2,1,6]),(77,47,[6,2,1,6]),(81,161,[0,0,8,9,6]),(92,98,[8,2,3,1]),(148,63,[4,0,5,4,4]),(69,98,[8,2,3,1]),(55,98,[8,8,4,6,1]),(81,62,[7,0,2,8,6]),(28,142,[6,3,0,1,0]),(143,20,[7,7,7,8]),(31,115,[6,7,9,8]),(28,115,[8,9,5,8,7]),(92,82,[9,5,3,2,0,2]),(163,134,[4,2,4,0,6]),(31,115,[6,7,8,8,9]),(143,78,[1,0,3,9,0]),(28,142,[5,6,4,2,3]),(77,111,[9,1,4,4,2]),(146,78,[9,6,6,1,1,2]),(81,161,[1,2,0,9,7,0]),(201,52,[2,7,1]),(30,115,[1,0,2,9,2]),(143,159,[3,0,8,6,9]),(31,115,[9,5,0,0]),(92,82,[1,8,3,2,9]),(55,82,[2,7,9,0,0]),(201,88,[7,8,8,2]),(81,161,[8,2,2,9,3]),(70,47,[6,0,0,2]),(31,115,[2,9,2,1,8]),(77,47,[6,0,0,2]),(28,142,[3,3,0,2,6]),(163,134,[3,1,5,1,6]),(69,47,[2,6,5,7,3]),(81,62,[3,3,0,1,4]),(56,51,[1,6,4,8,7]),(28,115,[9,5,0,0]),(201,22,[0,2,8,0]),(61,51,[4,8,8,2,7]),(28,142,[2,6,6,2,1]),(33,115,[1,0,2,9,2]),(61,51,[9,4,2,2,9,0]),(160,145,[3,4,9,3,2]),(61,113,[4,9,4,5,4,1]),(163,111,[8,4,5,9,8]),(214,57,[6,9,8,2,7]),(214,130,[0,0,8,5,8]),(61,113,[6,0,8,9,7,5]),(163,134,[8,7,6,4,7]),(146,78,[2,9,3,8,5]),(28,142,[5,7,6,0,6]),(201,92,[5,6,5,7]),(56,113,[1,3,3,9,6]),(143,78,[4,5,6,2,2]),(77,111,[2,2,6,9,4]),(92,82,[9,6,7,5,4]),(61,51,[2,5,9,3,9]),(69,47,[6,2,1,6]),(148,63,[2,6,5,7,3,0]),(31,115,[0,4,9,0,6]),(214,57,[6,2,8,9]),(163,134,[6,2,7,2,4]),(163,111,[4,9,7,6]),(55,98,[2,6,7,5]),(33,154,[4,9,6]),(160,4,[4,2,5,7,1]),(70,111,[9,1,4,4,2]),(81,62,[0,4,4,1]),(28,142,[8,8,0,7,6]),(28,142,[0,1,4,0,0]),(160,4,[7,7,7,8]),(28,142,[5,6,4,7,3]),(201,92,[6,5,7,0,5]),(33,154,[7,9,3,4]),(81,62,[1,7,0,7,0]),(55,98,[6,0,8,4,1]),(70,51,[3,5,4,1,1]),(201,88,[7,2,5,2,1]),(148,140,[8,6,9,6,4,3]),(220,93,[7,1,7,4,0]),(220,26,[6,5,8,3,9]),(148,140,[1,0,9,5,1]),(143,78,[0,3,3,2]),(31,115,[0,9,1,4,4]),(61,113,[6,9,3,2,0]),(160,145,[3,9,1,0,2]),(214,57,[3,8,9,5,3]),(61,51,[2,7,6,2,6]),(92,82,[2,7,9,0,0]),(61,113,[6,4,5,9,1,6]),(163,111,[2,0,3,9]),(163,111,[6,0,9,7,0]),(214,57,[0,3,6,9,1]),(143,78,[8,7,4,7,0]),(77,111,[2,0,9,3,0]),(148,140,[0,9,3,8,4]),(201,52,[0,3]),(220,93,[0,8,3,2,0]),(28,142,[0,2,6,3,1]),(31,115,[2,5,7,8,9]),(163,111,[0,9,7,3,7]),(214,130,[2,0,6,8]),(61,51,[3,5,4,1,1]),(214,130,[0,0,5]),(160,145,[9,7,5,6,2])],
  #[(226,3,[]),(227,3,[]),(228,3,[]),(0,0,[]),(227,98,[6,6,7]),(227,87,[3,9,7,4,0]),(165,142,[9,0,7,2,3]),(226,134,[5,9,4,3,4,0]),(124,82,[3,6,4,6,2]),(226,165,[1,6,9,6,4,0]),(228,134,[5,9,4,3,4,0]),(228,133,[2,1,0]),(226,158,[7,1,9,2,2]),(119,153,[8,8,4,6,7]),(226,134,[4,2,0,0]),(226,133,[2,1,0]),(227,151,[4,3,0,8,0]),(42,154,[0,5,7,5]),(227,20,[6,5,4,5]),(15,155,[9,6,9,3,0]),(73,155,[4,4,2,7,5,2]),(124,82,[1,0,4,9,3,3]),(26,83,[7,3,1,0,9,1]),(226,8,[5,9,2,0,8]),(28,155,[2,4,6,5,5]),(80,162,[3,0,1,9,6]),(227,129,[5,9,6,4,2]),(44,155,[6,3,6,9]),(226,151,[4,3,0,8,0]),(163,142,[3,5,1,5]),(156,81,[3,7,9,1,6,1]),(228,89,[0,2,2,4,5]),(226,56,[3,3,1,3,3]),(227,167,[6,6,5,7]),(228,30,[1,2,4,8,9]),(0,0,[]),(228,151,[4,3,0,8,0]),(133,115,[9,7,9,8,3]),(227,156,[7,9,7,8,6]),(0,0,[]),(127,164,[1,5,7,2,2]),(227,134,[4,2,0,0]),(226,108,[4,0,7,7]),(157,109,[5,2,7,9]),(137,81,[1,1,6,9,5]),(205,107,[0,8,7,4,1]),(226,87,[3,9,7,4,0]),(226,75,[0,6,0,3,3,2]),(226,137,[7,2,7,7,2]),(226,87,[4,8,6,1,3]),(226,22,[7,2,1,7,0]),(113,83,[7,2,2,7,6]),(228,61,[5,1,1,3,7]),(227,108,[9,6,4,2,5]),(61,153,[9,8,1,8,2,2]),(226,158,[1,6,3,6,5]),(137,146,[6,6,4,1,4]),(0,0,[]),(226,160,[4,0,7,5,7]),(226,20,[6,5,4,5]),(226,137,[4,4,0,9,7,4]),(49,166,[5,2,7,2,9,8]),(226,94,[9,6,0,9,1]),(71,155,[3,5,9,8,2]),(226,156,[7,9,7,8,6]),(226,21,[6,3,8,9,3]),(228,98,[7,1,9,1,0]),(204,151,[5,8,9,7]),(41,115,[3,3,3,6]),(227,112,[8,6,2,0]),(226,90,[6,6,7,2,1,0]),(131,152,[1,8,4,3,4,1]),(227,94,[9,6,0,9,1]),(118,163,[6,7,4,7]),(226,167,[6,6,5,7]),(61,162,[5,6,4,8,8]),(226,98,[6,6,7]),(227,164,[5,0,2,2,4]),(226,112,[8,6,2,0]),(226,131,[4,8,2,4,0]),(228,112,[8,6,2,0]),(42,115,[3,3,3,6]),(227,133,[2,1,0]),(226,61,[5,1,1,3,7]),(226,3,[9,3,2,0,5,0]),(28,155,[6,3,6,9]),(59,162,[3,0,1,4,1]),(152,109,[2,6,0,4,2]),(123,164,[6,2,0,4,6]),(163,81,[2,2,8,0]),(154,109,[7,1,0,3,5]),(226,115,[2,7,3,9,4,1]),(197,167,[4,0,5,6,8]),(203,167,[7,9,7,1,2]),(152,79,[4,2,1,1]),(226,30,[1,2,4,8,9]),(228,134,[4,2,0,0]),(206,114,[1,2,3,3,1]),(126,166,[5,4,9,2,5]),(213,106,[6,5,5,6]),(207,165,[9,4,5,5,5]),(165,165,[3,4,8,9,1,2]),(205,114,[4,6,0,0,0]),(228,158,[7,1,9,2,2]),(228,101,[5,9,1,0,3,0]),(228,142,[5,2,9,3,4]),(205,111,[5,6,0,3,3]),(228,54,[7,8,7,1,7]),(178,154,[2,4,9,8,9]),(170,142,[6,2,6,2,5]),(207,110,[4,5,3,3,7]),(228,100,[5,5,6,5,4]),(118,154,[7,5,8,7]),(228,164,[6,2,9,7]),(160,167,[4,0,5,6,8]),(207,110,[0,5,7,2,2]),(178,112,[7,3,7,1]),(157,154,[6,4,9,2,8]),(61,154,[8,9,4,5,6,1]),(213,113,[2,2,3,8,0,1]),(228,56,[3,3,1,3,3]),(49,83,[7,2,2,7,6]),(126,164,[1,5,7,2,2]),(226,142,[5,2,9,3,4]),(128,164,[0,0,9,3,0]),(228,8,[5,9,2,0,8]),(157,113,[1,9,1,5,1,3]),(79,162,[3,0,1,9,6]),(226,98,[7,1,9,1,0]),(178,154,[7,1,1,2,2]),(228,20,[6,5,4,5]),(131,152,[0,0,1,2,9,4]),(226,108,[9,6,4,2,5]),(26,83,[3,7,6,6,9,1]),(123,164,[1,3,5,9,2,1]),(61,154,[1,4,7,0,9,0]),(28,83,[8,8,6,0,2]),(157,113,[9,6,7,4,7]),(151,146,[9,5,4,0,4]),(228,98,[6,6,7]),(48,83,[7,2,2,7,6]),(228,22,[7,2,1,7,0]),(49,166,[6,2,4,1,2,1]),(226,129,[5,9,6,4,2]),(228,108,[4,0,7,7]),(48,155,[3,5,9,8,2]),(228,137,[7,2,7,7,2]),(226,56,[9,2,0,5,4,2]),(217,106,[4,0,6,4]),(228,131,[4,8,2,4,0]),(126,166,[3,6,1,3,2]),(48,166,[5,5,9,6,6,0]),(204,159,[5,6,8,7,0]),(134,161,[3,1,7,5,2]),(137,81,[3,6,9,0,1]),(212,114,[5,5,2]),(163,81,[7,7,5,9,6]),(228,160,[4,0,7,5,7]),(204,151,[2,9,1,9,1]),(84,83,[0,9,7,4,1]),(205,155,[8,6,4,7,6]),(131,115,[2,3,5,5,9]),(228,129,[5,9,6,4,2]),(226,164,[6,2,9,7]),(163,81,[3,6,9,0,1]),(119,153,[0,9,5,7,6,0]),(228,167,[6,6,5,7]),(165,154,[1,8,8,3,1])]]

private def alternate (i : Fin 2) (h : H) := (alternates[i.val]!)[h.val]!

private def alternateTest (i : Fin 2) (n : Nat) : Bool :=
  let h := Fin.ofNat 168 n
  let a := alternate i h
  decide (h ∈ markedIds (exceptional i)) ||
    ((a.1 != 159) && (a.1 != 229) &&
     (((markedIds (exceptional i) ++ [h]).map (moveBy a.2.2)).toFinset ==
       (markedIds a.1 ++ [a.2.1]).toFinset))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At0 : ValidOn (alternateTest 0) 0 12 := scanned _ 0 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At12 : ValidOn (alternateTest 0) 12 24 := scanned _ 12 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At24 : ValidOn (alternateTest 0) 24 36 := scanned _ 24 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At36 : ValidOn (alternateTest 0) 36 48 := scanned _ 36 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At48 : ValidOn (alternateTest 0) 48 60 := scanned _ 48 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At60 : ValidOn (alternateTest 0) 60 72 := scanned _ 60 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At72 : ValidOn (alternateTest 0) 72 84 := scanned _ 72 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At84 : ValidOn (alternateTest 0) 84 96 := scanned _ 84 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At96 : ValidOn (alternateTest 0) 96 108 := scanned _ 96 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At108 : ValidOn (alternateTest 0) 108 120 := scanned _ 108 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At120 : ValidOn (alternateTest 0) 120 132 := scanned _ 120 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At132 : ValidOn (alternateTest 0) 132 144 := scanned _ 132 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At144 : ValidOn (alternateTest 0) 144 156 := scanned _ 144 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route0At156 : ValidOn (alternateTest 0) 156 168 := scanned _ 156 12 (by decide +kernel)
private theorem all0 : ValidOn (alternateTest 0) 0 168 := (combine (combine (combine route0At0 (combine route0At12 route0At24)) (combine (combine route0At36 route0At48) (combine route0At60 route0At72))) (combine (combine route0At84 (combine route0At96 route0At108)) (combine (combine route0At120 route0At132) (combine route0At144 route0At156))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At0 : ValidOn (alternateTest 1) 0 12 := scanned _ 0 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At12 : ValidOn (alternateTest 1) 12 24 := scanned _ 12 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At24 : ValidOn (alternateTest 1) 24 36 := scanned _ 24 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At36 : ValidOn (alternateTest 1) 36 48 := scanned _ 36 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At48 : ValidOn (alternateTest 1) 48 60 := scanned _ 48 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At60 : ValidOn (alternateTest 1) 60 72 := scanned _ 60 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At72 : ValidOn (alternateTest 1) 72 84 := scanned _ 72 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At84 : ValidOn (alternateTest 1) 84 96 := scanned _ 84 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At96 : ValidOn (alternateTest 1) 96 108 := scanned _ 96 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At108 : ValidOn (alternateTest 1) 108 120 := scanned _ 108 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At120 : ValidOn (alternateTest 1) 120 132 := scanned _ 120 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At132 : ValidOn (alternateTest 1) 132 144 := scanned _ 132 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At144 : ValidOn (alternateTest 1) 144 156 := scanned _ 144 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem route1At156 : ValidOn (alternateTest 1) 156 168 := scanned _ 156 12 (by decide +kernel)
private theorem all1 : ValidOn (alternateTest 1) 0 168 := (combine (combine (combine route1At0 (combine route1At12 route1At24)) (combine (combine route1At36 route1At48) (combine route1At60 route1At72))) (combine (combine route1At84 (combine route1At96 route1At108)) (combine (combine route1At120 route1At132) (combine route1At144 route1At156))))

/-- Every fresh fifth label at either exceptional quartet yields a uniformly
excluded quartet after a board symmetry. Record the fifth image as well. -/
private theorem alternateFacts (i : Fin 2) (h : H) (fresh : h ∉ markedIds (exceptional i)) :
    let a := alternate i h
    (a.1 ≠ 159 ∧ a.1 ≠ 229) ∧
    ((markedIds (exceptional i) ++ [h]).map (moveBy a.2.2)).toFinset =
      (markedIds a.1 ++ [a.2.1]).toFinset := by
  have test : ValidOn (alternateTest i) 0 168 := by
    fin_cases i
    · exact all0
    · exact all1
  simpa [alternateTest,Fin.ofNat_val_eq_self,fresh] using test h.val (by omega) h.isLt

theorem exceptionalRepresentatives (i : Fin 2) (h j : H) (T : Finset Box) (size : T.card ≤ 7)
    (ok : family T) (ex : ∀ r ∈ T, ∀ l : H, ¬fits r (oval l)) :
    ¬covered (markedIds (exceptional i) ++ [h,j]) T := by
  intro cv
  by_cases old : h ∈ markedIds (exceptional i)
  · apply fiveRepresentatives (exceptional i) j T (by omega) ok ex
    apply moreSeeds cv
    intro v hv
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    rcases hv with existing|rfl|rfl
    · exact Or.inl existing
    · exact Or.inl old
    · exact Or.inr rfl
  obtain ⟨good,equal⟩ := alternateFacts i h old
  let a := alternate i h
  obtain ⟨U,ct,fam,exc,hits⟩ := transportBy a.2.2 _ T size ok ex cv
  apply sixRepresentatives a.1 good a.2.1 (moveBy a.2.2 j) U ct fam exc
  apply moreSeeds hits
  intro b hb
  have decompose : markedIds (exceptional i) ++ [h,j] =
      (markedIds (exceptional i) ++ [h]) ++ [j] := by simp
  rw [decompose,List.map_append,List.mem_append] at hb
  rcases hb with inside | last
  · have same : b ∈ markedIds a.1 ++ [a.2.1] :=
      List.mem_toFinset.mp (equal ▸ List.mem_toFinset.mpr inside)
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at same ⊢
    exact same.imp_right Or.inl
  · simp only [List.map_singleton,List.mem_singleton] at last
    simp [last]


#print axioms exceptionalRepresentatives
end Checkpoint142.QuadSix
