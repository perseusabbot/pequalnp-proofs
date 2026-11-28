import PairTables
import ReductionAction

namespace Checkpoint142.Pairs
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint142.Reduction

private def routeTest (i : Nat) : Bool :=
  let o : O := Fin.ofNat 1205 i
  (List.finRange 3).all (fun j => (List.finRange 21).all (fun s =>
    let c := routeCode j o s
    c == 0 || (let k := markedLeaf c; let w := markedPath c
               ((rootMarks j).map (travel w) == rootMarks (leafRoot k)) &&
                 (travelBox w (tile o s) == markedBox k))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice0 : ValidOn routeTest 0 16 := scanned _ 0 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice16 : ValidOn routeTest 16 32 := scanned _ 16 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice32 : ValidOn routeTest 32 48 := scanned _ 32 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice48 : ValidOn routeTest 48 64 := scanned _ 48 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice64 : ValidOn routeTest 64 80 := scanned _ 64 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice80 : ValidOn routeTest 80 96 := scanned _ 80 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice96 : ValidOn routeTest 96 112 := scanned _ 96 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice112 : ValidOn routeTest 112 128 := scanned _ 112 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice128 : ValidOn routeTest 128 144 := scanned _ 128 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice144 : ValidOn routeTest 144 160 := scanned _ 144 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice160 : ValidOn routeTest 160 176 := scanned _ 160 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice176 : ValidOn routeTest 176 192 := scanned _ 176 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice192 : ValidOn routeTest 192 208 := scanned _ 192 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice208 : ValidOn routeTest 208 224 := scanned _ 208 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice224 : ValidOn routeTest 224 240 := scanned _ 224 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice240 : ValidOn routeTest 240 256 := scanned _ 240 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice256 : ValidOn routeTest 256 272 := scanned _ 256 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice272 : ValidOn routeTest 272 288 := scanned _ 272 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice288 : ValidOn routeTest 288 304 := scanned _ 288 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice304 : ValidOn routeTest 304 320 := scanned _ 304 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice320 : ValidOn routeTest 320 336 := scanned _ 320 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice336 : ValidOn routeTest 336 352 := scanned _ 336 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice352 : ValidOn routeTest 352 368 := scanned _ 352 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice368 : ValidOn routeTest 368 384 := scanned _ 368 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice384 : ValidOn routeTest 384 400 := scanned _ 384 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice400 : ValidOn routeTest 400 416 := scanned _ 400 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice416 : ValidOn routeTest 416 432 := scanned _ 416 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice432 : ValidOn routeTest 432 448 := scanned _ 432 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice448 : ValidOn routeTest 448 464 := scanned _ 448 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice464 : ValidOn routeTest 464 480 := scanned _ 464 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice480 : ValidOn routeTest 480 496 := scanned _ 480 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice496 : ValidOn routeTest 496 512 := scanned _ 496 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice512 : ValidOn routeTest 512 528 := scanned _ 512 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice528 : ValidOn routeTest 528 544 := scanned _ 528 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice544 : ValidOn routeTest 544 560 := scanned _ 544 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice560 : ValidOn routeTest 560 576 := scanned _ 560 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice576 : ValidOn routeTest 576 592 := scanned _ 576 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice592 : ValidOn routeTest 592 608 := scanned _ 592 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice608 : ValidOn routeTest 608 624 := scanned _ 608 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice624 : ValidOn routeTest 624 640 := scanned _ 624 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice640 : ValidOn routeTest 640 656 := scanned _ 640 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice656 : ValidOn routeTest 656 672 := scanned _ 656 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice672 : ValidOn routeTest 672 688 := scanned _ 672 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice688 : ValidOn routeTest 688 704 := scanned _ 688 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice704 : ValidOn routeTest 704 720 := scanned _ 704 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice720 : ValidOn routeTest 720 736 := scanned _ 720 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice736 : ValidOn routeTest 736 752 := scanned _ 736 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice752 : ValidOn routeTest 752 768 := scanned _ 752 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice768 : ValidOn routeTest 768 784 := scanned _ 768 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice784 : ValidOn routeTest 784 800 := scanned _ 784 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice800 : ValidOn routeTest 800 816 := scanned _ 800 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice816 : ValidOn routeTest 816 832 := scanned _ 816 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice832 : ValidOn routeTest 832 848 := scanned _ 832 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice848 : ValidOn routeTest 848 864 := scanned _ 848 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice864 : ValidOn routeTest 864 880 := scanned _ 864 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice880 : ValidOn routeTest 880 896 := scanned _ 880 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice896 : ValidOn routeTest 896 912 := scanned _ 896 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice912 : ValidOn routeTest 912 928 := scanned _ 912 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice928 : ValidOn routeTest 928 944 := scanned _ 928 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice944 : ValidOn routeTest 944 960 := scanned _ 944 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice960 : ValidOn routeTest 960 976 := scanned _ 960 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice976 : ValidOn routeTest 976 992 := scanned _ 976 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice992 : ValidOn routeTest 992 1008 := scanned _ 992 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1008 : ValidOn routeTest 1008 1024 := scanned _ 1008 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1024 : ValidOn routeTest 1024 1040 := scanned _ 1024 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1040 : ValidOn routeTest 1040 1056 := scanned _ 1040 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1056 : ValidOn routeTest 1056 1072 := scanned _ 1056 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1072 : ValidOn routeTest 1072 1088 := scanned _ 1072 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1088 : ValidOn routeTest 1088 1104 := scanned _ 1088 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1104 : ValidOn routeTest 1104 1120 := scanned _ 1104 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1120 : ValidOn routeTest 1120 1136 := scanned _ 1120 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1136 : ValidOn routeTest 1136 1152 := scanned _ 1136 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1152 : ValidOn routeTest 1152 1168 := scanned _ 1152 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1168 : ValidOn routeTest 1168 1184 := scanned _ 1168 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1184 : ValidOn routeTest 1184 1200 := scanned _ 1184 16 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathSlice1200 : ValidOn routeTest 1200 1205 := scanned _ 1200 5 (by decide +kernel)
private theorem pathSliceAll : ValidOn routeTest 0 1205 := (combine (combine (combine (combine (combine (combine pathSlice0 pathSlice16) (combine pathSlice32 pathSlice48)) (combine (combine pathSlice64 pathSlice80) (combine pathSlice96 (combine pathSlice112 pathSlice128)))) (combine (combine (combine pathSlice144 pathSlice160) (combine pathSlice176 (combine pathSlice192 pathSlice208))) (combine (combine pathSlice224 pathSlice240) (combine pathSlice256 (combine pathSlice272 pathSlice288))))) (combine (combine (combine (combine pathSlice304 pathSlice320) (combine pathSlice336 pathSlice352)) (combine (combine pathSlice368 pathSlice384) (combine pathSlice400 (combine pathSlice416 pathSlice432)))) (combine (combine (combine pathSlice448 pathSlice464) (combine pathSlice480 (combine pathSlice496 pathSlice512))) (combine (combine pathSlice528 pathSlice544) (combine pathSlice560 (combine pathSlice576 pathSlice592)))))) (combine (combine (combine (combine (combine pathSlice608 pathSlice624) (combine pathSlice640 pathSlice656)) (combine (combine pathSlice672 pathSlice688) (combine pathSlice704 (combine pathSlice720 pathSlice736)))) (combine (combine (combine pathSlice752 pathSlice768) (combine pathSlice784 (combine pathSlice800 pathSlice816))) (combine (combine pathSlice832 pathSlice848) (combine pathSlice864 (combine pathSlice880 pathSlice896))))) (combine (combine (combine (combine pathSlice912 pathSlice928) (combine pathSlice944 pathSlice960)) (combine (combine pathSlice976 pathSlice992) (combine pathSlice1008 (combine pathSlice1024 pathSlice1040)))) (combine (combine (combine pathSlice1056 pathSlice1072) (combine pathSlice1088 (combine pathSlice1104 pathSlice1120))) (combine (combine pathSlice1136 pathSlice1152) (combine pathSlice1168 (combine pathSlice1184 pathSlice1200)))))))

theorem routeCorrect (j : Root) (o : O) (s : V) (positive : 0 < routeCode j o s) :
    let c := routeCode j o s
    (rootMarks j).map (travel (markedPath c)) = rootMarks (leafRoot (markedLeaf c)) ∧
      travelBox (markedPath c) (tile o s) = markedBox (markedLeaf c) := by
  have checked := pathSliceAll o.val (by omega) o.isLt
  simp only [routeTest,Fin.ofNat_val_eq_self] at checked
  have yes := List.all_eq_true.mp (List.all_eq_true.mp checked j (List.mem_finRange j)) s (List.mem_finRange s)
  simpa [Nat.ne_of_gt positive] using yes

#print axioms routeCorrect
end Checkpoint142.Pairs
