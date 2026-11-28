import TripleWeights

namespace Checkpoint141.Triples
open Finset PEqualNP.Outside.L_meta_9338

private def pivotWheels : Array (Array Nat) := #[#[0,499914376836453875058434448882565674926621744384931126329779312744296581418370198554302164383272088606490742694608896,874232012488146670185168599096765922176700772055565787660606419968731593692783975827538016521349129561699003351958374,445737853647229816534942645118238831172939872057152218935852880075508567694251865642414936837364239272009654922641408,930872875496260272669584617430000947811830046475180233821859834419630739391239899480627985724270628498852041334456320,0,349695782950102581180805156816264975383996939639216699579883348690183176714291248158616148792229740378950504232256100,0,362006678766058950255011567192994056253338830180237766670004143036620318326354576375360304466559583692044550607995563,1270715254091151174493756404580025252838171353547853132649717801061516079062972127966725383693536791332046895885320957,433422382865242462770372246154086453421257129450968985499439288503485522144186587384368004155334235131604587503943680,1265789453760567082441140285899321866921075793966865545135123707193680341768509212183583038442032259195716444371813104,406335739418826183855137410566294779865245139868710459075644257290738917310243660202941880914234926857668356575068160,1290415735816666769035742073643168960884139664627431683460607997616932041916496307374672709909034395717730807786242528,224101540610411992882589999532123237621743742554946020474508329293031070667260460884823297940294565502507264415629312,1347056983983112090790070876388731126215555021038048919756560194275834984299016297485836683589441307485055036522758144,1292881921591137296754831313463727690842663155389943842592353610098522868012653758851614606471268784401354001370578944,0,965353961633763725702396289887013833570117861945303025671016498143783600900460509640586121372376131948690880496926720,1406161191042726003919080466091337899368208724533651445753669815176235603348648633655455467411814851479647681014398976,0],#[0,4697085165564754352066390639760956777266858372408086585021572759598747474669744470491806609506805875250036737,8958978968743809417851239470979608110936848397079632921265727823720951829992590485058365912839752777729,2462625387283613929736151223163371155062306347653434673360914367035707295129211605898272014493135076711522656845825,2462630084368779494490535882005301221551366177800466251674350253145270118227418646674540028062835729215944057159681,0,2462630084368779477402639594700186085513515237293897082934914366920197048047863423739572835316609089432114270568449,0,2462625387283613946824047510530651695651380617998067476445861893999356459692501958637436061943102701089108999012353,4697094124526635166995803423466367654063913660145559555326691216818384855633346243045653676945575357443997696,2462625387283613946824080103044107761448636961440085035291073909832017903483515246103231606170906057121860497178625,2462630084368779494490535882067466744673688887081673146430960782488091449027399392067807549013900266744762949697536,2462630084359820515521792072649615623774034814838171191639166700251171760148053752688401761153387241332223342804993,2462630084368779494490535882005301221551592334224757884868536915225370920799104424194373985345438068281955200270336,2462630084359820515521824665225236975551641266393478197636208846428592295184340987130598651742204634467972824432641,2462630084368779494490503289491845274325209212507514513217006409786526480168330391039314011122018211076347743174656,2462630084359820498433928377795790911840244286767638499794650784135811093313691536035874008384161208368663095148544,0,2462630084359820498433928377857956316391241460612769647620386005495269333047211362005368713068509488756776597716993,4697085165564754384658966261112734157561989387780889440505670079331212076126666912653275338536982830980792320,0]]

private def pivotQuick (v : Fin 2) (p q : V) : Nat :=
  let x := (pivotWheels[v.val]!)[(q-p).val]!
  ((x ||| (x <<< 399)) >>> (19*p.val)) % (1 <<< 399)

set_option maxHeartbeats 0 in
private theorem pivotWords : ∀ (v : Fin 2) (p q : V), pivotQuick v p q =
    encode 524288 21 (fun j => tWeight (parent v) (p+Fin.ofNat 21 j) (q+Fin.ofNat 21 j)) := by decide +kernel

private theorem readShift (v : Fin 2) (o : O) (s : V) :
    component 524288 s.val (tally (tile o 0) (pivotQuick v)) = tally (tile o s) (tWeight (parent v)) := by
  let w := tWeight (parent v)
  let f := fun j => tally (tile o (Fin.ofNat 21 j)) w
  have packed : encode 524288 21 f = tally (tile o 0) (pivotQuick v) := by
    simp only [f,tallyShift o _ w,encodeTally]
    exact congrArg (tally (tile o 0)) (funext fun p => funext fun q => (pivotWords v p q).symm)
  have bound (j : Nat) (_ : j < 21) : f j < 524288 := by
    have h := tBlockBound (tile o (Fin.ofNat 21 j)) (parent v).isLt
    rw [tSameComponents (parent v)] at h
    change tally (tile o (Fin.ofNat 21 j)) (tWeight (parent v)) < 524288
    omega
  have rd := readDigit 524288 21 f bound s.isLt
  rw [packed] at rd
  simpa only [f,Fin.ofNat_val_eq_self] using rd

private def touches (o : O) (v : Fin 2) (s : V) :=
  (rm o).testBit ((pivot v).1 - s).val && (cm o).testBit ((pivot v).2 - s).val

private theorem touchSpec (o : O) (v : Fin 2) (s : V) :
    touches o v s = true ↔ hit (tile o s) (pivot v).1 (pivot v).2 := by
  simp only [touches,hit,tile,memSide,Bool.and_eq_true]

private def testAt (o : O) (all : Nat) (v : Fin 2) (s : V) :=
  !(touches o v s) || decide (component 524288 s.val all < minimumLoad v) ||
    (children v).any (fun k => decide (tile o s = extra k))

private def routeTest (i : Nat) : Bool :=
  let o : O := Fin.ofNat 1205 i
  (ovalType o).isSome || (List.finRange 2).all (fun v =>
    (List.finRange 21).all (testAt o (tally (tile o 0) (pivotQuick v)) v))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice0 : ValidOn routeTest 0 32 := scanned _ 0 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice32 : ValidOn routeTest 32 64 := scanned _ 32 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice64 : ValidOn routeTest 64 96 := scanned _ 64 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice96 : ValidOn routeTest 96 128 := scanned _ 96 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice128 : ValidOn routeTest 128 160 := scanned _ 128 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice160 : ValidOn routeTest 160 192 := scanned _ 160 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice192 : ValidOn routeTest 192 224 := scanned _ 192 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice224 : ValidOn routeTest 224 256 := scanned _ 224 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice256 : ValidOn routeTest 256 288 := scanned _ 256 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice288 : ValidOn routeTest 288 320 := scanned _ 288 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice320 : ValidOn routeTest 320 352 := scanned _ 320 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice352 : ValidOn routeTest 352 384 := scanned _ 352 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice384 : ValidOn routeTest 384 416 := scanned _ 384 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice416 : ValidOn routeTest 416 448 := scanned _ 416 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice448 : ValidOn routeTest 448 480 := scanned _ 448 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice480 : ValidOn routeTest 480 512 := scanned _ 480 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice512 : ValidOn routeTest 512 544 := scanned _ 512 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice544 : ValidOn routeTest 544 576 := scanned _ 544 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice576 : ValidOn routeTest 576 608 := scanned _ 576 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice608 : ValidOn routeTest 608 640 := scanned _ 608 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice640 : ValidOn routeTest 640 672 := scanned _ 640 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice672 : ValidOn routeTest 672 704 := scanned _ 672 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice704 : ValidOn routeTest 704 736 := scanned _ 704 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice736 : ValidOn routeTest 736 768 := scanned _ 736 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice768 : ValidOn routeTest 768 800 := scanned _ 768 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice800 : ValidOn routeTest 800 832 := scanned _ 800 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice832 : ValidOn routeTest 832 864 := scanned _ 832 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice864 : ValidOn routeTest 864 896 := scanned _ 864 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice896 : ValidOn routeTest 896 928 := scanned _ 896 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice928 : ValidOn routeTest 928 960 := scanned _ 928 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice960 : ValidOn routeTest 960 992 := scanned _ 960 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice992 : ValidOn routeTest 992 1024 := scanned _ 992 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice1024 : ValidOn routeTest 1024 1056 := scanned _ 1024 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice1056 : ValidOn routeTest 1056 1088 := scanned _ 1056 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice1088 : ValidOn routeTest 1088 1120 := scanned _ 1088 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice1120 : ValidOn routeTest 1120 1152 := scanned _ 1120 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice1152 : ValidOn routeTest 1152 1184 := scanned _ 1152 32 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem routeSlice1184 : ValidOn routeTest 1184 1205 := scanned _ 1184 21 (by decide +kernel)

private theorem routeSliceAll : ValidOn routeTest 0 1205 := (combine (combine (combine (combine (combine routeSlice0 routeSlice32) (combine routeSlice64 routeSlice96)) (combine (combine routeSlice128 routeSlice160) (combine routeSlice192 (combine routeSlice224 routeSlice256)))) (combine (combine (combine routeSlice288 routeSlice320) (combine routeSlice352 (combine routeSlice384 routeSlice416))) (combine (combine routeSlice448 routeSlice480) (combine routeSlice512 (combine routeSlice544 routeSlice576))))) (combine (combine (combine (combine routeSlice608 routeSlice640) (combine routeSlice672 routeSlice704)) (combine (combine routeSlice736 routeSlice768) (combine routeSlice800 (combine routeSlice832 routeSlice864)))) (combine (combine (combine routeSlice896 routeSlice928) (combine routeSlice960 (combine routeSlice992 routeSlice1024))) (combine (combine routeSlice1056 routeSlice1088) (combine routeSlice1120 (combine routeSlice1152 routeSlice1184))))))


theorem eligiblePivot (o : O) (s : V) (v : Fin 2) (ordinary : ovalType o = none)
    (touch : hit (tile o s) (pivot v).1 (pivot v).2)
    (heavy : minimumLoad v ≤ tally (tile o s) (tWeight (parent v))) :
    ∃ k ∈ children v, tile o s = extra k := by
  have checked := routeSliceAll o.val (by omega) o.isLt
  simp only [routeTest,Fin.ofNat_val_eq_self,ordinary,Option.isSome_none,Bool.false_or] at checked
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked v (List.mem_finRange v)) s (List.mem_finRange s)
  simpa [testAt,(touchSpec _ _ _).mpr touch,readShift,Nat.not_lt.mpr heavy] using h

#print axioms eligiblePivot
end Checkpoint141.Triples
