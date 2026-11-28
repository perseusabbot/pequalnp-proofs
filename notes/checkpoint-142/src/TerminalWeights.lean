import PairCover

/- Fourteen finite certificates for the residual families of the maximum-rectangle search.
   Their measures use one unsigned byte per family and zero weight outside legal cells. -/
namespace Checkpoint142.Terminals
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint142.Pairs

abbrev Case := Fin 14
def diagonals : Array Nat := #[0,3742053873939315402216450997328066893388422067796304060111128510291315883325229146728750233676673181370333748615931020088878198461549129362111815426864258748451405419748204956874755606069413734520736373851911883015553402817610732772470545776836592635598854108724559094560673264289939264375896897912078229649204172948752676431409173682097380811133812287246098288285270062205617049481795362015760379196696238297401912480927616994114994073132834506890828116851244433114614769241861734863328524393927623790223357829318995678347774975046323065087910294692996145466122517070905998183748269222044961394944719424444074440656293583349437596876316092580953588821933752802820762701713248220870687663915008,57322254501490927436331208163903194158678971116619975431324217404813812665393954290231863736605137893492505468909862803139481172306182373604393973126107973348545832748624125818655502650784085254635657062758274744332702238543762230972230272778901830155037935976583324304281942974558586234117893242661325133547010050160304939994685521873477910332609370336948223626926307119043555430350862820330931699535680205105960462199947868963234665870261428190004278487815747728209043932197272400392763176393827346635591766613259551111889063007288672163918790371562062879815499015923570373341616374062208928884734315946476972228704597602661940635882198895811129290172161128180321059987928750648648007680,14617397077214068634616267166048317847281727430169643249427940050513215912678879328917729354449535438265593212706428715341068378929730457817863551810834011226620281629190197217142710266897054170942020831730831434729099531404185844955006889806651451483164420981085631821079310747650359603053296930458967003693640319332865293730673224687666825751060207699041222735511717782612230640986798729982688244770228303384659232050513579113293776914409035721509604129813441265856953551526535418504597653220220618624717462662580801224316819632451057388073673926060445201297658892964174463628078798912390096093206551630138799768994658315629953035982967306762386023809141881250353824196131766367560002437120,57099210722899048221545632310702143253735866800413392269549697872101722760091695376069494903562307646684085194571339524539876792558587387808364228358967377324817983738726320788429809494538419460602953497595447504495126226011822365884891050118545837614739824134597778166716510723121289309743765879438370452444190921884705672270135141671804221859054350440282663776423619587858657617711790129947489211050372114077782864923411192776523581985229190895062971756363143203210777940783239519796877634159023940143913549463961614748366817463435459125540568130735482816899423109675120595400463402509156240910711730685538351576801102295800733881972028655002667073825549193123901702760991651015488962560,0,4235854619778876348919300317337452365237758905411618876669651011207298917551649164865698661081755924700766125367653958012530760199516773367569623362009310223807867600903598113570426911029630148862361817766403583762389737758026322814401370892919305629416104977232135474340364838566450708588884085965870508934355312748318513930279885669677247802184971627989093278282251739755504168819266764578869854595413816172927394849368641391961173710606284298457807811874080897266120752248965227008033734572384222555195660571619954883222887507907975015014505314184925628923757398107112668907438213401718028959012198108667396563941720064,0,105239267706127066869046249454034854479547808494077950203709794114455327860714143967000442375257677706590286214303108000463091784645018043741635753526832236402890760161354281949690903305647681592083265758201393953960398487493349250586421446853563762747978528448170768095104751983879755816822258727890117634162946114517156942801876927500177520086685851821874225267021311986731869165173647509437450349362556469185199613649941605125282497635192810466929443851573959366027198844190987298787922805423501167117721549640592599567512222200459213306190229377311361199052508757494127981844195065200640,167799489101319094866641833363710701915213406838743871094221875336734689249928623432630921957468780909102391474517658880910505785643377379696483056987315433871436446387306168642509553532332191611161028269366927235281929312977950544648534102955557956197301871507713454029965035317102771372596013491587413438455297356089030600181356736364293400994639650385422125921198697447186413597444480060021324263762743320758346504429647649661917825952677602668284783979586969909627383686150087387495515821885858621244367053567395905481885935894508728984748302983439054408174099436447910617487250954938385934670461663694670762900209275046903410164173869973652897792,114198418042420127206653050730171174919170571749259459611884574026875324877213703844002419896635622892839121633494460057184596045627264734542440682464867738744574360769950422401086659661942738891355888866274318003141593073982958130410059039164507033088351246075247897301898327671498601735525304885071322305219662451024754527031264343447337298325665198661783923953267920323094865388566874477615859375702917387036094286822553524650964936937440803982702864386981971910945750823984118104508721367800399235253027902689036214596334133518998222797765795150631640192215602269790302016111069068232537792846496045370006734061405398056913681653745810396513306566136042348798246278326330090515496829184,126238304966058622268417591486995429325771447007186371875839949145458141105915253879222192624949539202327753475652561659991448155289399389580100856118184143182581086669852060974889767630379967493160227229390977966657320470207490350698966613023168568392823654268961197571928325282949488498388507998602116934632252540212221892628578502378198803935942317536843723022144564860396035664989340160769017043190499528288482428712747920985472560124235854899899438840436201919962955162784339083763869319683269302035370425552135681875472233676973698700993557330929289003113699748109432774149710390516919831259466407566427291648,3742053873939315402216450997328066899051915418225304197707653699575609599824802908704721138909488237952189601293038383723039279276669437786084588784741057422961723738034342645049335712919863161827347925753082523595244521368816816981871295406148127274672682438993835125389560426435851297923031955387457726984319816943975833212253571091354851349557554985470544128438713863392901308527612683667583163583656328672511290861889137355951890724773766352958456853651999914051084840584913665879241401224449194698975398590519075442781778228709111353584377452301265565531727678290993947340345497665630005889297195681918160291303278050495934183941596438204459909773451448532836520366701862331028365146849280,14617397073797396220187499115384792799669427942897024115880524183843654257610685961066967014271447267572400751569886724157346375924824699248792150607613990613814437419081118437499946150155992167414322102870479589849256985621134475622935244397192609518504675034025219827794027340370946857851246072856665925841650565079996785369150166105734793377959692778706298148492935337405820375068919258290552313191034385540437451890249059919545466694233267008358699879004478037516535809924645045869876208611144439281215413220163977693071651293402902699157792017979324339830196063960369638930138280978287594312451964676848532282920424161406378676114672857163488397192694527234177704230536257432401999822848,57099207319521078985107418420189725026367048101696303783828672671815058168343022864089072067356761685420850896906282001407224977357026979348976430242825305446051284164562788268084733395896330679487251574987195063670081442446753350012018641793303503746621070374284396381084563253821476211755807926014177343624957135161854529210140707823275070438937632339598447232008178457173456435597295357343779167796846090219929679773627641035675591144056768972344791566337321165941834659683824972813860327197150360957492848765247160413594582447357376272339924892415649933261409465609649947360601752183345523535031958854088729059733991790529580377433208331510600029747790640679698107459456022509911015424,57323997057600066877356394021281586053157444506472563672384037065416650048585664556499828603388340666544700626357216960874961033465950757480032372747872894945138185028407501619315001235045926828400560784219740739597504131442533144716565284247058325863637310892031289117996016247123876135884238255941481171817750062020101968612016893286898136123893554028173328778638807130831096705929207601942127636664030339838978886366060699927486494375143453180145411499173095163636605344943528705340009853302527990928750102227665405892706006856103488725231608522771209075841364253126531056981633102618333142682980173477253411259251736444092982129123620321388925899629228227141026446634850724292992172032,223043778591879214797714312026598528545562819557164606600043336099786978817978187246926557834821365904052665465499509615410124524078550897280405207247147883786316494201818125975293081596978629922903001313482998120044851772778814629752064231252018829460596127646116280056952036806147106826937397694684643165584106203716869259500237778884864139245769828710923495584176542175742745267455618816237567203147590181087404000723045142499863292622494576086840984069833125767411420410458418325739659606175036479482322197005671350861905479092996272768083327250544315643847328727191623899623057466622494600883939189269851381462416647694312778529218146675121781467076562856144277784195725691220656128,0,957995255364661311645770908570499012689248498016000083239911012832567677033326412317505083413235974978062586444564814857343485986535995945224842097397105124699089587713766756219255957230486642687944752996535994236579876792388840042822818835770095665839331034468915526011215426404496070000222879672962997042356285388272613338892492074363366184317643202797569562908250086342908403256490332560197025402852334383841409696955077894591300664230193111481839965864034393912841571488438408694121855685923698240624976185835977161729743519133852820282671730847107171689828770737888031881073520234534418050903451063545554414841496017093344412538201111634158643277713415528180407347634245152678687792670179328,1745959487108680558753979762751991316197486575322065143466768656021460065219875006750233323602921906332308671943863381561701478021721742885875891161885516141859759320068507426164927224127314410468020858849743159568947061499086212695109610147792189902963841260407431840752026655357551526511708230513194497355650426504090903420677324066674761634027896712078295502328618683075715817103494702550728795292075039115587539724310903317772204094023420628382856321643413361317380500387333639082527916542223697776467037106615743895381918822787258523729161025922261533069663571517503966014370727197163404789532819703102785371089979252674472231330247318443367951659874296426335113933331982048034816,0]
def wheel (p q : V) := diagonals[(q-p).val]!
def tWord (p q : V) := (wheel p q >>> (112*p.val)) % (2^112)
def tSlot (k : Case) (x : Nat) := (x >>> (8*k.val)) % (2^8)
def tWeight (k : Case) (p q : V) := tSlot k (tWord p q)
def tLim (k : Case) : Nat := (#[1,1,12,12,12,14,19,9,11,1,1,1,1,1] : Array Nat)[k.val]!
def tFillWord : Nat := 2565605506569965073350335772458622
def tFlagWord : Nat := 2606329403499835044909425608392832

theorem tSlotComp (k : Case) (x : Nat) : tSlot k x = component 256 k.val x := by
  simp only [tSlot,component,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

private def massTest (i : Nat) :=
  decide (tally (univ,univ) (tWeight (Fin.ofNat 14 i)) ≤ 127)

set_option maxHeartbeats 0 in
private theorem massSlice0 : ValidOn massTest 0 1 := scanned _ 0 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice1 : ValidOn massTest 1 2 := scanned _ 1 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice2 : ValidOn massTest 2 3 := scanned _ 2 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice3 : ValidOn massTest 3 4 := scanned _ 3 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice4 : ValidOn massTest 4 5 := scanned _ 4 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice5 : ValidOn massTest 5 6 := scanned _ 5 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice6 : ValidOn massTest 6 7 := scanned _ 6 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice7 : ValidOn massTest 7 8 := scanned _ 7 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice8 : ValidOn massTest 8 9 := scanned _ 8 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice9 : ValidOn massTest 9 10 := scanned _ 9 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice10 : ValidOn massTest 10 11 := scanned _ 10 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice11 : ValidOn massTest 11 12 := scanned _ 11 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice12 : ValidOn massTest 12 13 := scanned _ 12 1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem massSlice13 : ValidOn massTest 13 14 := scanned _ 13 1 (by decide +kernel)
private theorem massSliceAll : ValidOn massTest 0 14 := (combine (combine (combine massSlice0 (combine massSlice1 massSlice2)) (combine (combine massSlice3 massSlice4) (combine massSlice5 massSlice6))) (combine (combine massSlice7 (combine massSlice8 massSlice9)) (combine (combine massSlice10 massSlice11) (combine massSlice12 massSlice13))))

set_option maxHeartbeats 0 in
private theorem tWordFacts : (∀ p q : V, tWord p q < 256^14) ∧
    (∀ k : Case, tally (univ,univ) (tWeight k) ≤ 127) ∧ tFillWord < 256^14 ∧
    (∀ k : Case, tSlot k tFillWord + tLim k = 127 ∧ tFlagWord.testBit (8*k.val+7) = true) := by
  refine ⟨?_,?_,by decide +kernel,by decide +kernel⟩
  · intro p q
    exact Nat.mod_lt _ (by decide : 0 < 2^112)
  · intro k
    have check := massSliceAll k.val (by omega) k.isLt
    simpa only [massTest,Fin.ofNat_val_eq_self,decide_eq_true_eq] using check

def tComponents (i : Nat) (p q : V) := component 256 i (tWord p q)

theorem tSameComponents (k : Case) : tComponents k.val = tWeight k := by
  funext p q
  exact (tSlotComp k (tWord p q)).symm

theorem tBlockBound (b : Box) {i : Nat} (hi : i<14) : tally b (tComponents i) ≤ 127 := by
  have h := tallyMono (b := b) (c := (univ,univ)) ⟨subset_univ _,subset_univ _⟩ (tComponents i)
  have eq : tComponents i = tWeight ⟨i,hi⟩ := tSameComponents ⟨i,hi⟩
  rw [eq] at h ⊢
  exact h.trans (tWordFacts.2.1 _)
theorem tPackTally (b : Box) :
    encode 256 14 (fun i => tally b (tComponents i)) = tally b tWord := by
  rw [encodeTally]
  unfold tComponents
  simp only [encodeWord,Nat.mod_eq_of_lt (tWordFacts.1 _ _)]

theorem tTallyWordSmall (b : Box) : tally b tWord < 256^14 := by
  rw [←tPackTally]
  exact encodeSmall _ _ _ (fun i hi => lt_of_le_of_lt (tBlockBound b hi) (by decide))

theorem tReadTally (k : Case) (b : Box) : tSlot k (tally b tWord) = tally b (tWeight k) := by
  have rd := readDigit 256 14 (fun i => tally b (tComponents i))
    (fun i hi => lt_of_le_of_lt (tBlockBound b hi) (by decide)) k.isLt
  rw [tPackTally] at rd
  simpa only [tSlotComp,tSameComponents] using rd

def tPasses (x : Nat) := (x+tFillWord) &&& tFlagWord == 0

theorem tBitCap (b : Box) (k : Case) (test : (tally b tWord+tFillWord).testBit (8*k.val+7) = false) :
    tally b (tWeight k) ≤ tLim k := by
  let f := fun i => tally b (tComponents i)
  let g := fun i => component 256 i tFillWord
  have af : encode 256 14 f = tally b tWord := tPackTally _
  have ag : encode 256 14 g = tFillWord :=
    (encodeWord _ _ _).trans (Nat.mod_eq_of_lt tWordFacts.2.2.1)
  have sm (i : Nat) (hi : i<14) : f i + g i < 256 := by
    have bnd := tBlockBound b hi
    have t := (tWordFacts.2.2.2 ⟨i,hi⟩).1
    rw [tSlotComp] at t
    change component 256 i tFillWord + tLim ⟨i,hi⟩ = 127 at t
    change tally b (tComponents i) + component 256 i tFillWord < 256
    omega
  have both := readDigit 256 14 (fun i => f i+g i) sm k.isLt
  rw [encodeAdd,af,ag] at both
  have low : (tSlot k (tally b tWord+tFillWord)).testBit 7 = false := by
    change (((tally b tWord+tFillWord) >>> (8*k.val)) % 2^8).testBit 7 = false
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show decide (7<8)=true from rfl,
      Bool.true_and,test]
  rw [tSlotComp,both,Nat.testBit_eq_decide_div_mod_eq] at low
  have bound := sm k.val k.isLt
  have offset := (tWordFacts.2.2.2 k).1
  rw [tSlotComp] at offset
  have integral : ¬ ((f k.val + g k.val) / 128 % 2 = 1) := of_decide_eq_false low
  have eq : f k.val = tally b (tWeight k) := by rw [show f k.val = tally b (tComponents k.val) from rfl,tSameComponents]
  change g k.val + tLim k = 127 at offset
  omega

theorem tPassed (b : Box) (h : tPasses (tally b tWord) = true) (k : Case) : tally b (tWeight k) ≤ tLim k := by
  apply tBitCap
  have test := congrArg (fun x : Nat => x.testBit (8*k.val+7)) (beq_iff_eq.mp h)
  simpa only [Nat.testBit_and,(tWordFacts.2.2.2 k).2,Bool.and_true,Nat.zero_testBit] using test

def tWide := 256^14
def tBundle (p q : V) := encode tWide 21 (fun j => tWord (p+Fin.ofNat 21 j) (q+Fin.ofNat 21 j))
def tFilled := encode tWide 21 (fun _ => tFillWord)
def tFlags := encode tWide 21 (fun _ => tFlagWord)
def tAllPass (o : O) := ((tally (tile o 0) tBundle + tFilled) &&& tFlags) == 0

theorem tFilledSmall (b : Box) : tally b tWord + tFillWord < tWide := by
  let f := fun i => tally b (tComponents i)
  let g := fun i => component 256 i tFillWord
  have af : encode 256 14 f = tally b tWord := tPackTally _
  have ag : encode 256 14 g = tFillWord :=
    (encodeWord _ _ _).trans (Nat.mod_eq_of_lt tWordFacts.2.2.1)
  rw [←af,←ag,←encodeAdd]
  apply encodeSmall
  intro i hi
  have t := (tWordFacts.2.2.2 ⟨i,hi⟩).1
  rw [tSlotComp] at t
  change g i + tLim ⟨i,hi⟩ = 127 at t
  have bnd : f i ≤ 127 := tBlockBound b hi
  omega

set_option exponentiation.threshold 3000 in
theorem tWideAnd (i x y : Nat) : component tWide i (x &&& y) = component tWide i x &&& component tWide i y := by
  have h : tWide = 2^(8*14) := (pow_mul 2 8 14).symm
  simp only [component,h,←pow_mul,←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem tShiftedPass (o : O) (s : V) (good : tAllPass o = true) :
    tPasses (tally (tile o s) tWord) = true := by
  let f := fun j => tally (tile o (Fin.ofNat 21 j)) tWord
  have packed : encode tWide 21 f = tally (tile o 0) tBundle := by
    simp only [f,tallyShift o _ tWord,encodeTally]
    rfl
  have rd := readDigit tWide 21 (fun j => f j + tFillWord)
    (fun j _ => tFilledSmall (tile o _)) s.isLt
  rw [encodeAdd,packed] at rd
  change component tWide s.val (tally (tile o 0) tBundle + tFilled) = f s.val + tFillWord at rd
  have rf : component tWide s.val tFlags = tFlagWord := readDigit tWide 21 (fun _ => tFlagWord) (by decide) s.isLt
  have hx := congrArg (component tWide s.val) (beq_iff_eq.mp good)
  rw [tWideAnd,rd,rf] at hx
  have z : component tWide s.val 0 = 0 := by simp [component]
  rw [z] at hx
  exact beq_iff_eq.mpr (by simpa only [f,Fin.ofNat_val_eq_self] using hx)

def tQuick (p q : V) :=
  let x := wheel p q
  ((x ||| (x <<< 2352)) >>> (112*p.val)) % (1 <<< 2352)
private def diagonalTest (i : Nat) :=
  let p := Fin.ofNat 21 i
  (List.finRange 21).all (fun q => tQuick p q == tBundle p q)
set_option maxHeartbeats 0 in
private theorem diagonalSlice0 : ValidOn diagonalTest 0 3 := scanned _ 0 3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem diagonalSlice3 : ValidOn diagonalTest 3 6 := scanned _ 3 3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem diagonalSlice6 : ValidOn diagonalTest 6 9 := scanned _ 6 3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem diagonalSlice9 : ValidOn diagonalTest 9 12 := scanned _ 9 3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem diagonalSlice12 : ValidOn diagonalTest 12 15 := scanned _ 12 3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem diagonalSlice15 : ValidOn diagonalTest 15 18 := scanned _ 15 3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem diagonalSlice18 : ValidOn diagonalTest 18 21 := scanned _ 18 3 (by decide +kernel)
private theorem diagonalSliceAll : ValidOn diagonalTest 0 21 := (combine (combine diagonalSlice0 (combine diagonalSlice3 diagonalSlice6)) (combine (combine diagonalSlice9 diagonalSlice12) (combine diagonalSlice15 diagonalSlice18)))

theorem tQuickCorrect (p q : V) : tQuick p q = tBundle p q := by
  have row := diagonalSliceAll p.val (by omega) p.isLt
  simp only [diagonalTest,Fin.ofNat_val_eq_self] at row
  exact beq_iff_eq.mp (List.all_eq_true.mp row q (List.mem_finRange q))

def tOrdinaryTest (i : Nat) :=
  let o : O := Fin.ofNat 1205 i
  (ovalType o).isSome || (((tally (tile o 0) tQuick+tFilled) &&& tFlags)==0)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice0 : ValidOn tOrdinaryTest 0 48 := scanned _ 0 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice48 : ValidOn tOrdinaryTest 48 96 := scanned _ 48 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice96 : ValidOn tOrdinaryTest 96 144 := scanned _ 96 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice144 : ValidOn tOrdinaryTest 144 192 := scanned _ 144 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice192 : ValidOn tOrdinaryTest 192 240 := scanned _ 192 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice240 : ValidOn tOrdinaryTest 240 288 := scanned _ 240 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice288 : ValidOn tOrdinaryTest 288 336 := scanned _ 288 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice336 : ValidOn tOrdinaryTest 336 384 := scanned _ 336 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice384 : ValidOn tOrdinaryTest 384 432 := scanned _ 384 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice432 : ValidOn tOrdinaryTest 432 480 := scanned _ 432 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice480 : ValidOn tOrdinaryTest 480 528 := scanned _ 480 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice528 : ValidOn tOrdinaryTest 528 576 := scanned _ 528 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice576 : ValidOn tOrdinaryTest 576 624 := scanned _ 576 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice624 : ValidOn tOrdinaryTest 624 672 := scanned _ 624 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice672 : ValidOn tOrdinaryTest 672 720 := scanned _ 672 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice720 : ValidOn tOrdinaryTest 720 768 := scanned _ 720 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice768 : ValidOn tOrdinaryTest 768 816 := scanned _ 768 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice816 : ValidOn tOrdinaryTest 816 864 := scanned _ 816 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice864 : ValidOn tOrdinaryTest 864 912 := scanned _ 864 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice912 : ValidOn tOrdinaryTest 912 960 := scanned _ 912 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice960 : ValidOn tOrdinaryTest 960 1008 := scanned _ 960 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice1008 : ValidOn tOrdinaryTest 1008 1056 := scanned _ 1008 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice1056 : ValidOn tOrdinaryTest 1056 1104 := scanned _ 1056 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice1104 : ValidOn tOrdinaryTest 1104 1152 := scanned _ 1104 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice1152 : ValidOn tOrdinaryTest 1152 1200 := scanned _ 1152 48 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem leafSlice1200 : ValidOn tOrdinaryTest 1200 1205 := scanned _ 1200 5 (by decide +kernel)

private theorem leafSliceAll : ValidOn tOrdinaryTest 0 1205 := (combine (combine (combine (combine leafSlice0 (combine leafSlice48 leafSlice96)) (combine leafSlice144 (combine leafSlice192 leafSlice240))) (combine (combine leafSlice288 (combine leafSlice336 leafSlice384)) (combine (combine leafSlice432 leafSlice480) (combine leafSlice528 leafSlice576)))) (combine (combine (combine leafSlice624 (combine leafSlice672 leafSlice720)) (combine leafSlice768 (combine leafSlice816 leafSlice864))) (combine (combine leafSlice912 (combine leafSlice960 leafSlice1008)) (combine (combine leafSlice1056 leafSlice1104) (combine leafSlice1152 leafSlice1200)))))
theorem tOrdinaryBound (o : O) (s : V) (none : ovalType o = Option.none) (k : Case) :
    tally (tile o s) (tWeight k) ≤ tLim k := by
  have v := leafSliceAll o.val (by omega) o.isLt
  have same : tQuick = tBundle := funext fun p => funext fun q => tQuickCorrect p q
  simp only [tOrdinaryTest,Fin.ofNat_val_eq_self,none,Option.isSome_none,Bool.false_or,same] at v
  exact tPassed _ (tShiftedPass o s v) k

def markedIds (k : Case) : List H := (#[[2, 5, 6, 8, 75, 83, 95, 130, 155, 157],[2, 5, 9, 14, 51, 87, 103, 108, 153, 154],[2, 5, 9, 14, 51, 108, 153, 154],[2, 5, 9, 14, 51, 87, 103, 108],[2, 5, 9, 14, 51, 87, 153, 154],[2, 5, 9, 14, 87, 103, 146, 153],[2, 5, 9, 14, 87, 103, 146, 154],[2, 5, 9, 14, 87, 103, 153, 154],[2, 5, 9, 14, 87, 146, 153, 162],[2, 5, 6, 11, 36, 51, 107, 155, 166],[2, 5, 9, 14, 51, 87, 103, 108, 153],[2, 5, 9, 14, 51, 87, 103, 153, 154],[2, 5, 9, 14, 51, 87, 113, 153, 154],[2, 5, 9, 14, 87, 103, 146, 153, 154]] : Array (List H))[k.val]!

set_option maxHeartbeats 0 in
private theorem terminalData :
    (∀ p q : V, bit p q = true → tWord p q = 0) ∧
    (∀ k : Case, (markedIds k).all (fun h => tSlot k (tally (oval h) tWord) == 0) = true) ∧
    (∀ k : Case, (13 - (markedIds k).length) * tLim k < tSlot k (tally (univ,univ) tWord)) := by
  decide +kernel

/-- Each of the fourteen named maximum families leaves more weight than its remaining
    ordinary rectangles could cover within the size-thirteen budget. -/
theorem terminalFamilies (k : Case) (T : Finset Box) (budget : T.card ≤ 13 - (markedIds k).length)
    (ok : family T) (ordinary : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) :
    ¬covered (markedIds k) T := by
  intro cv
  have support : Outside (markedIds k) (tWeight k) := by
    intro p q pos
    constructor
    · cases h : bit p q with
      | false => rfl
      | true => simp [tWeight,tSlot,terminalData.1 p q h] at pos
    · intro h hm touch
      have zero := beq_iff_eq.mp (List.all_eq_true.mp (terminalData.2.1 k) h hm)
      rw [tReadTally] at zero
      have := oneCell (tWeight k) touch
      omega
  have bound (b : Box) (hb : b ∈ T) : tally b (tWeight k) ≤ tLim k := by
    obtain ⟨o,s,sub⟩ := containingTile b.1 b.2 (ok b hb)
    cases h : ovalType o with
    | none => exact (tallyMono sub _).trans (tOrdinaryBound o s h k)
    | some j =>
      rw [specialTile h s] at sub
      exact False.elim (ordinary b hb _ sub)
  have ceiling := (supply support cv).trans ((boundedSupply bound).trans (Nat.mul_le_mul_right (tLim k) budget))
  have strict := terminalData.2.2 k
  rw [tReadTally] at strict
  omega

#print axioms terminalFamilies
end Checkpoint142.Terminals
