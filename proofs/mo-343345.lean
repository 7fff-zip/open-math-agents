import OMAStatements.S_mo_343345

/-! Proof by a kernel-checked enumeration. Rows are coded as base-8 numbers; the grids whose first
row is 1 2 3 4 5 6 are built row by row, the rows compatible with the earlier ones being read off
720-bit masks; every grid is a digit permutation of exactly one such grid. -/

namespace OMA.Helpers_mo_343345
open OMA.S_mo_343345 Finset


def PL : List ℕ :=
  [5349, 5356, 5405, 5419, 5468, 5475, 5797, 5804, 5909, 5930, 5972, 5986, 6301, 6315, 6357, 6378, 6483, 6490, 6812, 6819, 6868, 6882, 6931, 6938, 8933, 8940, 8989, 9003, 9052, 9059, 9829, 9836, 9997, 10025, 10060, 10081, 10333, 10347, 10445, 10473, 10571, 10585, 10844, 10851, 10956, 10977, 11019, 11033, 12965, 12972, 13077, 13098, 13140, 13154, 13413, 13420, 13581, 13609, 13644, 13665, 14421, 14442, 14477, 14505, 14666, 14673, 14932, 14946, 14988, 15009, 15114, 15121, 17053, 17067, 17109, 17130, 17235, 17242, 17501, 17515, 17613, 17641, 17739, 17753, 18005, 18026, 18061, 18089, 18250, 18257, 19027, 19034, 19083, 19097, 19146, 19153, 21148, 21155, 21204, 21218, 21267, 21274, 21596, 21603, 21708, 21729, 21771, 21785, 22100, 22114, 22156, 22177, 22282, 22289, 22611, 22618, 22667, 22681, 22730, 22737, 34021, 34028, 34077, 34091, 34140, 34147, 34469, 34476, 34581, 34602, 34644, 34658, 34973, 34987, 35029, 35050, 35155, 35162, 35484, 35491, 35540, 35554, 35603, 35610, 41189, 41196, 41245, 41259, 41308, 41315, 42533, 42540, 42757, 42792, 42820, 42848, 43037, 43051, 43205, 43240, 43331, 43352, 43548, 43555, 43716, 43744, 43779, 43800, 45221, 45228, 45333, 45354, 45396, 45410, 46117, 46124, 46341, 46376, 46404, 46432, 47125, 47146, 47237, 47272, 47426, 47440, 47636, 47650, 47748, 47776, 47874, 47888, 49309, 49323, 49365, 49386, 49491, 49498, 50205, 50219, 50373, 50408, 50499, 50520, 50709, 50730, 50821, 50856, 51010, 51024, 51731, 51738, 51843, 51864, 51906, 51920, 53404, 53411, 53460, 53474, 53523, 53530, 54300, 54307, 54468, 54496, 54531, 54552, 54804, 54818, 54916, 54944, 55042, 55056, 55315, 55322, 55427, 55448, 55490, 55504, 66277, 66284, 66333, 66347, 66396, 66403, 67173, 67180, 67341, 67369, 67404, 67425, 67677, 67691, 67789, 67817, 67915, 67929, 68188, 68195, 68300, 68321, 68363, 68377, 69861, 69868, 69917, 69931, 69980, 69987, 71205, 71212, 71429, 71464, 71492, 71520, 71709, 71723, 71877, 71912, 72003, 72024, 72220, 72227, 72388, 72416, 72451, 72472, 77925, 77932, 78093, 78121, 78156, 78177, 78373, 78380, 78597, 78632, 78660, 78688, 79885, 79913, 79941, 79976, 80193, 80200, 80396, 80417, 80452, 80480, 80641, 80648, 82013, 82027, 82125, 82153, 82251, 82265, 82461, 82475, 82629, 82664, 82755, 82776, 83469, 83497, 83525, 83560, 83777, 83784, 84491, 84505, 84547, 84568, 84673, 84680, 86108, 86115, 86220, 86241, 86283, 86297, 86556, 86563, 86724, 86752, 86787, 86808, 87564, 87585, 87620, 87648, 87809, 87816, 88075, 88089, 88131, 88152, 88257, 88264, 98981, 98988, 99093, 99114, 99156, 99170, 99429, 99436, 99597, 99625, 99660, 99681, 100437, 100458, 100493, 100521, 100682, 100689, 100948, 100962, 101004, 101025, 101130, 101137, 102565, 102572, 102677, 102698, 102740, 102754, 103461, 103468, 103685, 103720, 103748, 103776, 104469, 104490, 104581, 104616, 104770, 104784, 104980, 104994, 105092, 105120, 105218, 105232, 106597, 106604, 106765, 106793, 106828, 106849, 107045, 107052, 107269, 107304, 107332, 107360, 108557, 108585, 108613, 108648, 108865, 108872, 109068, 109089, 109124, 109152, 109313, 109320, 114773, 114794, 114829, 114857, 115018, 115025, 115221, 115242, 115333, 115368, 115522, 115536, 115725, 115753, 115781, 115816, 116033, 116040, 117258, 117265, 117314, 117328, 117377, 117384, 118868, 118882, 118924, 118945, 119050, 119057, 119316, 119330, 119428, 119456, 119554, 119568, 119820, 119841, 119876, 119904, 120065, 120072, 120842, 120849, 120898, 120912, 120961, 120968, 131741, 131755, 131797, 131818, 131923, 131930, 132189, 132203, 132301, 132329, 132427, 132441, 132693, 132714, 132749, 132777, 132938, 132945, 133715, 133722, 133771, 133785, 133834, 133841, 135325, 135339, 135381, 135402, 135507, 135514, 136221, 136235, 136389, 136424, 136515, 136536, 136725, 136746, 136837, 136872, 137026, 137040, 137747, 137754, 137859, 137880, 137922, 137936, 139357, 139371, 139469, 139497, 139595, 139609, 139805, 139819, 139973, 140008, 140099, 140120, 140813, 140841, 140869, 140904, 141121, 141128, 141835, 141849, 141891, 141912, 142017, 142024, 143445, 143466, 143501, 143529, 143690, 143697, 143893, 143914, 144005, 144040, 144194, 144208, 144397, 144425, 144453, 144488, 144705, 144712, 145930, 145937, 145986, 146000, 146049, 146056, 151635, 151642, 151691, 151705, 151754, 151761, 152083, 152090, 152195, 152216, 152258, 152272, 152587, 152601, 152643, 152664, 152769, 152776, 153098, 153105, 153154, 153168, 153217, 153224, 164508, 164515, 164564, 164578, 164627, 164634, 164956, 164963, 165068, 165089, 165131, 165145, 165460, 165474, 165516, 165537, 165642, 165649, 165971, 165978, 166027, 166041, 166090, 166097, 168092, 168099, 168148, 168162, 168211, 168218, 168988, 168995, 169156, 169184, 169219, 169240, 169492, 169506, 169604, 169632, 169730, 169744, 170003, 170010, 170115, 170136, 170178, 170192, 172124, 172131, 172236, 172257, 172299, 172313, 172572, 172579, 172740, 172768, 172803, 172824, 173580, 173601, 173636, 173664, 173825, 173832, 174091, 174105, 174147, 174168, 174273, 174280, 176212, 176226, 176268, 176289, 176394, 176401, 176660, 176674, 176772, 176800, 176898, 176912, 177164, 177185, 177220, 177248, 177409, 177416, 178186, 178193, 178242, 178256, 178305, 178312, 180307, 180314, 180363, 180377, 180426, 180433, 180755, 180762, 180867, 180888, 180930, 180944, 181259, 181273, 181315, 181336, 181441, 181448, 181770, 181777, 181826, 181840, 181889, 181896]

def pTT : List (ℕ × ℕ) := [(0, 0), (0, 3), (0, 6), (3, 0), (3, 3), (3, 6), (6, 0), (6, 3), (6, 6), (6, 9), (9, 6), (9, 9), (9, 12), (9, 15), (12, 9), (12, 12), (12, 15), (15, 9), (15, 12), (15, 15)]

def pTF : List (ℕ × ℕ) := [(0, 0), (0, 3), (0, 6), (3, 0), (3, 3), (3, 6), (6, 0), (6, 3), (6, 6), (9, 9), (9, 12), (9, 15), (12, 9), (12, 12), (12, 15), (15, 9), (15, 12), (15, 15)]

def pFT : List (ℕ × ℕ) := [(0, 0), (0, 3), (3, 0), (3, 3), (6, 6), (6, 9), (9, 6), (9, 9), (12, 12), (12, 15), (15, 12), (15, 15)]

def pFF : List (ℕ × ℕ) := [(0, 0), (3, 3), (6, 6), (9, 9), (12, 12), (15, 15)]

def Mt : List (List ℕ) :=
  [[3501988286549612973549317300954044394169472663267026726264970837675493648865766590856385947748514166531151130469777291180923678464353379426256366816949910590341956916060587407646411080915046764646435068849467634483200, 1575529149480377991873502873348056411663975716734642420020571974192320004611602920944385444508267662586538131503121280989173656953665525121125459507294338030889476989425083326572529895699545211003910697820941713408000, 431295006199827588199276398295529957630427965546516943416220006905505213064131662906405702293856232024137724558244849781420514598147685554594502404397343419989969143716671658205556756978331794880463788107331094612480, 6839820464483651693802424136853400826033078410487449065473825004318630995387897555192746922463095378444662451324903662983654996401311608844673486854592311995899458655545388436752015260665646895961721125256135516200, 407685093412829210696429631318203684819730638628440871358849712487423854927099437077512306457380829046451700727460610885862474942314071241309980744176155366569506501400011049554833233236078368082268081357970, 306708175501591881079711677399902892939190723393195124856132415522415904474684948292738355666448038044144901516729190741749785640732161218178888926922613948746834032742725],
   [1750994143274806486774658650477022197084736331633513363132485418837746824432883295428192973874257083265575565234888645590461839232176689713128183408474955295170978458030293703823205540457523382323217534424733817241600, 2888452573593309395354498375493741502467962165215914123929102094916720506009020716413382633965192115740273663485057120202883788425196270063322374778532360351538852358172875098393098914648323331913805645195943367147520, 862525904489533926614064961000662030160507249603150347277025218906247077951207291549075149193417594154030000816884477457422866602760145403937739098168157245776295962970929247044870042475369241879579815131867119699200, 13679640928967303159847799066628803258499992379656890298591158678361699256451021005428924098432853644369317935121049519870062414071981891224763886533127368864864930360524642131037952397487567137654406986170890588180, 815370186825658421392859262636407369639461277256881742717699424974847709854198874026118691317271515034552829096638610931486933915073974240952663319313275423142985950136887130250830200485978293499715431958625, 613416351003183762159423354799805785878381446786390249712264831044831808949369896585476711332896076088289803033458381483499571281464322436357777853845227897493668065485450],
   [262649121491220973016198797571553329562710449745027004469872812825662023664932494314228946081138562489836334785233296838569275884826503456969227511271243294275646768704544055573480831068628507348482630163710072586240, 1050344985702100526632137919602352006257011777419161287053017545909797723864173763894731931659902188417348650106973158944744800248611220838434001942839879007708473801117404211321597314944322775670551871313249055014912, 4136995875535845858264505633356872065098864366021077154511823829331861101980856857899135358549731047540348042652413486738852943234430389764488144772642201817130076365983513221744038824271828805626305556161945676820672, 65662276459043044052725434214411934034771138686034291214240784738688694995915924504178232043602846401996386073177656757830617745490300383678905887198054650809421656293563892629485606892422608275841820368204760924163, 3913776896763160422685724460654755374269414130833032365044957239879269007300154589034760744365384290918345648579673923467522103478111666163208633283598798903280212390696071744892775182207187806755382412444428, 2944398484815282058365232103039067772216230944574673198618871189015192682956975503610288214397901165223791054560600231120797942151028747694517333698457093907969606714330160],
   [20711786346865388553458358676559946229936161096512133103022594738865741772423930472688385708453158091078478094545704283863384679093654517379963416759403197773178706075745858744303868708097507563980019952527605760, 1325554326199384867421054258269912237670606943776952723771588572726982406728260447103936266614537864420247178523740311612800485518665006002590076018276127557390367839488341136382299418148554369288855841361224531968, 84835476876760330118806570206213233292680061286994351304399255061185716578981513654076923578804486586326334804866545959712374289464527023014282722424359574773118824659677516363454147206737205598710238106700700713023, 5429470196491019048582250976820899768882372661940727403733915795259504524846547198755787794606213840571132509192695170421553929813689485245485996979597078355502691757677673812557604311739163879827253245469255951978432, 323621661669771696147786854321249159599286638671217603375829888916563521203488951484355119177944298555350351009191216931072370146057838393708918915109746824608365360817686454265959480149837668097218220606615552, 243465878461784476358898153881286665219852267174751348091709516168546804919228267165145446815332724468050575678043344849878928903689390782688395073690444979176076607680675840],
   [69617314844963728278448746896837304282557524718861015599379445854190322389130784583342151502408407225133066068711953800838198031136293294675679010091578931049409040843891475467174359859200, 1167984728493962981492842771617569170806192624633670532690158429056055543832083225204201277660630368232018078177051290698683429419148318044125516324828202651299093621070613924821304761462319742975, 19595532074644571636509425633466627373556387801086011399777849038494119966868327999227528942788370383988105405137576885387784211416894483520426517647194852917490344992958530497941520363932061752360960000, 328758474251240101573192119888606436237668206318585047832535325334208165227992080072891498722044675714498961590563270876251839290354314059816685142714963538456988872559620636123499392443699775104263628678758400, 5515651934343493451955384004869046115600071512188874676448903177573642445628456362631810948836237567851963197537324739486921089745980239263418858355025705095198546302899310115014054113222052020205344903063287942348800, 4149515321550591485407873803188640134487004561356366610490050664793868207283662830790409535313153697558228139204499352028262497850435572545270860796664889517391266873114793030451200],
   [1329227995784915872903807060280344575, 1766847064778384329583297500742918514498255901090703085217799141012275200, 2348542582773833227889480596789337025608835484129935541123993470789290509287124546588080040263162501739315200, 3121748550315992231381597229793166303400055559891137922969676362836034711444083071211986232356200999627617906006798179431748977294519582274355200, 4149515568880992958512407863691161147890697681926444668614060099897486505664310003734735898087946834662826147791535169062089048011919804148059943712707340791613206124113224217395200, 5515652263101987298728728207430913791458597540204119394384861532525037736411769587886223101948151258143132082138427784416940015244064938031385224889650277431727497540765404615106547182473347890524281789330589168435200]]




def tb (c j : ℕ) : Bool := !(Nat.beq (Nat.land 1 (Nat.shiftRight c j)) 0)

def digN (x a : ℕ) : ℕ := Nat.land 7 (Nat.shiftRight x a)

def prs (i k : ℕ) : List (ℕ × ℕ) :=
  cond (Nat.beq (i / 2) (k / 2)) (cond (Nat.beq (i / 3) (k / 3)) pTT pTF)
    (cond (Nat.beq (i / 3) (k / 3)) pFT pFF)

/-- mask of the indices (from `j`) of the rows of a list having digit `v` at shift `b` -/
def mk (b v : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, j => Nat.lor (cond (Nat.beq (digN x b) v) (2 ^ j) 0) (mk b v xs (j + 1))

def M (b v : ℕ) : ℕ := (Mt.getD (b / 3) []).getD v 0

def badP (y : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | ab :: ps => Nat.lor (M ab.2 (digN y ab.1)) (badP y ps)

def bad : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | y :: ys, i, k => Nat.lor (badP y (prs i k)) (bad ys (i + 1) k)

def bitsOf : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, g => cond (Nat.beq g 0) [] (Nat.log2 g :: bitsOf n (Nat.xor g (2 ^ Nat.log2 g)))

def ALL : ℕ := 2 ^ 720 - 1

def ext (k : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  L.flatMap (fun pre => (bitsOf 720 (Nat.xor ALL (bad pre 0 k))).map (fun j => pre ++ [PL.getD j 0]))

def c0 : ℕ := 181896

def lev : ℕ → List (List ℕ)
  | 0 => [[c0]]
  | k + 1 => ext (k + 1) (lev k)

def key (l : List ℕ) : ℕ := l.foldl (fun a x => a * 262144 + x) 0

def decr : List ℕ → Bool
  | a :: b :: t => Nat.blt b a && decr (b :: t)
  | _ => true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem D_lev : (lev 5).length = 1936 ∧ decr ((lev 5).map key) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem D_M : ∀ d < 6, ∀ v < 8, M (3 * d) v = mk (3 * d) v PL 0 := by decide +kernel

theorem D_len : PL.length = 720 := by decide +kernel

theorem D_prs4 : ∀ ab ∈ pTT ++ pTF ++ pFT ++ pFF, ∃ c < 6, ∃ d < 6, ab = (3 * c, 3 * d) := by decide +kernel

/-! ## Bits -/

theorem tb_eq (c j : ℕ) : tb c j = c.testBit j := by
  unfold tb Nat.testBit
  cases h : Nat.beq (Nat.land 1 (Nat.shiftRight c j)) 0
  · have := Nat.ne_of_beq_eq_false h
    simp only [Bool.not_false]
    exact (bne_iff_ne.mpr this).symm
  · have := Nat.eq_of_beq_eq_true h
    simp only [Bool.not_true]
    exact (bne_eq_false_iff_eq.mpr this).symm

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem cond_tb (b : Bool) (v k : ℕ) : (cond b v 0).testBit k = (b && v.testBit k) := by
  cases b <;> simp

theorem getD_el {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem mk_tb (b v : ℕ) (L : List ℕ) (j0 k : ℕ) :
    (mk b v L j0).testBit k = true ↔ ∃ i < L.length, k = j0 + i ∧ digN (L.getD i 0) b = v := by
  induction L generalizing j0 with
  | nil => simp [mk]
  | cons x L ih =>
    have e : mk b v (x :: L) j0 = (cond (Nat.beq (digN x b) v) (2 ^ j0) 0) ||| mk b v L (j0 + 1) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih, cond_tb, Bool.and_eq_true, beq_iff, Nat.testBit_two_pow]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩)
      · exact ⟨0, by simp, by simp at h2; omega, by simpa using h1⟩
      · exact ⟨i + 1, by simp; omega, by omega, by simpa using h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      rcases i with _ | i
      · left; exact ⟨by simpa using h2, by simp; omega⟩
      · right; exact ⟨i, by simp at hi; omega, by omega, by simpa using h2⟩

theorem dig_lt (y a : ℕ) : digN y a < 8 := Nat.lt_of_le_of_lt Nat.and_le_left (by norm_num)

theorem prs_mem (i k : ℕ) {ab : ℕ × ℕ} (h : ab ∈ prs i k) : ∃ c < 6, ∃ d < 6, ab = (3 * c, 3 * d) := by
  apply D_prs4
  unfold prs at h
  generalize Nat.beq (i / 2) (k / 2) = b1 at h
  generalize Nat.beq (i / 3) (k / 3) = b2 at h
  cases b1 <;> cases b2 <;> simp_all

theorem M_tb {d v : ℕ} (hd : d < 6) (hv : v < 8) (j : ℕ) :
    (M (3 * d) v).testBit j = true ↔ j < 720 ∧ digN (PL.getD j 0) (3 * d) = v := by
  rw [D_M d hd v hv, mk_tb, D_len]
  constructor
  · rintro ⟨i, hi, rfl, h⟩; exact ⟨by simpa using hi, by simpa using h⟩
  · rintro ⟨hj, h⟩; exact ⟨j, hj, by simp, h⟩

theorem badP_tb (y : ℕ) (ps : List (ℕ × ℕ)) (j : ℕ) :
    (badP y ps).testBit j = true ↔ ∃ ab ∈ ps, (M ab.2 (digN y ab.1)).testBit j = true := by
  induction ps with
  | nil => simp [badP]
  | cons ab ps ih =>
    show (M ab.2 (digN y ab.1) ||| badP y ps).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

/-- the compatibility of the rows in `pre` (numbered from `i`) with a new row `x` as row `k` -/
def okS : List ℕ → ℕ → ℕ → ℕ → Prop
  | [], _, _, _ => True
  | y :: ys, i, k, x => (∀ ab ∈ prs i k, digN y ab.1 ≠ digN x ab.2) ∧ okS ys (i + 1) k x

theorem bad_tb (pre : List ℕ) (i0 k j : ℕ) (hj : j < 720) :
    (bad pre i0 k).testBit j = false ↔ okS pre i0 k (PL.getD j 0) := by
  induction pre generalizing i0 with
  | nil => simp [bad, okS]
  | cons y ys ih =>
    show (badP y (prs i0 k) ||| bad ys (i0 + 1) k).testBit j = false ↔ _
    rw [Nat.testBit_or, Bool.or_eq_false_iff, ih]
    simp only [okS]
    refine and_congr_left fun _ => ?_
    constructor
    · intro h ab hab he
      obtain ⟨c, hc, d, hd, rfl⟩ := prs_mem i0 k hab
      have : (badP y (prs i0 k)).testBit j = true :=
        (badP_tb _ _ _).2 ⟨_, hab, (M_tb hd (dig_lt _ _) j).2 ⟨hj, he.symm⟩⟩
      rw [h] at this; exact absurd this (by simp)
    · intro h
      cases hb : (badP y (prs i0 k)).testBit j
      · rfl
      · obtain ⟨ab, hab, hM⟩ := (badP_tb _ _ _).1 hb
        obtain ⟨c, hc, d, hd, rfl⟩ := prs_mem i0 k hab
        exact absurd ((M_tb hd (dig_lt _ _) j).1 hM).2.symm (h _ hab)

theorem bad_lt (pre : List ℕ) (i0 k : ℕ) : bad pre i0 k < 2 ^ 720 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  induction pre generalizing i0 with
  | nil => simp [bad]
  | cons y ys ih =>
    show (badP y (prs i0 k) ||| bad ys (i0 + 1) k).testBit j = false
    rw [Nat.testBit_or, ih, Bool.or_false]
    cases hb : (badP y (prs i0 k)).testBit j
    · rfl
    · obtain ⟨ab, hab, hM⟩ := (badP_tb _ _ _).1 hb
      obtain ⟨c, hc, d, hd, rfl⟩ := prs_mem i0 k hab
      have := ((M_tb hd (dig_lt _ _) j).1 hM).1
      omega

theorem mem_bitsOf : ∀ n g, g < 2 ^ n → ∀ j, (j ∈ bitsOf n g ↔ g.testBit j = true) := by
  intro n
  induction n with
  | zero =>
    intro g hg j
    obtain rfl : g = 0 := by simpa using hg
    simp [bitsOf]
  | succ n ih =>
    intro g hg j
    by_cases h0 : g = 0
    · subst h0; simp [bitsOf]
    · have hb : Nat.beq g 0 = false := by
        cases h : Nat.beq g 0
        · rfl
        · exact absurd ((beq_iff _ _).1 h) h0
      show j ∈ cond (Nat.beq g 0) [] (Nat.log2 g :: bitsOf n (Nat.xor g (2 ^ Nat.log2 g))) ↔ _
      rw [hb, cond_false]
      have hl : g.log2 < n + 1 := (Nat.log2_lt h0).2 hg
      have hx : ∀ i, (Nat.xor g (2 ^ g.log2)).testBit i = (g.testBit i ^^ decide (g.log2 = i)) := by
        intro i
        show (g ^^^ 2 ^ g.log2).testBit i = _
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
      have hlt : Nat.xor g (2 ^ g.log2) < 2 ^ n := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [hx]
        rcases Nat.lt_or_ge g.log2 i with h | h
        · have : g.testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) h))
          rw [this]; simp; omega
        · have he : g.log2 = i := by omega
          rw [← he, Nat.testBit_log2 h0]; simp
      rw [List.mem_cons, ih _ hlt, hx]
      by_cases hj : g.log2 = j
      · subst hj; simp [Nat.testBit_log2 h0]
      · simp [hj, Ne.symm hj]

set_option maxRecDepth 20000 in
theorem tb_ALL (i : ℕ) : ALL.testBit i = decide (i < 720) := Nat.testBit_two_pow_sub_one 720 i

theorem mem_PL (x : ℕ) : x ∈ PL ↔ ∃ j < 720, PL.getD j 0 = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, D_len ▸ hj, getD_el hj⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, D_len ▸ hj, (getD_el _).symm⟩

theorem mem_cands (pre : List ℕ) (k x : ℕ) :
    x ∈ (bitsOf 720 (Nat.xor ALL (bad pre 0 k))).map (fun j => PL.getD j 0) ↔ x ∈ PL ∧ okS pre 0 k x := by
  have hlt : Nat.xor ALL (bad pre 0 k) < 2 ^ 720 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    show (ALL ^^^ bad pre 0 k).testBit i = false
    rw [Nat.testBit_xor, tb_ALL,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bad_lt pre 0 k) (Nat.pow_le_pow_right (by norm_num) hi))]
    simp; omega
  rw [List.mem_map, mem_PL]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_bitsOf _ _ hlt] at hj
    change (ALL ^^^ bad pre 0 k).testBit j = true at hj
    rw [Nat.testBit_xor, tb_ALL] at hj
    have hj7 : j < 720 := by
      by_contra h; rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bad_lt pre 0 k)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hj; simp at hj; omega
    have hb : (bad pre 0 k).testBit j = false := by
      cases h : (bad pre 0 k).testBit j
      · rfl
      · rw [h] at hj; simp at hj; omega
    exact ⟨⟨j, hj7, rfl⟩, (bad_tb pre 0 k j hj7).1 hb⟩
  · rintro ⟨⟨j, hj, rfl⟩, h⟩
    refine ⟨j, ?_, rfl⟩
    rw [mem_bitsOf _ _ hlt]
    change (ALL ^^^ bad pre 0 k).testBit j = true
    rw [Nat.testBit_xor, tb_ALL, (bad_tb pre 0 k j hj).2 h]
    simp; omega

theorem mem_ext (k : ℕ) (L : List (List ℕ)) (l : List ℕ) :
    l ∈ ext k L ↔ ∃ pre ∈ L, ∃ x, (x ∈ PL ∧ okS pre 0 k x) ∧ l = pre ++ [x] := by
  unfold ext
  rw [List.mem_flatMap]
  refine exists_congr fun pre => and_congr_right fun _ => ?_
  have e : (bitsOf 720 (Nat.xor ALL (bad pre 0 k))).map (fun j => pre ++ [PL.getD j 0]) =
      ((bitsOf 720 (Nat.xor ALL (bad pre 0 k))).map (fun j => PL.getD j 0)).map (fun x => pre ++ [x]) := by
    rw [List.map_map]; rfl
  rw [e, List.mem_map]
  simp only [mem_cands]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem okS_range' (x : ℕ → ℕ) (k y : ℕ) : ∀ n i0, okS ((List.range' i0 n).map x) i0 k y ↔
    ∀ i, i0 ≤ i → i < i0 + n → ∀ ab ∈ prs i k, digN (x i) ab.1 ≠ digN y ab.2 := by
  intro n
  induction n with
  | zero => intro i0; simp only [List.range'_zero, List.map_nil, okS, true_iff]; intro i h1 h2; omega
  | succ n ih =>
    intro i0
    rw [List.range'_succ, List.map_cons, okS, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi1 hi2
      rcases Nat.eq_or_lt_of_le hi1 with h | h
      · subst h; exact h1
      · exact h2 i (by omega) (by omega)
    · intro h
      exact ⟨h i0 le_rfl (by omega), fun i hi1 hi2 => h i (by omega) (by omega)⟩

theorem okS_range (x : ℕ → ℕ) (k y n : ℕ) : okS ((List.range n).map x) 0 k y ↔
    ∀ i < n, ∀ ab ∈ prs i k, digN (x i) ab.1 ≠ digN y ab.2 := by
  rw [List.range_eq_range', okS_range']
  simp

theorem D_c0 : c0 ∈ PL := by decide +kernel

theorem mem_lev (k : ℕ) (l : List ℕ) : l ∈ lev k ↔ ∃ x : ℕ → ℕ, l = (List.range (k + 1)).map x ∧
    x 0 = c0 ∧ (∀ r ≤ k, x r ∈ PL) ∧
    ∀ i j, i < j → j ≤ k → ∀ ab ∈ prs i j, digN (x i) ab.1 ≠ digN (x j) ab.2 := by
  induction k generalizing l with
  | zero =>
    show l ∈ [[c0]] ↔ _
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ => c0, rfl, rfl, fun _ _ => D_c0, fun i j h1 h2 => by omega⟩
    · rintro ⟨x, rfl, h0, -, -⟩
      simp [h0]
  | succ k ih =>
    show l ∈ ext (k + 1) (lev k) ↔ _
    rw [mem_ext]
    constructor
    · rintro ⟨pre, hpre, y, ⟨hy, hok⟩, rfl⟩
      obtain ⟨x, rfl, h0, hP, hpair⟩ := (ih pre).1 hpre
      rw [okS_range] at hok
      refine ⟨fun r => if r ≤ k then x r else y, ?_, by simp [h0], ?_, ?_⟩
      · have e1 : (List.range (k + 1)).map (fun r => if r ≤ k then x r else y) = (List.range (k + 1)).map x :=
          List.map_congr_left (fun r hr => by rw [List.mem_range] at hr; simp [show r ≤ k by omega])
        rw [show List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] from List.range_succ,
          List.map_append, e1]
        simp
      · intro r hr
        by_cases h : r ≤ k
        · simp [h, hP r h]
        · simp [h, hy]
      · intro i j hij hj
        by_cases h : j ≤ k
        · simp only [show i ≤ k by omega, h, if_true]
          exact hpair i j hij h
        · simp only [show i ≤ k by omega, h, if_true, if_false]
          have : j = k + 1 := by omega
          subst this
          exact hok i (by omega)
    · rintro ⟨x, rfl, h0, hP, hpair⟩
      refine ⟨(List.range (k + 1)).map x, (ih _).2 ⟨x, rfl, h0, fun r hr => hP r (by omega),
        fun i j hij hj => hpair i j hij (by omega)⟩, x (k + 1), ⟨hP _ le_rfl, ?_⟩, ?_⟩
      · rw [okS_range]
        intro i hi
        exact hpair i (k + 1) hi le_rfl
      · rw [show List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] from List.range_succ,
          List.map_append]; rfl

theorem decr_pw : ∀ l : List ℕ, decr l = true → l.Pairwise (fun a b => b < a)
  | [] => fun _ => List.Pairwise.nil
  | [_] => fun _ => List.pairwise_singleton _ _
  | a :: b :: t => by
    intro h
    simp only [decr, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := decr_pw (b :: t) h.2
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact lt_trans ((List.pairwise_cons.1 ih).1 y hy) h.1

theorem lev_nodup : (lev 5).Nodup := by
  apply List.Nodup.of_map key
  exact (decr_pw _ D_lev.2).imp (fun h => ne_of_gt h)

/-! ## Rows -/

def decodeF (x : ℕ) : Fin 6 → Fin 6 := fun c => ⟨digN x (3 * c) % 6, Nat.mod_lt _ (by norm_num)⟩

def codeF (f : Fin 6 → Fin 6) : ℕ :=
  (f 0 : ℕ) + 8 * ((f 1 : ℕ) + 8 * ((f 2 : ℕ) + 8 * ((f 3 : ℕ) + 8 * ((f 4 : ℕ) + 8 * (f 5 : ℕ)))))

theorem D_code : ∀ x ∈ PL, codeF (decodeF x) = x := by decide +kernel

theorem D_inj : ∀ x ∈ PL, Function.Injective (decodeF x) := by decide +kernel

theorem D_c0' : ∀ c, decodeF c0 c = c := by decide +kernel

theorem code_id : codeF (fun c => c) = c0 := by decide +kernel

theorem dig_code (f : Fin 6 → Fin 6) (c : Fin 6) : digN (codeF f) (3 * c) = f c := by
  have e : ∀ y a : ℕ, digN y a = y / 2 ^ a % 8 := by
    intro y a
    show (7 &&& (y >>> a)) = _
    rw [Nat.and_comm, show (7 : ℕ) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  rw [e]
  have h0 := (f 0).isLt; have h1 := (f 1).isLt; have h2 := (f 2).isLt
  have h3 := (f 3).isLt; have h4 := (f 4).isLt; have h5 := (f 5).isLt
  unfold codeF
  fin_cases c <;> simp <;> omega

theorem code_inj {f f' : Fin 6 → Fin 6} (h : codeF f = codeF f') : f = f' := by
  funext c
  apply Fin.ext
  rw [← dig_code f c, ← dig_code f' c, h]

theorem dig_dec {x : ℕ} (hx : x ∈ PL) (c : Fin 6) : digN x (3 * c) = decodeF x c := by
  conv_lhs => rw [← D_code x hx]
  exact dig_code _ c

theorem inj_mem (f : Fin 6 → Fin 6) (hf : Function.Injective f) : codeF f ∈ PL := by
  classical
  set I := (Finset.univ : Finset (Fin 6 → Fin 6)).filter Function.Injective with hI
  set S := (PL.map decodeF).toFinset with hS
  have hSI : S ⊆ I := by
    intro g hg
    rw [hS, List.mem_toFinset, List.mem_map] at hg
    obtain ⟨x, hx, rfl⟩ := hg
    rw [hI, mem_filter]; exact ⟨mem_univ _, D_inj x hx⟩
  have hcI : I.card = 720 := by
    rw [hI, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq]
    simp [Nat.descFactorial]
  have hcS : S.card = 720 := by
    rw [hS, List.toFinset_card_of_nodup, List.length_map, D_len]
    refine List.Nodup.map_on ?_ ?_
    · intro x hx y hy h
      rw [← D_code x hx, ← D_code y hy, h]
    · have := (decr_pw PL.reverse (by decide +kernel)).imp (fun h => ne_of_gt h)
      exact List.nodup_reverse.1 this
  have hSeq : S = I := eq_of_subset_of_card_le hSI (by rw [hcI, hcS])
  have : f ∈ S := by rw [hSeq, hI, mem_filter]; exact ⟨mem_univ _, hf⟩
  rw [hS, List.mem_toFinset, List.mem_map] at this
  obtain ⟨x, hx, rfl⟩ := this
  rw [D_code x hx]; exact hx

/-! ## Validity row by row -/

/-- cells in column `c` of row `i` and column `d` of row `j ≠ i` are peers -/
def rel (i j : ℕ) (c d : Fin 6) : Prop :=
  (c : ℕ) = d ∨ (i / 2 = j / 2 ∧ (c : ℕ) / 3 = (d : ℕ) / 3) ∨ (i / 3 = j / 3 ∧ (c : ℕ) / 2 = (d : ℕ) / 2)

instance (i j : ℕ) (c d : Fin 6) : Decidable (rel i j c d) := by unfold rel; infer_instance

theorem D_prs : ∀ i < 6, ∀ j < 6, ∀ c d : Fin 6, (rel i j c d ↔ (3 * (c : ℕ), 3 * (d : ℕ)) ∈ prs i j) := by
  decide +kernel

theorem pair_of {i j : ℕ} (hi : i < 6) (hj : j < 6) {x y : ℕ} {p q : Fin 6 → Fin 6}
    (hx : ∀ c : Fin 6, digN x (3 * c) = p c) (hy : ∀ d : Fin 6, digN y (3 * d) = q d) :
    (∀ ab ∈ prs i j, digN x ab.1 ≠ digN y ab.2) ↔ ∀ c d : Fin 6, rel i j c d → p c ≠ q d := by
  constructor
  · intro h c d hr he
    apply h _ ((D_prs i hi j hj c d).1 hr)
    simp only [hx, hy, he]
  · intro h ab hab he
    obtain ⟨c, hc, d, hd, rfl⟩ := prs_mem i j hab
    have hr := (D_prs i hi j hj ⟨c, hc⟩ ⟨d, hd⟩).2 hab
    apply h _ _ hr
    apply Fin.ext
    rw [← hx, ← hy]; exact he

theorem valid_iff (g : Grid) : Valid g ↔ (∀ r, Function.Injective (g r)) ∧
    ∀ i j : Fin 6, i < j → ∀ c d, rel i j c d → g i c ≠ g j d := by
  constructor
  · intro h
    refine ⟨fun r c c' he => ?_, fun i j hij c d hr => h i c j d ⟨?_, ?_⟩⟩
    · by_contra hc
      exact h r c r c' ⟨fun e => hc (Prod.mk.inj e).2, Or.inl rfl⟩ he
    · intro e; exact absurd (Prod.mk.inj e).1 (ne_of_lt hij)
    · rcases hr with h1 | h1 | h1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
  · rintro ⟨hinj, hx⟩ r c r' c' ⟨hne, hp⟩
    by_cases hr : r = r'
    · subst hr
      intro he
      exact hne (by rw [hinj r he])
    · have key : ∀ (a b : Fin 6) (e f : Fin 6), a ≠ b →
          (a = b ∨ e = f ∨ ((a : ℕ) / 2 = (b : ℕ) / 2 ∧ (e : ℕ) / 3 = (f : ℕ) / 3) ∨
            ((a : ℕ) / 3 = (b : ℕ) / 3 ∧ (e : ℕ) / 2 = (f : ℕ) / 2)) → rel a b e f := by
        intro a b e f hab h
        rcases h with h | h | h | h
        · exact absurd h hab
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rcases lt_or_gt_of_ne hr with h | h
      · exact hx r r' h c c' (key r r' c c' hr hp)
      · have hp' : r' = r ∨ c' = c ∨ ((r' : ℕ) / 2 = (r : ℕ) / 2 ∧ (c' : ℕ) / 3 = (c : ℕ) / 3) ∨
            ((r' : ℕ) / 3 = (r : ℕ) / 3 ∧ (c' : ℕ) / 2 = (c : ℕ) / 2) := by
          rcases hp with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr (Or.inl h1.symm)
          · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm⟩))
        exact (hx r' r h c' c (key r' r c' c (Ne.symm hr) hp')).symm

/-! ## Canonical grids -/

def canon : Set Grid := {g | Valid g ∧ ∀ c, g 0 c = c}

def fi (r : ℕ) : Fin 6 := ⟨r % 6, Nat.mod_lt _ (by norm_num)⟩

def enc (g : Grid) : List ℕ := (List.range 6).map (fun r => codeF (g (fi r)))

theorem fi_val {r : ℕ} (h : r < 6) : ((fi r : Fin 6) : ℕ) = r := Nat.mod_eq_of_lt h

theorem enc_mem {g : Grid} (hv : Valid g) (h0 : ∀ c, g 0 c = c) : enc g ∈ lev 5 := by
  obtain ⟨hinj, hx⟩ := (valid_iff g).1 hv
  refine (mem_lev 5 _).2 ⟨fun r => codeF (g (fi r)), rfl, ?_, fun r _ => inj_mem _ (hinj _), ?_⟩
  · show codeF (g 0) = c0
    rw [show g 0 = fun c => c from funext h0, code_id]
  · intro i j hij hj
    rw [pair_of (by omega) (by omega) (dig_code _) (dig_code _)]
    have := hx (fi i) (fi j) (by rw [Fin.lt_def, fi_val (by omega), fi_val (by omega)]; exact hij)
    rwa [fi_val (by omega), fi_val (by omega)] at this

theorem dec_of {l : List ℕ} (hl : l ∈ lev 5) : ∃ g ∈ canon, enc g = l := by
  obtain ⟨x, rfl, h0, hP, hpair⟩ := (mem_lev 5 l).1 hl
  refine ⟨fun r c => decodeF (x r) c, ⟨(valid_iff _).2 ⟨fun r => D_inj _ (hP r (by omega)), ?_⟩, ?_⟩, ?_⟩
  · intro i j hij
    rw [← pair_of (by omega) (by omega) (dig_dec (hP i (by omega))) (dig_dec (hP j (by omega)))]
    exact hpair i j hij (by omega)
  · intro c; show decodeF (x 0) c = c; rw [h0, D_c0']
  · unfold enc
    apply List.map_congr_left
    intro r hr
    rw [List.mem_range] at hr
    show codeF (decodeF (x (fi r))) = x r
    rw [fi_val hr, D_code _ (hP r (by omega))]

theorem enc_inj : Set.InjOn enc canon := by
  intro g _ g' _ h
  funext r
  have := List.map_inj_left.1 h r (List.mem_range.2 r.isLt)
  simp only [fi, Nat.mod_eq_of_lt r.isLt] at this
  exact code_inj this

theorem card_canon : canon.ncard = 1936 := by
  have himg : enc '' canon = ((lev 5).toFinset : Set (List ℕ)) := by
    ext l
    rw [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact enc_mem hg.1 hg.2
    · exact dec_of
  rw [← enc_inj.ncard_image, himg, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup lev_nodup, D_lev.1]

/-! ## Digit permutations -/

theorem perm_valid (σ : Equiv.Perm (Fin 6)) {g : Grid} (hg : Valid g) : Valid (fun r c => σ (g r c)) :=
  fun r c r' c' hp he => hg r c r' c' hp (σ.injective he)

theorem norm_ex {g : Grid} (hg : Valid g) :
    ∃ σ : Equiv.Perm (Fin 6), ∃ h ∈ canon, ∀ r c, g r c = σ (h r c) := by
  have hb : Function.Bijective (g 0) := Finite.injective_iff_bijective.1 (((valid_iff g).1 hg).1 0)
  set σ := Equiv.ofBijective (g 0) hb
  refine ⟨σ, fun r c => σ.symm (g r c), ⟨perm_valid σ.symm hg, fun c => ?_⟩, fun r c => by simp⟩
  show σ.symm (g 0 c) = c
  rw [Equiv.symm_apply_eq]; rfl

theorem canon_eq {σ τ : Equiv.Perm (Fin 6)} {h h' : Grid} (hh : h ∈ canon) (hh' : h' ∈ canon)
    (e : ∀ r c, σ (h r c) = τ (h' r c)) : σ = τ ∧ h = h' := by
  have hst : σ = τ := by
    ext c
    have := e 0 c
    rw [hh.2, hh'.2] at this
    rw [this]
  subst hst
  exact ⟨rfl, funext fun r => funext fun c => σ.injective (e r c)⟩

theorem result : type_of% @OMA.S_mo_343345.main := by
  constructor
  · set cl := fun g => {h : Grid | Valid h ∧ DigitEquiv g h} with hcl
    have hcl_eq : ∀ σ : Equiv.Perm (Fin 6), ∀ g h : Grid, (∀ r c, g r c = σ (h r c)) → cl g = cl h := by
      intro σ g h e
      rw [hcl]
      ext k
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨τ, hτ⟩; exact ⟨σ.trans τ, fun r c => by rw [hτ, e]; rfl⟩
      · rintro ⟨τ, hτ⟩; exact ⟨σ.symm.trans τ, fun r c => by rw [hτ, e]; simp⟩
    have himg : cl '' {g : Grid | Valid g} = cl '' canon := by
      apply Set.Subset.antisymm
      · rintro X ⟨g, hg, rfl⟩
        obtain ⟨σ, h, hh, e⟩ := norm_ex hg
        exact ⟨h, hh, (hcl_eq σ g h e).symm⟩
      · exact Set.image_mono (fun g hg => hg.1)
    have hinj : Set.InjOn cl canon := by
      intro g hg g' hg' he
      have hm : g' ∈ cl g' := ⟨hg'.1, 1, fun r c => rfl⟩
      rw [← he] at hm
      obtain ⟨τ, hτ⟩ := hm.2
      exact (canon_eq hg hg' (σ := τ) (τ := 1) (fun r c => (hτ r c).symm)).2
    rw [himg, hinj.ncard_image, card_canon]
  · have hset : {g : Grid | Valid g} = (fun p : Equiv.Perm (Fin 6) × Grid => fun r c => p.1 (p.2 r c)) ''
        ((Set.univ : Set (Equiv.Perm (Fin 6))) ×ˢ canon) := by
      ext g
      constructor
      · intro hg
        obtain ⟨σ, h, hh, e⟩ := norm_ex hg
        exact ⟨(σ, h), ⟨Set.mem_univ _, hh⟩, funext fun r => funext fun c => (e r c).symm⟩
      · rintro ⟨⟨σ, h⟩, hp, rfl⟩
        exact perm_valid σ hp.2.1
    have hinj : Set.InjOn (fun p : Equiv.Perm (Fin 6) × Grid => fun r c => p.1 (p.2 r c))
        ((Set.univ : Set (Equiv.Perm (Fin 6))) ×ˢ canon) := by
      rintro ⟨σ, h⟩ hp ⟨τ, h'⟩ hp' e
      have e' : ∀ r c, σ (h r c) = τ (h' r c) := fun r c => congrFun (congrFun e r) c
      obtain ⟨rfl, rfl⟩ := canon_eq hp.2 hp'.2 e'
      rfl
    rw [hset, hinj.ncard_image, Set.ncard_prod, Set.ncard_univ, card_canon,
      Nat.card_eq_fintype_card, Fintype.card_perm]
    simp [Nat.factorial]

end OMA.Helpers_mo_343345

theorem OMA.solution : type_of% @OMA.S_mo_343345.main := OMA.Helpers_mo_343345.result
