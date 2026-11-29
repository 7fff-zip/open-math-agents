import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib.Data.Finset.Card
namespace TwoFour

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev DB := List Clause

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l
def Model (v : Nat → Bool) (db : DB) : Prop := ∀ c ∈ db, Sat v c
end TwoFour

namespace TwoFour

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def points := List.finRange 16
def after (a : P) := points.filter (a < ·)
def turn (a b c : P) := 256*a.val + 16*b.val + c.val
def span (a d : P) := 4096 + 16*a.val + d.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (s : P → P → Bool) (n : Nat) :=
  if n < 4096 then g (digit (n/256)) (digit (n/16)) (digit n)
  else s (digit ((n-4096)/16)) (digit (n-4096))

theorem value_turn (g : Table) (s) (a b c : P) : value g s (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  rw [if_pos (by omega)]
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

set_option maxRecDepth 10000 in
theorem value_span (g : Table) (s) (a d : P) : value g s (span a d) = s a d := by
  have ha := a.isLt; have hd := d.isLt
  unfold value span
  rw [if_neg (by omega), show 4096 + 16 * a.val + d.val - 4096 = 16 * a.val + d.val by omega]
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : DB := [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]
def quads (a b c d : P) : DB :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w ++
    [[(x,false),(w,false),(span a d,true)], [(x,true),(w,true),(span a d,false)]]

def pentads (a b c d e : P) : DB :=
  let x := turn a b c; let y := turn b c d; let z := turn c d e
  [[(x,false),(y,false),(z,false)],[(x,true),(y,true),(z,true)]]

def inputs : DB :=
  points.flatMap fun a => (after a).flatMap fun b => (after b).flatMap fun c =>
    (after c).flatMap fun d => quads a b c d ++ (after d).flatMap (pentads a b c d)

def Packet (g : Table) := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
end TwoFour
namespace Hinted
open TwoFour

abbrev Mask := Clause

def literalOrder (a b : Lit) : Bool :=
  if a.1 = b.1 then !a.2 || b.2 else a.1 < b.1

def insertLit (l : Lit) : Clause → Clause
  | [] => [l]
  | r :: rs =>
    if l = r then r :: rs
    else if literalOrder l r then l :: r :: rs else r :: insertLit l rs

theorem mem_insertLit (x l : Lit) (ls : Clause) :
    x ∈ insertLit l ls ↔ x = l ∨ x ∈ ls := by
  induction ls with
  | nil => simp [insertLit]
  | cons r rs ih =>
    by_cases he : l = r
    · subst r
      simp [insertLit]
    · by_cases ho : literalOrder l r = true
      · simp [insertLit, he, ho]
      · simp [insertLit, he, ho, ih, or_left_comm]

def join (a b : Clause) : Clause := a.foldr insertLit b

theorem mem_join (x : Lit) (a b : Clause) : x ∈ join a b ↔ x ∈ a ∨ x ∈ b := by
  induction a with
  | nil => simp [join]
  | cons y ys ih =>
    change x ∈ insertLit y (join ys b) ↔ _
    simp [mem_insertLit, ih, or_assoc]

def mask (clause : Clause) : Mask := join clause []

def tautology : Mask := [(0,false),(0,true)]

theorem tautology_sat (v : Nat → Bool) : Sat v tautology := by
  refine ⟨(0,v 0), ?_, rfl⟩
  cases hv : v 0 <;> simp [tautology]

theorem mask_sound (v) (clause : Clause) : Sat v clause → Sat v (mask clause) := by
  simp [Sat, mask, mem_join]

def resolve (a b : Mask) : Mask :=
  match a.find? (fun l => b.contains (flip l)) with
  | none => a
  | some p => join (a.filter (· != p)) (b.filter (· != flip p))

theorem resolve_sound {v a b} (ha : Sat v a) (hb : Sat v b) :
    Sat v (resolve a b) := by
  unfold resolve
  split
  · exact ha
  next pivot _ =>
    have drop {clause : Clause} (h : Sat v clause) (p : Lit) (hn : ¬Holds v p) :
        Sat v (clause.filter (· != p)) := by
      obtain ⟨l, hm, hv⟩ := h
      refine ⟨l, List.mem_filter.mpr ⟨hm, ?_⟩, hv⟩
      exact bne_iff_ne.mpr (fun he => hn (he ▸ hv))
    have kept : Sat v (List.filter (· != pivot) a) ∨ Sat v (List.filter (· != flip pivot) b) := by
      by_cases h : Holds v pivot
      · right
        apply drop hb
        rcases pivot with ⟨i, t⟩
        cases t <;> simp_all [Holds, TwoFour.flip]
      · exact Or.inl (drop ha _ h)
    rcases kept with ⟨l, hl, hv⟩ | ⟨l, hl, hv⟩
    · exact ⟨l, (mem_join _ _ _).mpr (Or.inl hl), hv⟩
    · exact ⟨l, (mem_join _ _ _).mpr (Or.inr hl), hv⟩

end Hinted
namespace Hinted
open TwoFour

def trueRow : TwoFour.Clause := [(0,true),(0,false)]

def premise (guard : DB) (code : Nat) : TwoFour.Clause :=
  let tag := code%16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  if tag = 15 then guard[code/16]?.getD trueRow
  else if a < b ∧ b < c ∧ c < d then
    if tag < 10 then (quads a b c d)[tag]?.getD trueRow
    else if d < e then (pentads a b c d e)[tag-10]?.getD trueRow else trueRow
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat,Holds,trueRow]

theorem read_sat {v db} (hm : Model v db) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

theorem localModels {v} (hm : Model v inputs) {a b c d : P}
    (ab : a < b) (bc : b < c) (cd : c < d) : Model v (quads a b c d) ∧
      ∀ e, d < e → Model v (pentads a b c d e) := by
  have mem (row) (h : row ∈ quads a b c d ++ (after d).flatMap (pentads a b c d)) : Sat v row := by
    apply hm
    simp only [inputs,List.mem_flatMap,after,List.mem_filter,decide_eq_true_eq]
    exact ⟨a,by simp [points],b,⟨by simp [points],ab⟩,c,⟨by simp [points],bc⟩,d,⟨by simp [points],cd⟩,h⟩
  constructor
  · exact fun r hr => mem r (List.mem_append_left _ hr)
  · intro e de r hr
    apply mem r
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,by simp [after,points,de],hr⟩)

theorem premise_sat {v guard} (hm : Model v inputs) (hg : Model v guard) (code : Nat) :
    Sat v (premise guard code) := by
  simp only [premise]
  split
  · exact read_sat hg _
  · split
    next h =>
      have m := localModels hm h.1 h.2.1 h.2.2
      split
      · exact read_sat m.1 _
      · split
        next de => exact read_sat (m.2 _ de) _
        next => exact trueRow_sat v
    next => exact trueRow_sat v

end Hinted
/-
A certificate states the clause obtained at every step. To check a row,
resolve its references against concrete earlier clauses. This prevents the
kernel from expanding the same earlier derivation many times.
-/
namespace Hinted
open TwoFour

def unpackLits : Nat → Nat → Mask
  | 0, _ => []
  | fuel + 1, code =>
    if code = 0 then [] else
      let literal := code % 16384
      (literal / 2 - 1, literal % 2 == 1) :: unpackLits fuel (code / 16384)

def unpack (code : Nat) : Mask := unpackLits 32 code

def lookup (premise : Nat → Mask) (saved : Nat → Nat) (base i j : Nat) : Mask :=
  if j < base then premise j
  else if j - base < i then unpack (saved (j - base))
  else tautology

theorem lookup_sat {v premise saved base i}
    (hp : ∀ j, Sat v (premise j)) (prev : ∀ j < i, Sat v (unpack (saved j))) (j : Nat) :
    Sat v (lookup premise saved base i j) := by
  unfold lookup
  split
  · exact hp _
  · split
    · exact prev _ (by assumption)
    · exact tautology_sat _

def unpackRef (code : Nat) : Nat × Nat :=
  let low := code % 4096
  if low = 0 then (4094 + (code / 4096) % 4096, code / 16777216)
  else (low - 1, code / 4096)

def chain (read : Nat → Mask) : Nat → Nat → Mask → Mask
  | 0, _, a => a
  | n+1, code, a =>
    if code = 0 then a
    else
      let (i, rest) := unpackRef code
      chain read n rest (resolve a (read i))

theorem chain_sat {v read} (hr : ∀ i, Sat v (read i)) (fuel code : Nat)
    {a} (ha : Sat v a) : Sat v (chain read fuel code a) := by
  induction fuel generalizing code a with
  | zero => exact ha
  | succ n ih =>
    simp only [chain]
    split
    · exact ha
    · exact ih _ (resolve_sound ha (hr _))

def deriveRow (read : Nat → Mask) (code : Nat) : Mask :=
  let (i, rest) := unpackRef code
  chain read 128 rest (read i)

theorem derive_sat {v read} (hr : ∀ i, Sat v (read i)) (code : Nat) :
    Sat v (deriveRow read code) := chain_sat hr _ _ (hr _)

end Hinted

/-! This case derives the empty clause with a resolution certificate.
Each row states its resolvent and identifies the earlier clauses used.
Lean checks every row against those clauses by kernel reduction. -/
namespace TwoFour

theorem model_of_constraints (g : Table) (s : P → P → Bool)
    (hp : Packet g)
    (noRun : ∀ a b c d e, a < b → b < c → c < d → d < e →
      ∀ t, g a b c = t → g b c d = t → g c d e = t → False)
    (ends : ∀ a b c d, a < b → b < c → c < d →
      ∀ t, g a b c = t → g b c d = t → s a d = t) :
    Model (value g s) inputs := by
  intro row hr
  simp only [inputs,List.mem_flatMap,after,List.mem_filter,decide_eq_true_eq] at hr
  obtain ⟨a,_,b,⟨_,ab⟩,c,⟨_,bc⟩,d,⟨_,cd⟩,h⟩ := hr
  rcases List.mem_append.mp h with h | h
  · have pa := hp a b c d ab bc cd
    have pos := ends a b c d ab bc cd true
    have neg := ends a b c d ab bc cd false
    simp [quads,stripe] at h
    rcases h with h|h|h|h|h|h|h|h|h|h <;> subst row <;>
      simp [Sat,Holds,value_turn,value_span] <;> grind
  · simp only [List.mem_flatMap,List.mem_filter,decide_eq_true_eq] at h
    obtain ⟨e,⟨_,de⟩,hr⟩ := h
    have nt := noRun a b c d e ab bc cd de true
    have nf := noRun a b c d e ab bc cd de false
    simp [pentads] at hr
    rcases hr with h|h <;> subst row <;> simp [Sat,Holds,value_turn] <;> grind

end TwoFour

namespace Hinted
open TwoFour

theorem advance {v premise saved base i}
    (hp : ∀ j, Sat v (premise j))
    (prev : ∀ j < i, Sat v (unpack (saved j)))
    (row : Nat) (ok : decide (deriveRow (lookup premise saved base i) row = unpack (saved i)) = true) :
    ∀ j < i + 1, Sat v (unpack (saved j)) := by
  intro j hj
  by_cases h : j < i
  · exact prev j h
  have e : j = i := by omega
  subst j
  have hr := derive_sat (lookup_sat hp prev (base := base)) row
  rwa [of_decide_eq_true ok] at hr

end Hinted

namespace Hinted
open TwoFour
def guard : DB := [[(1656,true)],[(1657,true)],[(1673,true)],[(1929,true)]]
def inputCode (i : Nat) : Nat :=
  let j := i / 48
  let block := (if j < 28 then (if j < 14 then (if j < 7 then (if j < 3 then (if j < 1 then 0x65102094108084100074109074108074103074102064102064100054108054103054102054101054100093108073109073108073106073102073101073100063100053109053103053102053100043103043102043100092109092108072109072108072104072103072100052108052106052105052102052100042106042103042102042100032102032101032100 else (if j < 2 then 0x543090543050543030543020762090762030952090752090752080752060752020652040a4202094209094208074209074208074202074200064204054208054207054206054203054202093209073209073208073202063204053209053206053203053202053200043204043203043202043200098108097108076109076103095108075108075103075102075100 else 0xa42180942190942180942100742190742180742130742120742110542170542160542150542110a32180932190732190732180732160732120732110532150532130532120432170432160432130432120975080765090b74090764090754090754020654040654000ba308076309095309075309075308075302065304065300094309074309074304074300064302)) else (if j < 5 then (if j < 4 then 0x754190754180754150754110d93190a93190a73180973180873170a63190a63130963190763190763110a53180953190753190753180753150a43190943190943160743190743180743120543170543160543110543100a92190a82190a72180972180972140972100872150a62190a62180962190762190762130a5218095219085215075219075218075213075210 else 0xa43250943290943240843250743280743240743230743220643260543250543210543200d97190a97180a87180987180987160d96190d96120a96190a76190d85180d85130a85180985180a75180975180875150a65190965120765190765130a94190984180d74180a74190a74180974180974150874170a64190964190764190a54190a5418095419095418095413) else (if j < 6 then 0xc93290b93290a93290d83280c83280b83280a83280a83210983280d73240c73280b73250a73280a73250973280973220973200873270b63290b63240a63290a63280a63240963290963270963240763290763230b53250b53240a53280a53270a53250a53240a53210953290953240953220853260853250753280753230753220753210653260b43280b43250a4328 else 0xa74280974280974260974200874270d64290b64290b64240a64290a64280a64240a64230964290964280964260964240764290764230b54290b54280b54250a54280a54250a54240954290954280954270954250954240854270854240754280754230754220754210654260654240654210dc3280db3290db3280cb3290cb3280da3280ca3280ba3290ba3280d9329))) else (if j < 10 then (if j < 8 then 0xa75280a75270a75200975280975200875270875260d65290d65280c65240b65290b65240a65290a65280a65250a65240a65210965290965280965240965220965210765290765230dc4290db4290db4280cb4280da4290da4280ba4290ba4280ba4250d94290b94290a94290d84290d84280c84290c84280a84290a84280a84270a84230984280c74280b74280b7425 else (if j < 9 then 0xa87230987280987240dc6290db6290da6290ba6290d96290c96290c96240b96290a96290a96280d86290b86290a86290b76290dc5290dc5280db5290db5280cb5290cb5280da5290da5280ca5280ba5290ba5280d95290c95290b95290a95290a95270d85290d85280c85280b85280b85240b85200a85290a85280a85230a85210985280985260985220d75280b7528 else 0xd64390d64380b64390a64390a64380964390964340864300764330b54380b54370b54340a54390a54380a54370a54320954390954330854350754370754310754300654360dba290db9290cb9290da9290ca9290ca9280ba9290da8280ba8280db7280cb7280da7290da7280ba7280d97290c97290b97290a97290a97230d87290d87280c87290c87280b87280a8728)) else (if j < 12 then (if j < 11 then 0xb75380a75380a75300975380975360975320875370d65390d65380b65390b65310a65390a65300965390965340965320765330dc4390dc4380db4390db4380cb4380da4390da4380ca4380ba4390ba4380d94390d94340c94390b94390a94390d84380c84380b84380a84380a84370984380d74380d74350b74380a74380a7434097438097434097430087437087433 else 0x987360dc6390db6390cb6390da6390ca6390ba6390ba6310d96390d96320d96310c96390b96390a96390a96300d86390b86390a86390a76370976310ed5380dc5380db5390db5380cb5390cb5380ea5380da5390da5380ca5380ba5390ba5380d95390c95390b95390a95390a95360d85390d85380c85380b85380a85390a85380a85370a85330a85310985380d7538) else (if j < 13 then 0xb65400a65490a65440965490965440965430965400765430dba310cba380db9390db9320cb9390da9390da9320ba9390dc8380ca8380ca8340ba8380b98330a98330ed7390dc7380db7380cb7380ea7390da7390da7380ba7380d97390d97380d97350d97340b97390b97380e87390d87390d87380b87380b87350b87330a87390a87380a87350a87330a8730098738 else 0xd86490d86480d86470b86490b86480a86450b76450a76450976460dc5490dc5480db5490db5480cb5480ea5480da5490da5480ca5480ba5490ba5480d95490b95490a95490a95410d85490d85480c85480b85480b85450a85480a85470a85410985460985400d75480c75450b75480a75480a75450a75400975470975440975420875470d65490d65480c65440b6549)))) else (if j < 21 then (if j < 17 then (if j < 15 then 0xdb7480cb7480da7480ca7480ba7490ba7480ba7470d97490d97450c97490b97490b97410a97460a97410d87490d87480d87430c87480c87470c87450c87430b87480b87450b87430a87480a87450a87430a87400987480987460987440ed6490dc6490eb6490db6490cb6490da6490ca6490ba6490e96490d96490d96440d96420d96410c96490b96490a96490a9645 else (if j < 16 then 0xb96590b96520a96590a96560a96550a96540d86550c86550b86550a86570a86550986520c76550b76550a76550976560876560edb480fea490dca480dba480dba430dba420cba480cba430dc9490dc9420eb9490db9490db9420cb9490ea9490da9490da9480ca9490ba9400fd8480ed8480dc8410db8480cb8480da8480da8460ba8480ed7490ed7480dc7480db749 else 0xcb7580ea7590ea7580da7580da7550ba7580ba7510e97590d97590d97550d97530c97590b97550b97510a97530d87590d87580d87510c87580c87570c87550c87510b87580b87550b87530a87580a87550a87540a87530987560987520ed6590dc6590eb6590db6590cb6590ea6590da6590ca6590ca6570ba6590ba6570e96590d96590d96550d96510d96500c9659)) else (if j < 19 then (if j < 18 then 0xcba540cba530ed9590ed9580dc9590dc9580eb9590db9590db9570db9550db9520cb9590cb9520fa9540da9590da9570da9520ca9590ba9590ba9570ba9550ba9540ba9520ed8590ed8580ec8580dc8580eb8580db8580db8560db8510cb8580ea8580da8580da8560ca8580ba8580ba8560e98590d98510b98530a98570a98530ed7580dc7580dc7500db7580db755 else 0xba8600d98670b98670a98670ec7680dc7680db7680cb7680ea7690ea7680da7680da7660ca7680ba7620d97640b97660a97640e87680d87680d87620d87600c87680c87640b87680b87640b87620a87620a87600edb590edb580ecb590dcb590dcb580dcb530eda590eda580eca590eca580dca580dca530eba590eba580dba590dba580dba550dba530dba520cba58) else (if j < 20 then 0xdba670dba630dba620cba690cba600ed9690ed9650ed9640dc9690dc9620eb9690db9690db9670db9650db9600cb9690cb9620da9690da9640da9620da9600ca9690ca9660ca9620ba9690ba9650ba9640ba9620fd8680ed8680ed8660ed8640ec8680dc8680fb8680eb8680db8680db8640db8620cb8680cb8640fa8680ea8680da8680da8640ca8680ca8660ba866 else 0xdc9850fb9890eb9890db9890db9850cb9850fa9890ea9890ea9870da9890da9870ba9850dcb730dcb710eda730eba730dba730da9710dc8710db8750db8730db8710cb8750ea8770da8730da8710ca8730ba8730c98770b98770fed690feb690edb690fcb680ecb690ecb680dcb620fda680eda690eda650eca690eca680dca690dca620fba680eba690eba680dba69))) else (if j < 24 then (if j < 22 then 0xfdc880edc890edc880edc850edc840edc800feb890feb880fdb890fdb880fdb850edb880edb850edb840fcb890fcb880ecb880dcb880dcb860dcb850fea890fea880fda890fda880eda890eda880eda870eda860eda840fca890eca890eca880dca880fba890fba880eba880eba870dba880dba850cba870cba840fe9890fd9890ed9890ed9870fc9890ec9890dc989 else (if j < 23 then 0xa5210a95210a85210b75210b65210ac4210ab4210bb4210aa4210ba4210a94210a84210b74210b64210a54210b54210ac3210bb3210bb3210aa3210ba3210a93210a83210b73210b63210a53210b53210a43210b43210a0fedc70fedb50fedb30fdcb40fdcb10edcb00feca50edca40edba70edba60edba40dcba70dcba30fdb970dba920cba920fed890fed880fec88 else 0xb5410ba5410ba5410a95410a85410b75410b65410ac9310aa9310a98310aa7310ba7310a97310a87310bb6310aa6310a96310a76310ba5310b95310a85310b75310b65310ab4310ba4310b84310b74310b64310a54310b54310ac9210aa9210b98210ad7210ab7210ba7210b97210a87210bc6210ab6210aa6210a96210a76210bc5210bc5210ab5210bb5210aa5210b)) else (if j < 26 then (if j < 25 then 0x98320a97320a87320ba6320a96320a76320bd5320ba5320b95320a85320b75320b65320ac4320bc4320aa4320b94320a84320b64320a54320b54320ad9710ba9710ad8710bc8710bb8710ba8710b98710aed610aa9610a98610aa7610bb9510ad8510bc8510bb8510b98510aa7510a97510a87510ba6510ac9410ab8410b98410a97410a87410ba6410a96410a76410b else 0xa6530a96530a76530bb9430ba9430ba8430b98430ac7430bb6430aa6430a96430a86430b75430b65430acba20adb720bd9720bb8720b98720aa9620a98620acb520bba520bd9520aa9520ac8520bb8520ba8520b98520a97520a87520bc6520aa6520a96520a76520bd9420ac9420ac8420ba8420b98420a97420a87420bb6420aa6420a96420a75420b65420aa8320b) else (if j < 27 then 0xdb750bb8750ba8750b98750aed650ad9650ab9650aa9650a98650aa7650bba840bb9840b98740aea640ab9640aa9640aa8640bdb540ada540ad8540b98540a96540a76540beda30bed830ada830aa9830bcb730bba730bd9730bd8730ba8730b98730ad9630ac9630aa9630a98630aa7630bda530bda530aca530bba530bc8530bb8530ba8530b98530a97530ac6530a else 0xa5421a95421b95421a85421b85421a75421b65421aca321ab9321ba9321bd8321bc8321bb8321ba8321b98321ad7321bc7321bb7321ba7321b97321a87321bc6321ab6321aa6321a96321a76321bc5321bb5321bb5321aa5321ba5321a95321a85321b75321b65321ac4321bc4321ab4321bb4321aa4321ba4321a94321b94321a84321b74321b64321a54321b54321a))))) else (if j < 42 then (if j < 35 then (if j < 31 then (if j < 29 then 0xa9521bd8521bd8521ac8521bb8521ba8521ba8521a98521ad7521bc7521bb7521ba7521ba7521a97521a87521bd6521ac6521ab6521aa6521a96521a76521bda421aba421bd9421bb9421ad8421bc8421bb8421ba8421ba8421a98421ad7421ac7421bb7421ba7421ba7421a97421a87421b87421ad6421ac6421ab6421aa6421a96421a76421bc5421ab5421ba5421b else (if j < 30 then 0x65431adb921acb921ada921bda921aba921aea821bda821bba821bcb721bea721bda721bca721bba721bba721ad9721ac9721ab9721bb9721aa9721ad8721bc8721bb8721ba8721b98721aca621ad9621bd9621ac9621ab9621bb9621aa9621ba9621a98621ad7621bc7621bb7621ba7621bdb521acb521bea521bda521bda521aca521bd9521bc9521bb9521bb9521a else 0xba631ad9631bc9631ab9631aa9631ab8631ba8631b98631ab7631bdb531bfa531ada531bda531aca531bba531bd9531bd8531bc8531bb8531ba8531b98531a97531a87531bb6531aa6531a96531a76531bdb431ba9431bd8431bc8431bb8431ba8431b98431ad7431aa7431ba7431a97431a87431bc6431ab6431aa6431a96431a86431bc5431ba5431b85431b75431b)) else (if j < 33 then (if j < 32 then 0xba741bd9741bb9741bd8741bb8741ba8741b98741aba641bd9641ac9641ab9641aa9641ad8641b98641adb541bcb541ada541bca541bca541aba541bd9541bb9541aa9541bd8541bb8541ba8541b98541a97541a87541bc6541ab6541aa6541a96541a76541bdba31bdb931bba931bdb731bca731aba731ad9731bb9731ac8731bc8731ab8731ba8731b98731adb631a else 0xb5432aa5432ba5432a95432a85432b75432b65432acb981bba981bdb971bda971bed871bdb871bba871bed961aba861bea761b98761afed51bda951bda951aca951bba951bed851bdc851bba751bd9751bd8751bc8751bb8751ba8751b98751aed651adb651ad9651bd9651ac9651ab9651aa9651a98651aed941acb941bda941bca941bba941bca841bda741bda741a) else (if j < 34 then 0xd8532bc8532bb8532ba8532b98532ad7532bc7532bb7532ba7532ba7532a97532a87532bd6532ac6532ab6532bb6532aa6532a96532a76532bdb432aea432ada432ac9432bb9432aa9432ad8432bd8432ac8432bb8432ba8432ba8432a98432ac7432bb7432ba7432ba7432a97432a87432b87432ad6432ac6432ab6432aa6432a96432a76432bc5432bc5432ab5432b else 0xda932aca932aba932bba932aea832bda832bba832bda732bd9732bc9732ab9732aa9732ba9732ad8732bc8732bb8732ba8732b98732aca632bba632bba632ae9632ad9632ac9632ab9632bb9632aa9632ba9632ab8632ba8632b98632ac7632bb7632bdb532bdb532acb532bcb532aea532bda532bda532aca532bba532bba532ad9532ac9532ab9532aa9532ba9532a))) else (if j < 38 then (if j < 36 then 0xa9642ba9642ad8642bd8642ac8642bb8642ba8642ba8642a98642ac7642ba7642bdb542bdb542acb542ada542bda542aca542bca542aba542bba542ad9542bd9542ab9542bb9542aa9542ba9542ad8542bc8542bb8542ba8542b98542ac7542bb7542b97542a87542bd6542ac6542ab6542aa6542a96542a76542bedb32bedb32adba32bed932afb932adb932acb932a else (if j < 37 then 0xcb942bda942bda942aca942aba942bba942aed842bdb842bdb842acb842bea842bda842bda842aca842bca842aba842bed742bdb742bdb742ada742bda742aba742bba742ad9742bb9742aa9742ba9742ae8742bd8742bc8742bb8742ba8742b98742aed642bed642aeb642adb642ada642bda642aca642bca642aba642bba642ae9642ad9642bd9642ac9642ab9642a else 0xca852bba852bba852ab9852bed752bdb752bcb752bda752bca752bba752bd9752bc9752ba9752ae8752bd8752bc8752bb8752ba8752b98752aed652bed652adb652bcb652bcb652ada652bda652aca652bba652bba652ad9652bc9652ab9652bb9652aa9652ba9652ae8652bd8652bc8652bb8652ba8652b98652ad7652bdcb42aeca42beba42bdba42bcba42bdb942a)) else (if j < 40 then (if j < 39 then 0xdb962acb962bcb962ada962bda962aca962bca962aba962aeb862bcb862bea862bda862bba862b98762aedb52afcb52beda52beda52adca52bdca52aeba52bdba52bdba52acba52bcba52aed952bed952afc952aeb952adb952bdb952acb952bcb952afa952ada952bda952aca952bba952bba952aed852bed852adc852bdc852aeb852bdb852bcb852bea852bda852b else 0xd8543bc8543bb8543ba8543b98543ad7543bc7543bb7543ba7543b97543a87543bd6543ac6543ab6543aa6543a96543a76543bcba92acba82aeda72beba72adba72bcba72bcba72aed972bdb972bcb972bfa972ada972bca972bba972bed872beb872bdb872bcb872bea872bda872bca872bba872beda62beda62adca62adba62acba62afd962aed962bed962adc962a) else (if j < 41 then 0xa9743ad8743bc8743bb8743ba8743b98743aed643bed643adc643beb643adb643bdb643aea643ada643bda643aca643bca643aba643bba643ad9643bd9643ac9643ab9643bb9643aa9643ba9643ad8643bc8643bb8643bb8643aa8643b98643ac7643bb7643bdb543bcb543ada543bda543aca543bca543aba543bba543ad9543bd9543ac9543ab9543aa9543ba9543a else 0xda653bda653aca653bca653aba653bba653ad9653bd9653ac9653ab9653bb9653aa9653ba9653ad8653bc8653bb8653ba8653b98653ac7653bb7653bedc43aeda43beba43bdba43bcba43bed943adb943acb943aca943bca943aba943bba943afd843bed843bed843adb843bcb843bea843bda843bda843aba843bdb743bea743bda743bba743bd9743bd9743ac9743b)))) else (if j < 49 then (if j < 45 then (if j < 43 then 0xdba53bcba53bcba53aed953adc953aeb953adb953bdb953acb953bcb953ada953bda953aca953aba953bba953aed853bed853adb853bdb853acb853bea853bda853bda853aca853bba853bba853aed753bdb753bda753bda753aca753bba753bba753ad9753bb9753bb9753aa9753ad8753bc8753bb8753ba8753b98753aed653aeb653adb653bdb653acb653bcb653a else (if j < 44 then 0xca973bba973bfd873bed873bec873bdc873bfb873beb873bdb873bcb873bfa873bea873bda873bca873bba873bfed63bfed63afeb63afcb63bfea63afda63adca63bdca63adba63acba63bcba63afd963aed963bed963aec963adc963afb963aeb963adb963aea963ada963aca963aba963aed863bed863aeb863adb863b98763afcb53bfea53beda53bdca53aeba53b else 0xfedc3bfedb3bfedb3aedcb3bedcb3afeda3bedca3bedba3bedba3adcba3bfed93afeb93aedb93aecb93adcb93afea93aeda93aeca93adca93aeba93adba93acba93afed83bedc83bedb83bdcb83beda83bfba83bdba83bfd983bdb983bba983bedc73bfdb73bedb73becb73bdcb73bfea73bfda73beda73beca73bfba73beba73bdba73bcba73bdb973bcb973bda973b)) else (if j < 47 then (if j < 46 then 0xcb854bea854bda854bda854aca854bba854bb9854bed754bdb754bcb754bcb754ada754bca754bba754bba754ad9754bb9754ba9754ad8754bc8754bb8754ba8754b98754aed654bed654adc654beb654adb654bdb654ada654bda654aca654bca654aba654bba654ad9654bd9654ac9654ab9654bb9654aa9654ba9654ad8654bc8654bb8654ba8654b98654ad7654b else 0xcb964afa964aea964ada964bda964aca964bca964aba964bba964aed864bed864adb864ada864aca864bba864bba864a98764aedb54adcb54bfea54beda54beda54adca54bfba54beba54bdba54bdba54acba54bcba54aed954adc954aeb954adb954bdb954acb954bcb954ada954bda954aca954bca954aba954bba954afd854bed854bed854adc854beb854bdb854b) else (if j < 48 then 0xdcb74bfea74bfda74beda74beda74aeca74bfba74beba74bdba74bdba74acba74bed974bdc974bdb974bcb974bda974bca974bba974bfd874bed874bec874bdc874bfb874beb874bdb874bcb874bfa874bea874bda874bca874bba874bfed64bfed64aedb64bdba64bdba64acba64afd964aed964bed964afc964bec964adc964afb964aeb964adb964bdb964acb964b else 0xda865bba865a98765afedc4bfedc4afedb4bfedb4aedcb4bfeda4bfeda4aedca4bfdba4bedba4bedba4afcba4bdcba4bdcba4afed94aedc94afeb94aedb94adcb94afea94aeda94aeca94adca94aeba94adba94acba94afed84bedc84bedb84bdcb84bfea84aeda84beda84adca84bfba84bdba84bdba84afd984bdb984bba984bfed74bfdc74bfdb74bedb74becb74b))) else (if j < 52 then (if j < 50 then 0xed875bec875bdc875bfb875beb875beb875adb875bcb875bfa875bea875bda875bca875bba875bfed65bfed65afeb65aedb65beda65adca65bfba65bdba65acba65bcba65afd965aed965bed965aec965adc965bdc965afb965aeb965adb965bdb965acb965bcb965afa965aea965ada965bda965aca965bca965aba965bba965aed865bed865adb865acb865bea865b else (if j < 51 then 0xfba95aeba95adba95acba95afed85bfed85afdc85aedc85bedc85aedb85bdcb85bfea85aeda85beda85adca85bfba85adba85bdba85acba85aed985bdc985bdb985bba985bfed75bfec75bedc75bfdb75bedb75becb75bfea75bfda75beda75beca75bdca75bfba75beba75bdba75bcba75bfd975bed975bdc975bfb975bdb975bcb975bda975bca975bba975bfd875b else 0xfa976aea976ada976aca976aba976afd876aed876adc876aeb876adb876acb876aea876ada876aca876aba876ae9876ad9876ac9876ab9876aa9876afedc5bfedc5afedb5bfedb5aedcb5bedcb5afeda5bfeda5afeca5bedca5bfeba5bedba5bedba5afcba5becba5bdcba5bfed95afec95afeb95aedb95aecb95adcb95afea95afda95aeda95afca95aeca95adca95a)) else (if j < 54 then (if j < 53 then 0xfed96aedc96afeb96afdb96aedb96aecb96adcb96afea96afda96aeda96afca96aeca96adca96afba96aeba96adba96acba96afed86aedc86aedb86adcb86aeda86aeca86adca86aeba86adba86afed76aedc76aedb76aecb76adcb76afea76aeda76adca76afba76aeba76adba76acba76afe976afd976aed976afc976aec976adc976afb976aeb976adb976acb976a else 0xedb98bdcb98bfea98bfda98beda98beca98bdca98bfba98bdba98bcba98bfedc7bfedb7bfedb7afecb7bedcb7bfeda7bedca7bfeba7bedba7bfcba7becba7bdcba7bfed87bfec87bedc87bfeb87bedb87bfcb87becb87bdcb87bfea87bfda87beda87beca87bdca87bfba87beba87bdba87bcba87bfedc6afedb6bfedb6aedcb6afeda6bfeda6aedca6aedba6adcba6a) else (if j < 55 then 0x3f00002f00001f00000ffedcbbfedcbafedcabfedcaafedbabfedbaafecbabfecbaaedcbabedcbaafedc9afedb9afecb9aedcb9afeda9aedca9afeba9afdba9aedba9afcba9aecba9adcba9afedc8bfedb8bfecb8bedcb8bfeda8bedca8bfeba8bedba8bedba8adcba8bfed98bedc98bfeb98b else 0))))))
  (block >>> (i % 48 * 24)) % 16777216
def saved (i : Nat) : Nat :=
  let j := i / 32
  (if j < 24 then (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then [0xc002f,0x804002f,0x14004f,0x14004f,0x804004f,0x804006f,0x804008f,0x80400af,0x94024f,0x80c024f,0x9c026f,0x9c026f,0x80c026f,0x80c028f,0xac02af,0x80c02af,0x80d8cf7,0xc542f4,0x80d42f2,0x11c046f,0x814046f,0x124048f,0x124048f,0x814048f,0x12c04af,0x12c04af,0x81404af,0x8160cf9,0x14544f2,0x81544f2,0x1a4068f,0x1ac06af] else (if j < 2 then [0x1bd46d4,0x1bd46d4,0x1c546f4,0x81d46f2,0x1c58715,0x1c60715,0x22c08af,0x23d48d4,0x23d48d4,0x33dc8f6,0x33e48f8,0x24548f2,0x24548f4,0x82548f2,0x2bccad2,0x2bccad2,0x2bd4ad4,0x33dcaf6,0x33e4af8,0x33ecafa,0x2b54ad2,0x2bd4af2,0x2c54af4,0x2c58b15,0x2cd8b17,0x2c60b15,0x2c70b15,0x82f8b15,0x3458cf7,0x3c58cf7,0x3c60cf9,0x3c60d19] else [0x8364f18,0x3c68d1b,0x836cf1a,0x3470cfd,0x3c70cfd,0x8374f1c,0x837cf1e,0x3cd8d37,0x3cf0d3d,0x34d8d17,0x34d8d17,0x34e0d19,0x34f0d1d,0x3ce0f19,0x3ce0f19,0x3ce8f1b,0x3ce8f1b,0x4d65158,0x4d65158,0x4d7515c,0x847135d,0x4d7d15e,0x847935f,0x8481361,0x4ded17a,0x4ded17a,0x4df517c,0x4df517c,0x847137d,0x847937f,0x8481381,0x4e7519c])) else (if j < 4 then [0x4e7519c,0x847139d,0x847939f,0x84813a1,0x4efd1be,0x84793bf,0x84813c1,0x84813e1,0x93c027,0x9bc029,0xa3c02b,0x33dc02f,0xb4802e,0xbc8030,0x11bc049,0x12bc04d,0x134804e,0x13c8050,0x1abc06d,0x33dc06f,0x1b4806e,0x1bc8070,0x1c54073,0x1c54073,0x22bc08d,0x23c8090,0x2454093,0x33dc0af,0x2b480ae,0x2bc80b0,0x11bc249,0x123c24b] else (if j < 5 then [0x12bc24d,0x33dc24f,0x33e424f,0x33ec24f,0x33f424f,0x134824e,0x13c8250,0x1abc26d,0x33e426f,0x1b4826e,0x1bc8270,0x22bc28d,0x234828e,0x23c8290,0x2b482ae,0x2bc82b0,0x3d7ccf7,0x4d64315,0x4dec315,0x4df4315,0x1a3c46b,0x1abc46d,0x33dc46f,0x33e446f,0x33ec46f,0x1b4846e,0x1bc8470,0x22bc48d,0x33dc48f,0x33ec48f,0x234848e,0x23c8490] else [0x33dc4af,0x33ec4af,0x33f44af,0x2b484ae,0x2bc84b0,0x2c544b3,0x22bc68d,0x33e468f,0x33ec68f,0x234868e,0x23c8690,0x33e46af,0x33ec6af,0x2b486ae,0x2bc86b0,0x4d64715,0x4d6c715,0x4df4715,0x4efc715,0x33dc8af,0x33e48af,0x33f48af,0x2b488ae,0x2bc88b0,0x2c548b3,0x4d64915,0x4df4915,0x4efc915,0x4d64b15,0x4d6cb15,0x4d74b15,0x4df4b15]))) else (if j < 9 then (if j < 7 then [0x4e74b15,0x4efcb15,0x4560f16,0x4568f16,0x4570f16,0x4578f16,0x45e8f18,0x45f0f18,0x45f8f18,0x4670f1a,0x46f8f1c,0x4700f1c,0x4d60f36,0x4d68f36,0x4d70f36,0x4d78f36,0x4d80f36,0x4de8f38,0x4df0f38,0x4df8f38,0x4e00f38,0x4e70f3a,0x4e78f3a,0x4e80f3a,0x4ef8f3c,0x4f00f3c,0x4f80f3e,0x55ed359,0x55f5359,0x5605359,0x567535b,0x567d35b] else (if j < 8 then [0x56fd35d,0x570535d,0x578535f,0x5e7537b,0x5efd37d,0x5f8537f,0x66fd39d,0x6f853bf,0x3c5cd372bd069011a8027,0x33dcaf2,0x84820be4ef91bf22c86b21a384b211b824e,0xf1d23dc8f41a3448e11b8026,0x84820be4ef8f1733dcb17,0x20bd81ee07981dd9bf5efd35811ac249,0x34e4b5d2d606ae11b8248,0x20573c6cd3b2de8b591ac04b811b8027,0x21206f8579d56f959d4ef8f1734ecd3933dcb170924026,0x13bf3cf48b01a40270,0x82f609d826e07766fd7bf56fd35834f4d3b34e4d37135446e092c249,0x20bb826e07766fd1583d64d3d2bdc6f71ac069011b8027,0x1be066f915834f4b1723d46ae01c0027,0x6f8137a45f4b1723d48b011c0027,0x211d6f819bf456915834f4b1723d48b01bcc6ae11c0027,0x20995efd37a45f51582c5c8b011c0027,0x209b81e605b66fd59d2dec8b01a40027,0x207955ecb5b22dc8b01ac0027,0x82f609d82659bf5efd79c4de91583d60b1723d48d722c06f31ac069011c0027,0x20bb80dd9bf5e755bf3c6cd3d1ac04f311b8027,0x81ddbe056fd3be45691582c5caf723d48d722c06f71bcc6b01a4047001c0027,0x20bd82760776f8179d56fd15834f4d372d648f522c069011b824b0924026,0x66fd79d25608f5,0x20bd82760776f8179d56fd15834f4d372c5c8f522c069011b824b0924026] else [0x82f609d81dd9bf5efd5bf4d60f5834f4d372decb1723d48b01bcc69011b824b0924026,0x81ddbe056fd3be456915834dcb172bdc8f723d48d722c06f71bcc6b01a4049011c0070,0x6f813be3c5caf31bcc690,0x17bf22c047111b846b00ac026,0x5efcf5c3c5c8f423cc8b01cf447111ac026,0x17bf56fcf1734f48f423cc8b01cf447111b446b,0x1be04ef8f1723d08f322c047111b446b,0x6f80cf623cc8d522d873d1b504f713c8475,0x1be03c5cd3723cc8d522d873d0920026,0x1be03c5cd3723cc8d522d873d11ac026,0x1be04ef8f1723cc8d522c047111ac026,0x6f813be2d708f522c06f21b5469011b4027,0x6f815bf4ef8f5c23d48b722c06f21a4049011b4027,0x6f811583d70d3722d88b0124046f09ac027,0x1be04ef8f172bcc690,0x207d6f80f1733d88f523cc471,0x6f80f1734f4cf623d48f31b5446b0ac4248,0x6f813be3c5c8f51a40027,0x20dc6f8115e4568f5c34f46b11a3049611b424c,0x1be04ef8f171a40027,0xf5c34f4ad512c4026,0x1be03c5cd382cf4ad41bcc026,0x6f8137c4560f5c33d8b3d1ad46af1a404af0924026,0x6f80f1733d8b3d2b506b51a404b111b0026,0x1be03c5ccf62cf4ad41a404b111b0026,0x6f813be3c5c690,0x3d70b372bc8ad41cf469111b4026,0x3d70b3d22bc49111a8026,0x1be04ef8f5c3c5caf22b50026,0x17bf3d70cf624f49391ad849511a8251,0x17bf45791583d70cf624f4939235069111b42510924026,0x6f813be3d70f172b50026])) else (if j < 10 then [0x6f80f5d3c5caf3,0x1be04df0f1734dcd18345873d13d84f211d4253,0x6f8137d3c5cd3922bc6ae,0x6f813be3c5cad40920026,0x1be045e8f1724588f822dc492,0x1be04ef937c3c5cad422bc026,0x6f813be4df0f172b50026,0x1be04df4f173560ad422b86af,0x1be04df515c3458b3d2ce0ad41a4c492,0x209d6f8137d4570b3d2ce0ad41abc69311a824b,0x1be04ef8f172b50026,0x157d4574f1734f4d362d74b1422c48ae1a44026,0x211d6f811593c5cd5d2c64b142be08ae12c848c,0x1be056f93be3c5c026,0x4564f17145c026,0x205d6f8157c4560f1734f4ad5123c051,0x6f8157d2c74ad523508b222c46910a34026,0x6f813be3c5c4f20928026,0x1be04ef8f170928026,0x6f813be3c5c46d0924026,0x3c5c8b21ac424b,0x1be04ef8f1711a8026,0x6f80f1d3c5caf323d88d3,0x6f813be3c5c026,0x1be05efd3be46f8f1723e08f623546b1,0x6f813be46f8f1723e08f623546b1,0x6f813be3c5cad522dc8b3,0x6f817be4ef8f1724708d522cc68c12cc46b,0x1be045e8ad423e08d51ab824c,0x1be04ef91bf3c5c8f823546b1,0x1be04ef8f1723e08f623546b1,0x6f813be3c5c8f623546b1] else (if j < 11 then [0x6f8157d23e46910244076,0x5efd1be3df46f3,0x1be04ef8f1723546b1,0x8275be056fd3be4df4f1734588d422cc248,0x209d6f817be4ef8f17234c6b1,0x1be056f8d372b5c24c,0x6f817be4ef8f17234c6b1,0x5efd15c34f4d162b548b112cc48f,0x20315efd17b3c5c93d11a8248,0x6f8157d4ef915c3c5c8d322b86b1,0x1be055f53be4570f17234c6b1,0x6f813be4570f17234c6b1,0x1be04ef8f17234c6b1,0x6f817bf56f8f172348027,0x80c59bf3d64d3d345cb5c24f446a0930248,0x6f8157c34f4d1733d8b5c24f48d20930027,0x5efcd393460d172ce4af2234824c,0x1be05efd3be3c5c6b1,0x6f8137d345c8d422c48ae093024a,0x6f813be3c5c6b1,0x6f813be3c5c8d2,0x17bf457915824e48d31ac04b6123c027,0x1be04ef915c3d708d522d8691124c027,0x207d6f8157d3c70f1723506b61ab8248,0x6f813be3c5c4b6,0x6f813be4570f5c2d706b60920027,0x3c5c6f70a4426a012002b,0x6f813be3c5c248,0x1be04ef8f17,0x8271be04efcb582c5c6b0124446c,0x6f80f1723546b71ac0691,0x20bc6f8159f2d60af62b6cad92b548f623546d4] else [0x8045be04570f172d68b582c70af62b74adb2b64ad523d88d50920026,0x13bf3c5cd392d60ad51a3048d,0x4efd1593c5cb581a3048d,0xf171a544f411ac06b,0x6f80f1723546b71a4446d,0x848557f55f117c3d64f17134c4af,0x6f80f1724709161adc692,0x6f8137c3c5cad423d88f223548b71adc4d311ac24a,0x6f80f1723546b71a4446b,0x209c6f817be3c5caf2235446a,0x4df0b7c2cf0af223548b81d607171c50470,0x8271be055ecf3934e08b922c448e1234470,0x8271be055ed3583ce4d382cf08b922c468d124448e11c0270,0x8271be05efcf172bd8af224588d51a3c68d1244291,0x8271be05efcf172bd891623548b91a344911238470,0x8271be05efcf172d70af624588d522e48b11a344911238249,0x13bf4df115c3c5cb5c24588d522e06b11a3448e11c4249,0x6f8115c3c5cb5c2bd891623546b11a3449111a8291,0x6f8135c4570f172d7091623c88d51ac446a,0xf17235447111a824a,0x8b11c5c71411c046a0a44248,0x6f80f172bc891723c88d5124c46a,0x8251be055ed3bf4df115e4570d3822cc48c11b006a,0x20946f8157b4efd37c457915c23d88d522cc48c11b006a,0x20946f817bf4efd15e45711582bd88f623548b3123046c11a806a,0x6f815bf3c5c8d51adc691,0x209455f4d362d746b7123046a,0x1be03c5c8d51adc691,0xd3c34e495811ac249,0x4df0d3c2b5095811ac24b,0x66fd59d55ed37c34e06900a40249,0x82f1be0567557b4df0d38245c9141ac469012c44ae0a40249])))) else (if j < 18 then (if j < 15 then (if j < 13 then [0x20bc8151be0567557b4df0d38245c9141ac469012c4290,0x4df0f5834f0d3925606b111ac24b,0x82f1be05efd59d55f557b3d60d3c245c9141ac46901a304b10a4024b,0xd3c34ec95a11ac249,0x6f8159d3c5cd3c34e0b7d2b50690,0x6f80f1723548b11a4024b,0xfbf22c077d1adc6b0124024b0920026,0x13bf3efcd7d2c5c8b01df46b71ac0490092c026,0x6f817be4efcfbf2c5c8b01adc6b0124024b,0x17bf55fd3bf2c5c8b0092c027,0x17bf55fd3bf2c5c91722c06f71230026,0x17bf55fd3bf2d60b17245c8d522c06f71a4024b,0x1be03c5c8d51adc24b,0x8041be05ef8f3c3c5c91c1a404f509b8027,0x3c5caf322cc24a,0xf3c3c5cb142b5491422dc6900928248,0x6f80f1723546b7,0x82f1be0567cd372d60ad523508b11a3c46c,0x815dbe055fcd3c2b508d40928249,0x1be04efcad4245c8d41a4446c0928249,0x6f80f17245c6b70928249,0x1be04578f1734dcb582b548d412dc248,0x34f0ad42350248,0x1be03c5c9171adc24a,0x837d15e2b506b7123c248,0x6f815e04568f1734dcb162b5068f12dc248,0x1be0567cf172b506b70928248,0x1be03c5cd1623708d61adc68e,0x6f80f172b506b70928248,0x1be03c5c6b70928248,0x1be0567cf172c58adb2b548d4,0x567915c2c58ad5235024d] else (if j < 14 then [0x81d20546f80f172c58ad51adc49711b0026,0x837dbe05678f1734dcd1622b86af,0x1be0457cf171adc24a,0x6f8115e3c5c916235048c0928249,0x6f8115e3c5cdbf2b54916235046c0928249,0x1be03c5cdbf1adc24a,0x6f813bf36f88d4,0x827c6b71a3446b,0x20576f8159f55fcf5f34e4d1c345ccf61b5046c092c248,0x1be0567d57f46fcf5f34ecd39345ccf62c5c6d41acc4b311b046b093024b,0x1be04578f1723746b7,0x6f80f1723746b7,0x1be03c5c8af1adc46d,0x6f8115f4560f1722bc6b7,0x1be0457cf1722bc6b7,0x6f80f1722bc6b7,0x1be03c5c6b7,0x837dbe03d7cf1723508ae1238026,0x20df6f80f5f3c5cd3c2bcc026,0x20df8045be04578f172c70af62b546b11230026,0x8151be04560f1734f0b162b64ad51ac4026,0x45f0d5d2c70ad7135c24d,0x20df815157e4570f193458b1c23546b61ac4026,0x20df6f80f5f3c5c8ae092c026,0x837dbe03c5c8ae092c026,0x81dd7bf4efd1582d648f31a40249,0x137b3ce48b01a40249,0x6f817bf4560f1734f0d172bcc8f30924026,0x20545efcf5823548b011bc24b,0x1be05efd1583c5cd3c345caf3092c026,0x11bf35f4b1722cc8b012c8026,0x81751bf3c70f17245068d1248026] else [0x6f811583c5cd3c345cb172bcc4b2092c026,0x6f811583d78f17345c8ae092c026,0x1be03d78f172bc88ae092c026,0x8151be03d60f1c3c5cd3c22c024b0920026,0x1be0578559d3efcf583c5c8b013cc24b0924026,0x20784efd37c3d78f1722c0470092c249,0x1be03d78f1c3c5cb1722c068e11c42b0092c249,0x5efd57d4efcf5e3c5c8b01ad8470092c249,0x1be04560f5e3c5c8ae092c026,0x1be055fd15e3d7cf1734f0af3092c026,0x1be045791583c5c8ae092c026,0x6f8115e3c5c8ae092c026,0x20bf56fd57e3c64f172c588d51b5046d,0x8151be055f917c3c64f1734f0b162b74ad7235424d0920026,0x1be03c5c8ae092c026,0x6f80f1722b824b,0x66fd59f3ce495823d48b6,0x209c6f8159f3d68f583c5c95823548b612c048e11ac24a,0x1be03d60f1725608d51a3448e11ac24a,0x6f8157f3c5cb17235468d0928248,0x6f80f1734f0af72350248,0x6f8157f3c5cd3c34dcb1722b8248,0x837cb172c50ad42b4c24c,0x1a344b10934248,0x6f811583c5cb1722b8248,0x4efcf1722b84b312c424d0928248,0x1be055ecf172d60b1622b868c,0x20bc82e1be034dcad5235024c,0x1be04560f1722b8248,0x4560b161ad8249,0x20dc8369be055ecad424e08ae,0x20786f811583c5c8ae])) else (if j < 16 then [0x6f811583c5c8ae,0x13bf23508b122b846b,0x6f80f1722b8026,0x20bc6f815be4efc6b41a5c24c,0x66fd57a2cecb3713e04b5,0x1be03c5cb1823508ae,0x6f80f1723508ae,0x1be03c5c8ae,0x34f0ad41ad8471,0x8151be04574f170930026,0x20546f8115d3c5c027,0x8151be04574f17,0x8151be03c5c8d4,0x20546f80f17,0x6f80f17,0x81f1be04efd35c34d88f322d4690124448c09b4250,0x8155be04efcb5c2b548af1ad824a,0x81553592bd049009b424a,0x20556f813bf2b548af1ad824a,0x6f80f3734d88f5,0x8155be04efcad522bc490,0x20556f813bf2b548af,0xf1c2d748fc22bc47311b024a,0x1be03c70d362b508af124c49111cc24c,0x20554efd35934dc8b5,0x6f813bf2cdcad422d48af1244473,0x20556f813bf22bc491,0x1be055f4f3c12e4251,0x8155be04efc8af,0x8175be03d64cf823d44f913cc251,0x8175be055f0f3d33e0ad423d44f3092c026,0x20556f8157c22bc026] else (if j < 17 then [0x20556f8157c3c708f422bc4b5,0x8265be05efcf1d33e0ad423f04f3,0x20556f8157c23d08af,0x20556f80f592bd8af42b508f522d44b41240027,0x6f8135c3d64b3d2bd8ad423d44b51240027,0x8155be055f08af,0x81760556f8137d3cdcad4124c490,0x8155be04d708af,0x20556f808af,0x6f8135d46f8cf82cd8ad4,0x11bf3464b5d1b5068c09b0028,0x20dd5efd35d4d651bf34dcb5d22bc691,0x211d66fcd3b34d8d191be026e,0x84759bf46fcd3b34d8d192d746f81a3026c,0x20dd6f8135d4d651bf2b508af1be0691,0x82751bf346c8d41244027,0x20dd6f8135d3c74b362b508af,0x84759bf5efcd3b34d8b5d2d648af13c849111c446c0930026,0x6f8135d3c74b362b508af,0x8165be03c70d362b508f322bc491,0x8475be03c70d362b508f322bc027,0x6f8135d3c70ad422bc027,0x1be04d74f1c2b508af,0x2b486b412d046b,0x6f8135d2b508af,0x1be02cdcad422bc49111e4475093424b,0x567135934dcd1823cc475,0x1be02cdcad422bc24d0920026,0x55f157b2b5c8f623cc8af093c04d,0x15bf55f157b3d648f322bc4ae093c04d,0x80c55bf3c64d182b5091623cc8b112b8249,0x1be02b508af12b8490093c249] else [0x6f80b372b508af0934026,0x1be023dc69112e4490,0x1be05ef8f5c12e4251,0x6f8135845ecf5c23dc4bb12e4251,0x1be02cdcad422bc026,0x20dc6f8157a2cdcad4124c4901230027,0x6f815bf3d64b372bd8ad423dc4af1230027,0x1be03d70b372b508f622bc04c,0x203655f0d5c34dcb372b508f623cc8af11ac04a,0x5efd5bf3c58d372cdcad423d88af13d84af1244027,0x159c3564b3723d88f31a3046a,0x6f817bf2cdcad422bc4af,0x4df51bf34dc8f6124024e,0x6f80b372b508f622bc4af,0x1be02cdcad422bc4af,0x6f80b372b508af,0x20316f8135c34dcb361240027,0x848611f837d19e45f0f7b134c4af,0x848611f8371be066fd3bf34dccf82cd84af093824a,0x2121847e0dc6f813bf34dccf82cd84af093824a,0x6f80ad422bc027,0x6f80d372cd84d5,0x6f8135834dcd1c2cd824f,0x20db55e919f4670f191b4c24f,0x848611f837d9bf55e915b3c64d3733e0b36234c6d312bc24f,0x1be02b508af,0x80d5be066f935922bc494,0x80559bf34e093923cc291,0x80d5be066fd57a2b5c8af,0x66fd37c34e093923cc8b50a4404d,0x6f8135922bc24f,0x1be022bc24f]))) else (if j < 21 then (if j < 19 then [0x1be04d608af,0x5e7157a4df0d3822d48af12b824e,0x2b584b112b824e,0x1be066fc8af,0x6f808af,0x1be066f8adb12d424d,0x3c648b522b829109c4249,0x8151be02b6cad92b5cad512d424d,0x6f80ad723c88b522cc4d712d024d,0x6f80b362b5c8f322c44d712d024d,0x1be04d68afc22c44db13544b0,0x6f80ad72b548f422d44db135c4d512d024d,0x1be04d68fbf22c44db13544b0,0x6f80b372b548f522d44db135448c0934026,0x6f80ad72b548b5136c4d713544b40934026,0x211d81519bf5efc8f51234026,0x205434d88f40940026,0x5efd1bf3c64d5d2c58ad71a344d7094424d,0x8151be02cd8ad72b548b4135c4b40934026,0x20546f817bf45ecfbf3574d3633e0b18135c4b00944026,0x81755bf4efd3593efcb1813d84b0092c026,0x20546f817bf45ecfbf34d8cf82c604db135c4b00944026,0x20546f817bf3efcf1834d8b37136c4d70934026,0x20546f817bf3c60b372b544db135c4d50934026,0x6f80f1934dcad5135424d,0x8151be04d713593c64d362bcc026,0x135d3cdc8b01a40249,0x8151be05efd35d3c64b1d23cc8b00924026,0x205d8151be03df0f1934d8af323c8026,0x8151be05efcf1934d8af32b5c4d70934026,0x20546f80d362c74b1412c424d0920026,0x8151be05efd35d3c64d362cdcad722c46b1135c4b10934026] else (if j < 20 then [0x82fd5c13c64b5922e48b31a3448c,0x8151be05efcad72b548b4136c4d713544b40934026,0x82f60bb81759bf46fcfbf2bd08b3093424b,0x8151be04d60d7d34d8b162b644d90934026,0x8151be02b6cad92b5cad5136c4d9135c4d50934026,0x20556f80d7d2b64ad513644d50934026,0x179c3d64d372bd4ad5,0x205d5efd17b3df0f7b34e4d361234026,0x20556f819bf5efd79c2bd4ad5134c48d0934026,0x8155be066fd7bf2bd4ad5134c48d0934026,0x8155be05efcaf52b5cad5136c4d713544d30934026,0x6f804ae0938026,0x179c45e8d362c504b11234248,0x179c4df135934d8af42b5c4f312c448d0940248,0x1be05e7535934d8af422c04b1094024a,0x6f819be34d8af22b6c4f3,0x8155be05efcd362bd0adb2b5c027,0x8155be034d8af412b824e,0x211d82f579c4de88d51b544b31234248,0x8155be066fcd362bd4027,0x20556f80d3612b824e,0x20546f8179d34d84f512b8027,0x3de8d5b13e048e094424a,0x20546f8159c4e7117c3de8f362c504f41354027,0x1be066fd35b3c64af425e88f41230027,0x135c4d6cf7a3c64b7a2bd08b41234027,0x205a81519bf3574d5b23c84d5124c24a,0x8151be066fd79d34d84d512b8027,0x209d5efd1bf3c6468e1244027,0x209d5efd79d55f11bf35748fc235c6d71a384d71244027,0x20b98165be05e74f1834d8af41234027,0x8151be05e7535a3674d3624584d71234027] else [0x1be05e74d3612b824e,0x82e5be05e70f1c2bc8ad523cc46d,0x20b98151be05e70f1c3564ad523cc8b11ab84d51248248,0x20b92bd08f322c48ae0924027,0x20546f8179c4d64af42b544d5092c027,0x8151be05e713592b544d5092c027,0x8151be05e70d362b544d5092c027,0x20546f819bf5ef8d362bd0af30928027,0x816d79c4df135934d8b1a2bd071a13cc4ae1234027,0x66fd79c4df135934d8af423cc4d512b84911234027,0x81517bf5e713594674d362bd08f213544ae0928027,0x20344df0f183564d3625648f21bc8248,0x6f80d362bd0af312b824e,0x1be034d8af312b824e,0x6f8135945f117b3c6cf192b5cad522d04b3123424c,0x6f817bf5e70d362bc8ad72b548b4123424c,0x6f80d3612b824e,0xf1634dcaf212b8027,0xd3834dcaf624dc8b01ac0248,0x159c4df4f5b35f4d372c58af31c584ae123424e0930027,0x19bf567137d3d6cd7d34dcb162bcc71612b848d0938027,0x1be066fd7be12b824e,0x1be05e7157c34dcaf31230027,0x6f8179c56fd57c4d60d5933e8af3,0x179c55f135d34dcaf3,0x1be05e7157c4d60d372bcc8b00928027,0x6f8179c12b824e,0x1be05efd35912b824e,0x66fd79d56fcd372c58af324dc48d0928027,0xfbf34e899d23506b00930248,0x1be055f04ae093824a,0x6f8157c12b824e])) else (if j < 22 then [0x1be012b824e,0x1be05e7557d2bcc4d4,0x83759bf33e8af3,0x15bf3d6cd3834dcb5b2c58af71df424f,0x1be055f4d372bcc4ae,0x203756fcf592bcc8b122b84b0,0x83720376f8157c34dcb592bd8af322c024b,0x8371be055e8af3235c8d412382b30ac002a,0x20dc6f8157a3d70f5934dcb162bcc8d713502b30ac028d092c02a,0x83720376f8157c34dcb592c58af322c04d40a3424b,0x66fd79d3c58d37125424f,0x1be056fcf5934dcaf72bcc49b125424f,0x20dc80ddbe055f0d372c58af312c024f,0x83757bf33e0af3,0x20366f8157c3c60d372bcc24f,0x81595bf55f957c4d60d592be48d41a3424f,0x6f80d372bcc4ae,0x6f8157c3c64d3d34dc6af1254251,0x1be055f0d3d34ecd371abc695125448f0944049,0x1be034dc4ae,0x6f8157d12b824a,0xf1c35f4af222b824b,0x1be055f44ae,0x211f5efd79c55e8cf82bcc8d722c88b0,0x8151be03c70f192bcc8d71a444ae,0x847dbe03c70af42bcc8b01a384ae11a824b,0x1be02bd0af323548b41a3c4ae,0x6f80f1c34f0af42bcc8b012b824b,0x1be03c70af42bcc8b012b824b,0x847609980459bf5efcb1423d428d0934026,0x19bf5efcf3634d8b142bcc4d40a3424d092c026,0x6f80f1c2bcc8b012b824b] else (if j < 23 then [0x1be03c70af312b824b,0x19bf55e8f182bc8ad7,0x6f80f1c12b824b,0x135b45e88b3123028d,0x1be04d6d17c45e8b182b5c4b4,0x6f819bf45f117a2bc8adb12b824b,0x1be046f84ae,0x6f8117c12b824b,0x1be012b824b,0x6f80f191ac44ae,0x6f80af22b5c4ae,0x1be02bc84ae,0x6f815be45ec4ae,0x135c4d64d3612c048f,0x6f804ae,0x6f817bf56f8af3,0x81560354decf391bcc46a,0x6f817bf56f8d36,0x1be056f957c,0x6f815be,0x1be055f4ad4,0x6f8157d,0x1be034d8026,0x6f80d36,0x6f81359,0x1be03c64ad6,0x1be02b5824e,0x1be055ec027,0x6f80027,0x1be0,0x55e8f7c3c64d372b5c8ae12bc026,0x82e99be55f139c24dc8b122b86b113c84b10934026] else [0x66f957c3df0f7a3c64d372bc893722d08ae0934026,0x2037567557c4e74d372c64af312c82b0,0x34dcb16235c8b21ac8249,0x205655f957a3d68d5a34dcb7c2c64af324dc8b622c87371ac0026,0x66f939c345cb7c2de848e1234026,0x19be5f8559d55e939c3568d372df0b7a2d64b192bdcaf324dc7371ac04b20a34026,0x80dd9be5f8559d55f157a3df0f7a3c64d372df0b7a2b5c93722d07370a34026,0x80dd57c55e93580a34026,0x17be3df0f192c508b70a34026,0x82e97be2df0b191ac44710a34026,0x203755f557a3c64b7c0a34026,0x203755f557a2df0b3d0a34026,0x55f557a2df4b580a34026,0x55e8f5811c4026,0x82f579f2c50af622e08b61cdc24d0920026,0xd372bd08b61a3028d,0x20bd5e7cb142bc86b809b4249,0x82f60375e7d57d55e8f3734dc8b822d87371ae04710a3426d0934026,0x20bd80dd79f55f557a3cdcaf61ae06b611c0249,0x203755e93580a34026,0x80d979f55f557a3c74f1634dc93711a8026,0x80d979f55f557a3cdcd3724dc7370a34026,0x203666f959d55f157a3df0f7a3c70f1934dc93722d028d0924026,0x815a03666f959d55f157a3df0f7a3c74f1934dcb3724dc28d0924026,0x80d99be5f8559d55f157a3df0f7a3c64d372df0b7a2cdc9371cdc28d0924026,0x55e93580a34026,0x157c55ecf7c3c64d3722b87370920026,0xf7b3c6446b0a34249,0x205755f157b3c648f422c068d11b8026,0x205755f157b3df0f7b3c6428d0924026,0x205755f157b1a4046a,0x20575e7957c55ecf7c3c6428d0924026]))))) else (if j < 36 then (if j < 30 then (if j < 27 then (if j < 25 then [0x55f13580a34026,0x20bd55fcb1422d88b10a3424b,0x20764dfd3583c74af42bcc8fc11a824b,0x207655fd37f4d753582c506f21a4446a0a3424b0924049,0x207d4d753582c70af322c86b4092c249,0x81f60764dfd35d4d608b01a4446a092c249,0x207655fd57d4dfd35d4d60b14235c69111a828d092c249,0x157f55f4b1422d88b10a3424b,0x157f55f535d4d60b1422c46f30a3424b,0x55fd57d4dfd35d4d60f16356069111a828d092c249,0x13583c58d361a4446a0a34026,0x20565e715be4d6115934dc8ae0928026,0x5e7119d34e4af3,0x5e7157d34e4d372c58ad422b846a092c249,0x20315e7157d3c58d3d34e4d3711a828d092c249,0x20564d60f161a4446a0a34026,0x81593583c5846a0a34026,0x80c55be3c5c6901a3446a,0x205656f957b4570f171a344d411a8026,0x81595be2b5cad422c48ae11b0026,0x205656f957b4560f1734dc46a0a34026,0x115c3d70f1734e0b5c13504ae0924026,0x82f57be4de8f172d706b011b024f,0x17be3c5cd3d34e4b5c2b546b0123846a093c249,0x17be3c5cd3d34e4b5c22b86b0123846a093c249,0x815935834dc46a0a34026,0x137d4570f171ac468d0a3424b,0x15bf4df4f1734d88d511a828d092c249,0x20564d6046a0a34026,0x82f957f55f4d3822d08b10a3424b,0x157d4574f1734e046a0a34026,0x15be55f4f1734e046a0a34026] else (if j < 26 then [0x137e4df53583c58d3811a824b,0x20573d74f1634dcb162b548d50a3424b,0x815d5be55f53583c58d3811a828d092c249,0x56f8f37235468f123c249,0x56f935834e046a0a34026,0x179c3c68d39,0x815d57d55ecf1634e4249,0x15be3c5c4f3123c026,0x157d4df915c3d746f713d8495,0x81dd79c55f537e4570f5d34e48d21ab84f61254249,0x56f957d55ed15c34e4ad313d8495123c249,0x205756f957d55ecd3922b824a0924026,0x4560f1734e4af20a3424b,0x205756f88b2123028d,0x15be4d6046a0a34026,0x82620585ef8f1734e4b5c1ac048e11a8026,0x82720985ef8f172d70b1722b846a092c026,0xf172354714123c46a0928249,0x17be3d70f1734e0b5c22b846a0928026,0x17be3d70f583c5cb5c2d60b1722d88ae11a8026,0x17be3d70f583c5cb5c22c88ae11b046a0928026,0x17be3d70f583c5cb5c2d60b171a5c46a0a34026,0x5ef915c4560af21ac468d0a3424b,0x4d6046a0a34026,0x3d70f172c588ae1a4446f11ac026,0x8b21a4468c,0x19be45ecb15,0x55f515c11ac28d0928026,0x4d60f1813c828d0928026,0x5e708d41a384f30a44026,0x13583c6028d0928026,0x4d6028d0928026] else [0x11be34fcb141a3028d,0x5ef957b3c6468d11ac24f,0x5ef957b3c648d4123846b0a34026,0x157b45e8d1922e068c0a4028d,0x5ef957b3cdcf1d3c64b15235446b0a3424b,0x81517be55ecf19235468d11ac026,0x815135846f8f190a34026,0x17be46fcf19,0x4d60f190a34026,0x815517b3c7428d092c026,0x20553cdcb1623548b211ac24d,0x81553580a34026,0x137d2b64ad524dc8b51a5028d,0x81517be3c60b1c24dc4b111ac28d092c026,0x56f8f5d3cdcd3822c048c11ac28d,0x20545ef957b3cdcf1824dc4b311ac28d092c026,0x135834e048d0a34026,0x1358457448d0a34026,0x56f917f4570af70920026,0x15be45fd15c2bdc8b611ac026,0x4d6048d0a34026,0x117b4570af312c848c0a34026,0x55f557b45ecf372bcc4b2123046b0a34026,0x13580a34026,0x179c4d6117f4564b1d2c58af21ad046b0934249,0x55ed3583c60b1d2c58af21a484b211ac026,0x82e19be4670ad31b5028c,0x82e205881517c0457115a2bd88b312c828c0920026,0x157b4d60f182c74af21a484b211ac026,0x20bc82ea05866f97be2ce46b81ac4026,0x205866f97be3c70cfa2bc86b81ad04f212d0026,0x5670f1c2cf4b382cdcaf21ad048c])) else (if j < 28 then [0x11bf3c60b372bc86921a304b21230026,0x13583c60af212c848c11ac026,0x20de815979f4d6117b4564ad41ac469212b8026,0x20de4d6119d45ecf162b508af1ac469213c84ae11ac026,0x816179e4de8f1d3470ad41ac44ae11ac026,0x837a0585675358467517b3c74d1c2ce4b162b508af1ac469213c84ae11ac026,0x20de56753584674f1d3c60d1c2c58ad41ac468c13c84b411ac026,0x20be816205434e0ad511bc28c,0x837a0be56753583c74f183470b1a2c58af21a304b411ac026,0x20be81620544d6115b3c60b372bc8ad511ac026,0xf1b2c68add2b506b111ac249,0x135846f8f182c70b1a2c58af21a304b411ac026,0x157d4e70f183560d391ce4475094424f,0x837157d3c60ad424706b112b846b0944026,0x2cf4b3824706b111ac249,0x4d60f182bc868c12d04b311ac026,0x815557b4574f3734d8af22b5428c092c026,0x137d4d60f1c2bc824b0920026,0x8154f1d245024b,0x137d4d60af212d424b0920026,0x4d60f182bc88b512d424b0920026,0x3df4f182ce46b51a6869212d4249,0x81d137b12c446e0940026,0x19be35ecaf223cc6ae12cc46e11b0026,0x81d19be5e7117f2ce0af223cc69a1a484b512cc49011b846c0944026,0x84759bf4d608f31a684b50924026,0x19be5e7137d45fcb382bc88f31a6869212d44b3124046e11b0026,0x81520344e7d37d4de86901a384b50924026,0x4d60f182bc848c11ac026,0x1358460117c2bc88f31a604b311b024d,0x1bd428d092406a0120026,0x6f309240b001a804800a8026] else (if j < 29 then [0x2c008c01c006c01a804800a8026,0xad31bcc6b1092409001a804800a8026,0x8f31ac424801c006c01a8026,0x24008c01c006c01a804800a8026,0x6b11a4424901c804800a8026,0x23007201c006c01a804800a8026,0x4d646f31acc2490234048,0x6f3023406c01a804800b0026,0x1bcc69311cc249023004800a8026,0x7001b006a012002c00a8026,0x1acc69313cc4710924048,0x1c406c01a80500120026,0x6c01a8050012002c00a8026,0x6f312cc46d0924048,0x55f06f31a344b311b406a0120026,0x4d6446d092404c,0x4d74af5235c8b212cc026,0x2f301a8050013004800b002a00a0026,0x68d09b406b0130026,0x4d753592cf468e1a3028d0128026,0x13591ab868c13cc47501b406b012803200a8026,0x13582bd0ad522bc24b01b404a,0x17be4d60d3934608b113cc48c11ac26d0128026,0x6ae13cc47509b406d01ac04c012803200a8026,0x4d753592b5c68e1a3028d0128026,0x4d64ad71a304f311d406b012803200a8026,0x4f3092006b013004a00c802a00a0026,0x20101a3868c092406d013004a00a8026,0x4d6469209240ae01b0048,0x4f301ac04c012804800c802a00a0026,0xbcc050013004a012003200b002a00a0026,0x55f068d12c424801a8026] else [0x4b101b406a0130026,0x1acc68d12c447101a804800a8026,0x91412c4471024406a013004800a8026,0x20944d64b3d1ab868e1a304750bcc04a00a8026,0x2f3014404c012804800c802a00a0026,0x2f3013004a012003200b002a00a0026,0x4d6468d093424801a8026,0x135911b424d01b406a0120026,0x13592bd446f013402c,0x4d6468d11ac04d00b0026,0xbcc04a012003200b002a00a0026,0x68d11ac04b00b0026,0x13592cf48b3123046f0bcc28d,0x13592bd08f501b402a,0x135934608f41ab84af1240475,0x4d648b31ad02f3092006d013004b00a8026,0x80513590bcc06d013004b012002c00a8026,0x15be4d64494123024801b0026,0x13590bcc04c012c04800c802c00a8026,0x56f8f372b548af124046f,0x56f9358124046f01b404c00a8026,0x15be4d6046f0bcc06d013004b00a8026,0x13583c5cd18345848c11ac2f30ac4026,0x135811ac2f30ac406d013004b00a8026,0x135822bc6b31ac448c11b446b0bcc2b101b0026,0x56f8ad51abc692,0x15be4d606d51abc6981a48690123046b00a8026,0xbcc04c012c04800c802c00a8026,0x4d64b3d22b868c123046f0bcc02a,0xad523d08af11bc04b,0x4d6468c12d04ae0bcc24801b404b00a8026,0x55f0b181b5c6b2]))) else (if j < 33 then (if j < 31 then [0x13591a302f3013404b012003200a8026,0x56f8f372b548af11bc04b,0x13583c58248013404b00a8026,0x2f3012003200b002a00a0026,0x13592bd448d11b004c00a0026,0x4d64af42b548b01acc4b10124026,0x4d753592cdcb182bc82f3,0x4d753592bc86ae12342f3013004900a0026,0x13592b548ae1cf468d12342f3013004900a0026,0x135922b873d0bcc04c012804900a0026,0x135923cc46a0ac426b092c04a,0x4d648af11a82f3012802c00a0026,0x207f81f446d0acc049,0x135933d8af5123404a012402c00a0026,0x13591b5447411b42b10124028,0x56f957c2bd0ad522c06b10ac42490128028,0x135d4d64b3d2bc846c0bcc26d,0x13592cf4af42b5468d12344740bcc2b10a3408d012804900a0026,0x805135933d82f3012804900b002a00a0026,0x4d64cf62bd448c0a3424d0130026,0xaf22b5c46b0a44249,0x4d7535933d88ae0bcc28d013004b012402c00a0026,0x135d4d64af422d048c0bcc28d,0x4d753592bd08b40bcc28d012c04900b0028,0x4d64cf62bd48ae012c04900b0028,0x805135934d8cf622b82f30a3404b012402c00a0026,0x805135933d88ae0bcc04900b002a00a0026,0x4d648af1ad46ae11b0028,0x13592b548af1abc26b,0x34d8ad423cc69211b802a,0x13592b5046b012402a,0x4d642f30b4c03200b002a00a0026] else (if j < 32 then [0x135d3cdcad51cdc6900ad4028,0x13582b548b522bc2f30ac404900c802c00a0026,0x135d3cdcd3723cc02a,0x15be4d60d371abc46b0bcc2b1012402a00a0026,0x13583d74ad422c469011a802a,0x15be4d60ad40bcc2b1012402a00a0026,0x4d60af22b5095c11ac04900a8026,0x2f30b4c03200b002a00a0026,0x13593cd8cf622b846b0a3404900b0028,0x135922b86f512c44910bcc04900a0026,0x4d64f362bd0ad522b868d0bcc28d012402c00a0026,0x135922b804900c002e00b002a00a0026,0x135922bc6b51ab846c00c0028,0x15be4d64ad522bc6af09ac049,0x4d6404900c002e00b002a00a0026,0x135d4d64ad71a4068e1a304910a34026,0x4d753592c50af423d08ae1a3046d11ac2f300a8026,0x135d4d64af422b846d11ac2f309b402c00a8026,0x4d753592cf4b142b5c8ae1a3868c0bcc04800a8026,0x4d7535922b846b0bcc04800b002a00a0026,0x2b5469311cc46c092404800a8026,0x13593d74ad522b84730bcc04800b002a00a0026,0x4d64f5d22b84730bcc04800b002a00a0026,0x56f8ad511b046b0120026,0x55f08b322c446d0924048,0x56f93592b5491422cc8af0120026,0x13592b5046b0924048,0x135900c002e00b002a00a0026,0x4d60f182b549141ac448c11ac04900a0026,0x4d60ad524508af1ac404900a0026,0x4d609140bcc2b1012402a00a0026,0x4d60ad522d48af0bcc2b10120026] else [0x135834f446c0bcc04800a8026,0xc002e00b002a00a0026,0x157c2bd08ae11ac2910a34049,0x3c60d591ac46ae11b0028,0x17be4de8ad51abc4f409d4049,0x3c60d592bd06ae11b0028,0x135933d8ad522b82f3012403100b002a00a0026,0x4d64cf62b548ae012403100b002a00a0026,0x135933d88ae012403100b002a00a0026,0x8ae11b004800c402a00a0026,0x4d648f622b82f3012003100b002a00a0026,0x4d64cf622b803100b002a00a0026,0x157c2bd0ad522bc46c0a44028,0x13592bd08af0a4404900a8028,0x4d64af422bc46c0a4402a00a0026,0xad523d08af11bc24b,0x4d6402e00b002a00a0026,0x135824502b1012402a00a0026,0x4d60ad522d48af0120026,0x135811b004800a8026,0x825d3583c586ae11bc05100a8026,0x2e00b002a00a0026,0x135900b002a00a0026,0xb002a00a0026,0x4d64d361ac046c09b4028,0x4d74b1c1cf46b20ac8028,0x20344d7535923c846a0bcc26b,0x4d64d362bd004900c002d00a8028,0xf362c506b211ac28d012402a,0x207480f557c2c708b21b546b211a802d,0x847d57c3c74d3623506d71b546b80bcc028,0x135934d804900c002d00a8028])) else (if j < 34 then [0x4d6404900c002d00a8028,0x55f0f182bd06ae11b0028,0x4d648ae11b029109c426d01b4028,0x827a03680d11c034d869311a826b,0x81d157c3c58d362bd0af324506b20a4428d012403100b4028,0x81d157c22c86f21b546b211b846a0bcc03100b4028,0x4d64ad5012402d00a8028,0x1359012402d00a8028,0x135934d8af422c04b011ac026,0x13592bd46d50acc04800b4026,0x13592bd4af31b5446b023404800b4026,0x34d846b0ac002a00a0026,0xd3600c002a00a0026,0xc002a00a0026,0x4d64d3622b868c13cc46b00a8026,0xd3611ac02a00a0026,0x34d802a00a0026,0x2a00a0026,0x135934d88f31ab846c00ac028,0x4d64af41b5446d0a4004900b0028,0x13592bd404900b0028,0x135934d88f31ab846c00ac028,0x4d64d362bd046b012402c00ac028,0x13592b548af11a826b,0x4d64d36012402c00ac028,0x135934d88f31ab846c00ac028,0x157c2bd0af322cc6d51ac82b00a30028,0x135934d846b012402d00ac028,0x135934d8ad511b046a09b426b01b4028,0x4d64d362bd028d012402d00ac028,0x81d157c3cd88b21ac846a00c002b,0x135934d804900a0026] else (if j < 35 then [0x4d6404900a0026,0x4d64d3611b046b0120026,0x205555e8d38246891823cc24b,0x55f157a2b5491422cc6d511bc28c092c04b,0x55f0cf82bf44770ac424d,0x157c55e8d362bd091422cc46d012002c00ac026,0x4d64d36012002c00ac026,0x157c2c50af411b446b0924048,0x157c55e8af42b549141b5446f093424b092002b,0x211f827557c11dc28d094402b,0x20bf82f557c45f4cf822cc8b111dc24d,0x157c55e8d362c50af4245046d012002d00ac026,0x55f0b1422c047311b804800ac026,0x4d64af51b5446f00b4026,0x135934d804800ac026,0x4564f1934dccf82bcc736,0x135900a0026,0x34d86b111ac04900a0026,0xd361ac404900a0026,0x3cdcd362c506b011b026d,0x157b4df4af41b546b21ac02900a30028,0x34d804900a0026,0x2b5491411b046b0120026,0x157b4df4af41b5446d11ac28c092402b,0x34d8af400a0026,0xd3600a0026,0x55f135834dc8f723cc8b11b546b31a60028,0x22c46d51acc6b111ac04900a0026,0x827607d5efc8b111a824900a0026,0x3df4ad41a404b111a8028,0x825d57d2b506d51a4446a09ac028,0x8b11b546b31ac404900a0026] else [0x157c4d60d3734588f322c446c09c4028,0x2bd046c11ac04900a0026,0x827557c4d60d3734588b111b027100ac028,0x209d826557b4de869109ac06b,0xaf411b004900a0026,0x11b004900a0026,0x4d60d372bd06b21ac046e0a4028c,0x5efc6f31ae0028,0x4900a0026,0x46c00a0026,0x2bd046e00a0026,0x55f0af400a0026,0x82f60544d611be4560ad51acc46f11b428c,0xaf42bc8ad500a0026,0x83793583c588f222bc6ae13c8475,0x2bd0af200a0026,0xaf400a0026,0xa0026,0x17be55e8af22b548f322b869100a8029,0x5ef8f183564af22b548f222b8026,0x17be3c64d5934f0d3822c468d0a34026,0x5ef935d3c64d5934f0d362c508b622c468d0a34026,0x17be4de917a34f4d3822c46b30a34026,0x11be45e8d362c508b6123028d,0x5ef935934d8af21a4446c0a34026,0x3c648b51c5068d0a34029,0x20bc34d88b622d048c,0x135934d8af21a4446c0a34026,0x4d64d362bd046c0a34026,0xad61a404b111a826a,0x13592b58ad522bc6af12c4026,0x5ef93593c60d362bc846c0a30026])))) else (if j < 42 then (if j < 39 then (if j < 37 then [0x84757be4564f1934d8ad31ac469012c4026,0x5ef93593c64d362b548b11ac44b10a30026,0x17be4d64d362bc88b11ac446c0a30026,0x17be4de891c24606d51a48470,0x17be4de93592bd0ad522d48af1abc026,0x5ef935934d8af411b0026,0x20bc4d6517c34d897c11b046b0934049,0x135945f0f7c34d897c22c48ae1ac446c0a30026,0x4d6517c3df0d362b5497c22bc4b111b0026,0x135934d8af411b0026,0x17be4d64d3722c48ae1abc026,0x17be4d64f7d3c648f322bc026,0x5ef935934dc8b11abc026,0x135c4d64ad62b508b122b8026,0x4d713593c6497c22bc6af11ac026,0x4d64af411b0026,0x847e0bf81f57be55f08d722c06b3135c24d092c029,0x135911b0026,0x157b2bc8ad923cc691,0x20944d7515834d8b16123046a,0x82f135d4d6068d0934029,0x82515be4d60d362c70b162bc868d123046a0934026,0x137d4d60f1834d8af222cc8b122b8026,0x69012c446a09a8026,0x4df53583c60d362bc88b322c4026,0x4df535845f4d362bc88b322c4026,0x17be4d60d3622cc8b11ac4026,0x17be4d60f172bd8af22b4c48c11ac026,0x17be4d60d372bc88b322b8026,0x17be4d60af222bc6b311ac026,0x80c517b3ce469011a8029,0x157d34e4cf623cc691093c029] else (if j < 38 then [0x55f4f1833d8ad422bc4ae11a8026,0x34dccf623cc69112d424b,0x82595be4df535834dc8af123846a,0x56f91be34e0d372b60ad41a4c4b511a824b,0x56f957d4df535835f4d373460cf62ce0ad823c88af1a4c4b511a824b,0x5ef93583c60d3733d88af11a8026,0x17be3c648af1a4046a,0x55f535846f8ad423c88af1a4c4ae11a8026,0x15be46f8d3834dcad41a4c4b511a824b,0x209656f935834dc8af123846a,0x5ef95be4df13584560ad423d88b51a4c4b511a824b,0x5ef95be4d611be34dccf623c88af1abc69311a8026,0x17be2bd0af211b0026,0x15be3d74d3724709161b5c69209c0026,0x5ef8af411b0026,0x17be4d60d362bd44700a30029,0x4570f381a58470,0x20775ef957d2d60af523cc4d511c046b0934049,0x56f8f5c2d70ad31a3428c,0x17be11b0026,0x4600adc22bc4ae,0xcf612d446c11ac026,0x2bd046c11ac026,0x46c11ac026,0x2bd08ae11b0026,0xaf411b0026,0x11b0026,0x836207c81e19be5ef935911d026e,0xaf41a30026,0x135911ac026,0x4d60d362bd44700a30029,0x17be11ac026] else [0x11ac026,0x20d85ef8af423cc026,0x17be3c60d362bd0026,0x5ef8d362bd0026,0xd362bd0026,0x17be34dc026,0x34dc026,0x117b23cc026,0x5ef8026,0x26,0x20b882757be4d64d361a4c49011ac250,0x20b881f57be4d64f1834d869011b046b,0x135934d8ad61ac46ae1a404af,0x17be4d64f1834d8af21a4046b,0x5ef93593c60d362bc846b,0x81f557a3df4d592d64af42bcc69011b046b,0x81f57be4d651bf3df4af42b546b011c446d,0x81f57be4d64f1834d8af423cc46b,0x81f117d3df4dbe2d64af42bcc69011b0248,0x17be2ce4ad5123024a,0x5ef93592bd0af32b548f423cc8d51ad069013d0493,0x45f4d592bd0af324504d51248248,0x17be4d64f1834d8af423cc46b,0x5ef93593c60d362bd046b,0x5ef95be4564f1934d88f31ac446b,0x81d17be3564d36124c46c11ac24a,0x5ef95be55e91593c64d5934d8b592c50af2245046b,0x17be4d64d362bd046b,0x137d46fcb3d2bc8492,0x82f95be55fcd3834d8b3723cc24c,0x137d4d60d362bc88f3092c248,0x81d4f3734d89141a4046b])) else (if j < 40 then [0xf1723cc6b11ab824a,0x4df535834d8af223cc46b,0x135d4d60f1c2bc868c123426d,0x56f935834d8b1c2bc868c123426d,0x4df535834d8b142bc846b,0x157b2bd0af324506d5092c248,0x137d4d60d362bd0af323cc46b,0x135d4d60b162bd0af324d88d522c846b,0x56f935834d8af42bcc8b211ac24a,0x5ef8d362bd046b,0x17be4d64f7d3c648f322bc248,0x17be4d64d3722bc46b,0x5ef935934dc46b,0x17be56f957d34dcaf22b548f3,0x15be55f4d3834dcad423cc492,0x157d4d60ad82b588f322bc6ae,0x56f957d4d6115934e4d3723cc8af1a484af1248248,0x5ef95be4d60d372bc88f31a4868c1248248,0x82e205c5ef8f5c34dcaf22b54248,0x5ef8d372bc88f311ac24b,0x157d2b508f31ac46ae12bc24a,0x15be55f51593cdcd392bd88f31ad449011ac24a,0x15be3d74d3723cc6b51a40491,0x17be56f8d372bc88f311ac24a,0x17be34dcaf223cc46b,0x5ef95be55f4d372bc8ad522cc68c0928248,0x56f957d4d60ad423c88af1ab84af,0x15be34e0d372b508f21ad446b,0xf1734dcaf41a4046a,0x5f017bf,0x5f817bf,0x5efd17d] else (if j < 41 then [0x5efd57d,0x5efcf7d,0x5efcd7d,0x5efcb7d,0x5efc97d,0x5efc77d,0x34d84d4,0x123424b,0xad612c44ae,0x2bd44b1,0x12c424d,0x12cc24d,0x11cc249,0x56fcd5d,0x124424b,0x66fd19d,0x66fcf9d,0x66fd59d,0x66fd79d,0x66fcb9d,0x66fc79d,0x2bd48b1,0x11b4249,0x1bd4471,0x11c4249,0x2bd42b1,0x2bd46b1,0x4574d17,0x11ac249,0x81e557b2d6c8b722c06b0,0x13cc251,0x13e4251] else [0x46fcf1d,0x84811bf,0x46fcb1d,0x46fc71d,0x2bf0af5,0x124c24b,0x34f0ad4,0x36fcd3c,0x34f06d4,0x34f08d4,0x14dc255,0x126424b,0x2cf0af5,0x82f0af5,0x4f04af5,0x81f06f5,0x81704f5,0x56fcf5d,0x56fcb5d,0x8158d17,0x11e4249,0x11ec249,0x8380dbf,0x56fc75d,0x56fc95d,0x34e84d4,0x34e04d4,0x11dc249,0x56fd15d,0x36fcadd,0x12dc24d,0x12e424d]))) else (if j < 45 then (if j < 43 then [0x93404c,0x12ec24d,0x8160d19,0x125c24b,0x13dc251,0x8040251,0x8170d1d,0x24f0694,0x2cf08b4,0x3c58d372bc84ae,0x209656f935834dc8af1a3824a,0x11be45751583c5cd3922bc6b51abc68e11cc24a,0x17be56f8d372bc88f222cc46b,0x20bc82e17be34dcad51a3024a,0x17be34dcb142bc846b,0x5ef8af411ac24b,0x56f957d34dcaf42bccad523cc6901a3824a,0x15be34e0d372b508f31a4024a,0x55f4f5d2bd06b0124024a,0x55f51593d74d392bd0af32b508f31ab86900928248,0x5ef95be3c58af423cc46b,0xf172bd0af323cc24a,0x5ef8af423cc46b,0x55f4f5d3c58d372bd08f2235c6b01a3824a,0x5ef95be55f4f172bcc8f6234c24a,0x17be56f935834dcaf42bcc8f623c86b01a3824a,0x17be2bd046b,0x34d8af411ac24b,0x4d64f1934d8af223cc24a,0x5efc8b5123426d,0x17bf34d8af211ac24a,0xd362bd046b] else (if j < 44 then [0x81715be4d651803df0d3711ac24c,0x56f957c34dcb1c2bc8ad523cc248,0x11802b708af1ad046b,0x81715be55f11803df0d373470b1c2bc88f31bc846b,0xaf411ac24b,0x55f0f1934dcaf223cc24a,0xf1634dcb372bc88f21a3024a,0x157c3c5cd372b546b30928248,0x209c56f957c4d70f7c34dcb1c2bc88f21a3868c0928248,0x55f117c3c5cd372b548b722cc68c0928248,0x55f117c3df0d372c50af211ac24a,0x81711801a3848f,0x2bd046b,0x3564af42b5c24b,0x5ef957c2bd04d512c424b,0x17be34d8af42bc824b,0x19be5ef957c2ce0af4135424b,0x5ef8d362bd024b,0xd362bd024b,0x4d64d3723cc46a,0xf172bd024b,0x205655f515934e48f312bc46a,0x157d3c58d3723cc8b1124846a,0x2bd024b,0x17be4de8ad62b5471412d44af11a8250,0x5ef957c34d8af42bc88f3,0x17be55f0f182bc8ad523c846a,0x5ef915f3df4f1934d86f3,0x157a3c64d5d356cb182be8ad7,0x5ef957c3c64d362be8ad51bc84b312c446a,0x5ef957c34d8af22b548f212cc46a,0x17be55f0d362bd0af2] else [0xd592bd0ad51c5068c,0x56f937a3cdc6f81a3c4d5123c249,0x17be5e755be3564af82bd0af32b5495922c04d5,0x5ef95be4d64d592bd0af32b5495923cc4d5,0x34d8af32b5046a,0x205455e8f1835648f213544ba12c824a,0x17be3c64d362bd0af3,0x157a3c60d592bd08f2135424d,0x5ef957c34d8af4,0x157b4d753582bc88f311a8250,0x137d4d60d362bc88f3124c46a,0x157f4d753584574d382bf0af21234470,0x56f935834d8af42bc88ae,0x5ef8d362bd0af2,0x5ef8d362bd08f3,0x179c2bd0af323c88d51bd0249,0x5ef95be34d8af4,0x17be34d8af4,0x135d34d8af42bc8249,0x3df0f1934d88b111a8248,0xd362bd0af2,0x34d8af4,0x157d2bd08f312bc472,0xf172bd08f3,0x5ef8af42bc88f3,0x17be4d64af42bc86f3,0x56f93584564d3934dccfa2cd86f3,0x15be55f53583c58af42bc88f21bcc472,0x84820b85ef937e2c5caf42b544b3,0x17be56f8af42bc8249,0x17be2bd0af22b54249,0x5ef8af42bc8249])) else (if j < 47 then (if j < 46 then [0x5ef935934dc8ae1a5424c,0x19be56f915a34e0ad923504b3,0x15be55f4d372be8af62bc8ad523504b3,0x157d55e93583c58cf61a5447311c428f,0x81d95be4d60d3722b86951a3c4af,0x81dd57d4d60f1634e4cf61a5447311c428f,0x17be56f8d372be8af62bc88ae1a5468f12cc248,0x17be2bd0af2,0x4d64af42bc8249,0x3c58af42bc8249,0x46f8d1c345cb1c2c5c46a,0xaf42bc8249,0x4d70f161bc8695,0x2bd0af2,0x2bd0249,0x5ef9359457caf4,0x5ef8f162bd04b2,0x17be3c58af4,0x3c58af4,0x17be56f8af4,0x5ef8af4,0xaf4,0x17be3cd86b3135424d,0x5ef935d1354249,0x205455e8f3835644d512e8248,0x5ef935d135424d,0x55f119c2c604b309b8248,0x17be4d74d36,0xf382c5cb141d70249,0x35ecb5a2c506d50934248,0x5ef8d36,0x17be56f915d11b024d] else [0x5ef95be0934249,0x5ef95be34e0472,0x56f937a4574f5813dc47a,0x17be56f8249,0x4df4b171d70249,0x5e7517b2c5c46c,0x5ef8249,0x17be34e0b5d2c58916,0x17be56f915d,0x5ef95be22cc24d,0x5e74d3b34e495823548b6,0x17be5e755be1ad848f,0x179d55f4d3b34e4b1422c848e,0x5ef979d56f824d,0x17be56f824d,0x5ef979d56f84b3,0x17be5e755be,0x5ef95be,0x17be34e024d,0x5ef8d38,0x5ef84b6,0x5ef957a,0x17be2c508d5,0x5ef8b14,0x5ef8f19,0x17be,0x17be,0x4e74249,0x4e70d38,0xb140934249,0x2c54249,0x249]) else (if j < 48 then [0x34e024d,0xd38,0x19be1b5424d,0x66f824d,0x66f824d,0x24d,0x66f8f361b5c4b3,0x19be1b544b3,0x66f84b3,0x19be,0] else []))))))[i % 32]?.getD 0
def readInput (i : Nat) : Mask := mask (premise guard (inputCode i))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section0 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 0, Sat v (unpack (saved i))) :
    ∀ i < 24, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 0) hp h 0xa44a4761f036 (by decide +kernel)
  have h := advance (base := 2631) (i := 1) hp h 0xa44a4761f037 (by decide +kernel)
  have h := advance (base := 2631) (i := 2) hp h 0xa44a4774305b (by decide +kernel)
  have h := advance (base := 2631) (i := 3) hp h 0xa4a (by decide +kernel)
  have h := advance (base := 2631) (i := 4) hp h 0xa44a4774305c (by decide +kernel)
  have h := advance (base := 2631) (i := 5) hp h 0xa44a4781606c (by decide +kernel)
  have h := advance (base := 2631) (i := 6) hp h 0xa44a478c0072 (by decide +kernel)
  have h := advance (base := 2631) (i := 7) hp h 0xa44a4792e074 (by decide +kernel)
  have h := advance (base := 2631) (i := 8) hp h 0xa44a47743098 (by decide +kernel)
  have h := advance (base := 2631) (i := 9) hp h 0xa44a47743099 (by decide +kernel)
  have h := advance (base := 2631) (i := 10) hp h 0xa44a4761f0b3 (by decide +kernel)
  have h := advance (base := 2631) (i := 11) hp h 0xa52 (by decide +kernel)
  have h := advance (base := 2631) (i := 12) hp h 0xa44a478160b4 (by decide +kernel)
  have h := advance (base := 2631) (i := 13) hp h 0xa44a478c00c6 (by decide +kernel)
  have h := advance (base := 2631) (i := 14) hp h 0xa44a4792e0d1 (by decide +kernel)
  have h := advance (base := 2631) (i := 15) hp h 0xa44a4792e0d2 (by decide +kernel)
  have h := advance (base := 2631) (i := 16) hp h 0xa44a4761f0dc (by decide +kernel)
  have h := advance (base := 2631) (i := 17) hp h 0xa470e0 (by decide +kernel)
  have h := advance (base := 2631) (i := 18) hp h 0xa470e1 (by decide +kernel)
  have h := advance (base := 2631) (i := 19) hp h 0xa44a47816105 (by decide +kernel)
  have h := advance (base := 2631) (i := 20) hp h 0xa44a47816106 (by decide +kernel)
  have h := advance (base := 2631) (i := 21) hp h 0xa44a478c013f (by decide +kernel)
  have h := advance (base := 2631) (i := 22) hp h 0xa5d (by decide +kernel)
  have h := advance (base := 2631) (i := 23) hp h 0xa44a478c0140 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section24 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 24, Sat v (unpack (saved i))) :
    ∀ i < 48, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 24) hp h 0xa44a4792e169 (by decide +kernel)
  have h := advance (base := 2631) (i := 25) hp h 0xa60 (by decide +kernel)
  have h := advance (base := 2631) (i := 26) hp h 0xa44a4792e16a (by decide +kernel)
  have h := advance (base := 2631) (i := 27) hp h 0xa44a477431a0 (by decide +kernel)
  have h := advance (base := 2631) (i := 28) hp h 0xa471ae (by decide +kernel)
  have h := advance (base := 2631) (i := 29) hp h 0xa471af (by decide +kernel)
  have h := advance (base := 2631) (i := 30) hp h 0xa44a478c01d8 (by decide +kernel)
  have h := advance (base := 2631) (i := 31) hp h 0xa44a4792e200 (by decide +kernel)
  have h := advance (base := 2631) (i := 32) hp h 0xa44a4781622d (by decide +kernel)
  have h := advance (base := 2631) (i := 33) hp h 0xa68 (by decide +kernel)
  have h := advance (base := 2631) (i := 34) hp h 0xa47240 (by decide +kernel)
  have h := advance (base := 2631) (i := 35) hp h 0xa47241 (by decide +kernel)
  have h := advance (base := 2631) (i := 36) hp h 0xa44a479ad25b (by decide +kernel)
  have h := advance (base := 2631) (i := 37) hp h 0xa44a479ae25c (by decide +kernel)
  have h := advance (base := 2631) (i := 38) hp h 0xa44a4792e269 (by decide +kernel)
  have h := advance (base := 2631) (i := 39) hp h 0xa45298 (by decide +kernel)
  have h := advance (base := 2631) (i := 40) hp h 0xa6f (by decide +kernel)
  have h := advance (base := 2631) (i := 41) hp h 0xa44a478c0299 (by decide +kernel)
  have h := advance (base := 2631) (i := 42) hp h 0xa44a478c029a (by decide +kernel)
  have h := advance (base := 2631) (i := 43) hp h 0xa472b2 (by decide +kernel)
  have h := advance (base := 2631) (i := 44) hp h 0xa472b3 (by decide +kernel)
  have h := advance (base := 2631) (i := 45) hp h 0xa472b4 (by decide +kernel)
  have h := advance (base := 2631) (i := 46) hp h 0xa442f0 (by decide +kernel)
  have h := advance (base := 2631) (i := 47) hp h 0xa76 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section48 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 48, Sat v (unpack (saved i))) :
    ∀ i < 72, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 48) hp h 0xa452f1 (by decide +kernel)
  have h := advance (base := 2631) (i := 49) hp h 0xa44a4792e2f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 50) hp h 0xa44a4792e2f3 (by decide +kernel)
  have h := advance (base := 2631) (i := 51) hp h 0xa44a4792e2f4 (by decide +kernel)
  have h := advance (base := 2631) (i := 52) hp h 0xa462f5 (by decide +kernel)
  have h := advance (base := 2631) (i := 53) hp h 0xa47312 (by decide +kernel)
  have h := advance (base := 2631) (i := 54) hp h 0xa47313 (by decide +kernel)
  have h := advance (base := 2631) (i := 55) hp h 0xa44a479ad336 (by decide +kernel)
  have h := advance (base := 2631) (i := 56) hp h 0xa44a479ad337 (by decide +kernel)
  have h := advance (base := 2631) (i := 57) hp h 0xa44a479ae338 (by decide +kernel)
  have h := advance (base := 2631) (i := 58) hp h 0xa44a479b19b033a97d33935d (by decide +kernel)
  have h := advance (base := 2631) (i := 59) hp h 0xa44a479b133a (by decide +kernel)
  have h := advance (base := 2631) (i := 60) hp h 0xa44375 (by decide +kernel)
  have h := advance (base := 2631) (i := 61) hp h 0xa44376 (by decide +kernel)
  have h := advance (base := 2631) (i := 62) hp h 0xa44377 (by decide +kernel)
  have h := advance (base := 2631) (i := 63) hp h 0xa44378 (by decide +kernel)
  have h := advance (base := 2631) (i := 64) hp h 0xa44379 (by decide +kernel)
  have h := advance (base := 2631) (i := 65) hp h 0xa4437a (by decide +kernel)
  have h := advance (base := 2631) (i := 66) hp h 0xa4437b (by decide +kernel)
  have h := advance (base := 2631) (i := 67) hp h 0xa4437c (by decide +kernel)
  have h := advance (base := 2631) (i := 68) hp h 0xa4437d (by decide +kernel)
  have h := advance (base := 2631) (i := 69) hp h 0xa4437e (by decide +kernel)
  have h := advance (base := 2631) (i := 70) hp h 0xa4437f (by decide +kernel)
  have h := advance (base := 2631) (i := 71) hp h 0xa45380 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section72 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 72, Sat v (unpack (saved i))) :
    ∀ i < 96, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 72) hp h 0xa45382 (by decide +kernel)
  have h := advance (base := 2631) (i := 73) hp h 0xa44a479ad38d (by decide +kernel)
  have h := advance (base := 2631) (i := 74) hp h 0xa91 (by decide +kernel)
  have h := advance (base := 2631) (i := 75) hp h 0xa44a479ae38e (by decide +kernel)
  have h := advance (base := 2631) (i := 76) hp h 0xa44a479b038f (by decide +kernel)
  have h := advance (base := 2631) (i := 77) hp h 0xa44a479ae3d3 (by decide +kernel)
  have h := advance (base := 2631) (i := 78) hp h 0xa95 (by decide +kernel)
  have h := advance (base := 2631) (i := 79) hp h 0xa44a479af3d4 (by decide +kernel)
  have h := advance (base := 2631) (i := 80) hp h 0xa97 (by decide +kernel)
  have h := advance (base := 2631) (i := 81) hp h 0xa44a479ad3e5 (by decide +kernel)
  have h := advance (base := 2631) (i := 82) hp h 0xa99 (by decide +kernel)
  have h := advance (base := 2631) (i := 83) hp h 0xa44a479b03e6 (by decide +kernel)
  have h := advance (base := 2631) (i := 84) hp h 0xa44a479ad3e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 85) hp h 0xa44a479b13e8 (by decide +kernel)
  have h := advance (base := 2631) (i := 86) hp h 0xa44a479ad3e9 (by decide +kernel)
  have h := advance (base := 2631) (i := 87) hp h 0xa44a479ad3ea (by decide +kernel)
  have h := advance (base := 2631) (i := 88) hp h 0xa44a479ae3eb (by decide +kernel)
  have h := advance (base := 2631) (i := 89) hp h 0xaa0 (by decide +kernel)
  have h := advance (base := 2631) (i := 90) hp h 0xa44a479ae3ec (by decide +kernel)
  have h := advance (base := 2631) (i := 91) hp h 0xaa2 (by decide +kernel)
  have h := advance (base := 2631) (i := 92) hp h 0xa44a479ae3ed (by decide +kernel)
  have h := advance (base := 2631) (i := 93) hp h 0xa44a479ae3ee (by decide +kernel)
  have h := advance (base := 2631) (i := 94) hp h 0xa44a479ae3ef (by decide +kernel)
  have h := advance (base := 2631) (i := 95) hp h 0xa44a479af3f0 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section96 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 96, Sat v (unpack (saved i))) :
    ∀ i < 120, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 96) hp h 0xaa7 (by decide +kernel)
  have h := advance (base := 2631) (i := 97) hp h 0xa44a479af3f1 (by decide +kernel)
  have h := advance (base := 2631) (i := 98) hp h 0xa44a479af3f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 99) hp h 0xa44a479af3f3 (by decide +kernel)
  have h := advance (base := 2631) (i := 100) hp h 0xa44a479b13f4 (by decide +kernel)
  have h := advance (base := 2631) (i := 101) hp h 0xa44a479b03f5 (by decide +kernel)
  have h := advance (base := 2631) (i := 102) hp h 0xa44a479b03f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 103) hp h 0xa44a479b13f7 (by decide +kernel)
  have h := advance (base := 2631) (i := 104) hp h 0xa44a47743456 (by decide +kernel)
  have h := advance (base := 2631) (i := 105) hp h 0xa44a4781646f (by decide +kernel)
  have h := advance (base := 2631) (i := 106) hp h 0xa44a478c0481 (by decide +kernel)
  have h := advance (base := 2631) (i := 107) hp h 0xa44a4761f492 (by decide +kernel)
  have h := advance (base := 2631) (i := 108) hp h 0xa46493 (by decide +kernel)
  have h := advance (base := 2631) (i := 109) hp h 0xa47496 (by decide +kernel)
  have h := advance (base := 2631) (i := 110) hp h 0xa44a478164ab (by decide +kernel)
  have h := advance (base := 2631) (i := 111) hp h 0xa44a4792e4be (by decide +kernel)
  have h := advance (base := 2631) (i := 112) hp h 0xa464cc (by decide +kernel)
  have h := advance (base := 2631) (i := 113) hp h 0xa474ce (by decide +kernel)
  have h := advance (base := 2631) (i := 114) hp h 0xa44a4792e4de (by decide +kernel)
  have h := advance (base := 2631) (i := 115) hp h 0xa44a478164eb (by decide +kernel)
  have h := advance (base := 2631) (i := 116) hp h 0xa464ec (by decide +kernel)
  have h := advance (base := 2631) (i := 117) hp h 0xa474f0 (by decide +kernel)
  have h := advance (base := 2631) (i := 118) hp h 0xa44a479ad4f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 119) hp h 0xabe (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section120 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 120, Sat v (unpack (saved i))) :
    ∀ i < 144, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 120) hp h 0xa44a4792e4fa (by decide +kernel)
  have h := advance (base := 2631) (i := 121) hp h 0xa47504 (by decide +kernel)
  have h := advance (base := 2631) (i := 122) hp h 0xa44a479ae505 (by decide +kernel)
  have h := advance (base := 2631) (i := 123) hp h 0xa44a4792e507 (by decide +kernel)
  have h := advance (base := 2631) (i := 124) hp h 0xa46508 (by decide +kernel)
  have h := advance (base := 2631) (i := 125) hp h 0xa4750d (by decide +kernel)
  have h := advance (base := 2631) (i := 126) hp h 0xa44a47816527 (by decide +kernel)
  have h := advance (base := 2631) (i := 127) hp h 0xa44a478c0544 (by decide +kernel)
  have h := advance (base := 2631) (i := 128) hp h 0xa44a4792e55c (by decide +kernel)
  have h := advance (base := 2631) (i := 129) hp h 0xa44a4774357b (by decide +kernel)
  have h := advance (base := 2631) (i := 130) hp h 0xa44a4774357c (by decide +kernel)
  have h := advance (base := 2631) (i := 131) hp h 0xa44a4774357d (by decide +kernel)
  have h := advance (base := 2631) (i := 132) hp h 0xa44a4774357e (by decide +kernel)
  have h := advance (base := 2631) (i := 133) hp h 0xa4657f (by decide +kernel)
  have h := advance (base := 2631) (i := 134) hp h 0xa47588 (by decide +kernel)
  have h := advance (base := 2631) (i := 135) hp h 0xa44a4792e5b6 (by decide +kernel)
  have h := advance (base := 2631) (i := 136) hp h 0xa44a478165c8 (by decide +kernel)
  have h := advance (base := 2631) (i := 137) hp h 0xa465c9 (by decide +kernel)
  have h := advance (base := 2631) (i := 138) hp h 0xa475d2 (by decide +kernel)
  have h := advance (base := 2631) (i := 139) hp h 0xa44a4792e5df (by decide +kernel)
  have h := advance (base := 2631) (i := 140) hp h 0xa465f3 (by decide +kernel)
  have h := advance (base := 2631) (i := 141) hp h 0xa475fa (by decide +kernel)
  have h := advance (base := 2631) (i := 142) hp h 0xa46609 (by decide +kernel)
  have h := advance (base := 2631) (i := 143) hp h 0xa47611 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section144 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 144, Sat v (unpack (saved i))) :
    ∀ i < 168, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 144) hp h 0xa44a4761f620 (by decide +kernel)
  have h := advance (base := 2631) (i := 145) hp h 0xa44a479ad628 (by decide +kernel)
  have h := advance (base := 2631) (i := 146) hp h 0xa44a479ae629 (by decide +kernel)
  have h := advance (base := 2631) (i := 147) hp h 0xa45a596279c1ada (by decide +kernel)
  have h := advance (base := 2631) (i := 148) hp h 0xa44a478c0634 (by decide +kernel)
  have h := advance (base := 2631) (i := 149) hp h 0xa44a4792e64e (by decide +kernel)
  have h := advance (base := 2631) (i := 150) hp h 0xa84673abcabb (by decide +kernel)
  have h := advance (base := 2631) (i := 151) hp h 0xa44a47816670 (by decide +kernel)
  have h := advance (base := 2631) (i := 152) hp h 0xa44a47816671 (by decide +kernel)
  have h := advance (base := 2631) (i := 153) hp h 0xa46672 (by decide +kernel)
  have h := advance (base := 2631) (i := 154) hp h 0xa4767f (by decide +kernel)
  have h := advance (base := 2631) (i := 155) hp h 0xa44a4792e698 (by decide +kernel)
  have h := advance (base := 2631) (i := 156) hp h 0xa44a478c06b6 (by decide +kernel)
  have h := advance (base := 2631) (i := 157) hp h 0xa44a478c06b7 (by decide +kernel)
  have h := advance (base := 2631) (i := 158) hp h 0xa466b8 (by decide +kernel)
  have h := advance (base := 2631) (i := 159) hp h 0xa476d0 (by decide +kernel)
  have h := advance (base := 2631) (i := 160) hp h 0xa846f9ac4ac3 (by decide +kernel)
  have h := advance (base := 2631) (i := 161) hp h 0xa44a4792e7ceae00f4 (by decide +kernel)
  have h := advance (base := 2631) (i := 162) hp h 0xa44a4792e6f7 (by decide +kernel)
  have h := advance (base := 2631) (i := 163) hp h 0xa466f8 (by decide +kernel)
  have h := advance (base := 2631) (i := 164) hp h 0xa4770e (by decide +kernel)
  have h := advance (base := 2631) (i := 165) hp h 0xa44a479ae71d (by decide +kernel)
  have h := advance (base := 2631) (i := 166) hp h 0xa44a4792e770 (by decide +kernel)
  have h := advance (base := 2631) (i := 167) hp h 0xa44a478c078f (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section168 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 168, Sat v (unpack (saved i))) :
    ∀ i < 192, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 168) hp h 0xa44a478c0790 (by decide +kernel)
  have h := advance (base := 2631) (i := 169) hp h 0xa46791 (by decide +kernel)
  have h := advance (base := 2631) (i := 170) hp h 0xa477ab (by decide +kernel)
  have h := advance (base := 2631) (i := 171) hp h 0xa44a4792e7cd (by decide +kernel)
  have h := advance (base := 2631) (i := 172) hp h 0xa44a4792e7ce (by decide +kernel)
  have h := advance (base := 2631) (i := 173) hp h 0xa467cf (by decide +kernel)
  have h := advance (base := 2631) (i := 174) hp h 0xa477e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 175) hp h 0xa44a479ad851 (by decide +kernel)
  have h := advance (base := 2631) (i := 176) hp h 0xa45a6aaf78409bc (by decide +kernel)
  have h := advance (base := 2631) (i := 177) hp h 0xa44a479ae852 (by decide +kernel)
  have h := advance (base := 2631) (i := 178) hp h 0xa44a45a479b0a6aaf9af7a23aadaaca699bca38825685841ae2a3583da6c8569b48322433fd846a6d8589b724783741084d8539c99498db8f59697681e420c0ea7ac20ba752c17e826d88aaec32062a778779a7932ba7a9cc9cb3009d2869a3ba939f939b2b031088469c5e353b0c0548080144a6558945c09243d560122176 (by decide +kernel)
  have h := advance (base := 2631) (i := 179) hp h 0xae8a84aeb873 (by decide +kernel)
  have h := advance (base := 2631) (i := 180) hp h 0xa44a45a479adadfa86af3a7aa6eafbaf50f489788c3838743daaf6aec9dc659566a0b51e64f65044c87826d8818834359e0a757ad63c8ef9be9bda1ca1a9f49f3a43 (by decide +kernel)
  have h := advance (base := 2631) (i := 181) hp h 0xa44a4792e871 (by decide +kernel)
  have h := advance (base := 2631) (i := 182) hp h 0xa46872 (by decide +kernel)
  have h := advance (base := 2631) (i := 183) hp h 0xa4788a (by decide +kernel)
  have h := advance (base := 2631) (i := 184) hp h 0xa44a479ae89a (by decide +kernel)
  have h := advance (base := 2631) (i := 185) hp h 0xa44a479ad906 (by decide +kernel)
  have h := advance (base := 2631) (i := 186) hp h 0xa44a479ae907 (by decide +kernel)
  have h := advance (base := 2631) (i := 187) hp h 0xa44a45a479b0a748f59c9908 (by decide +kernel)
  have h := advance (base := 2631) (i := 188) hp h 0xa44a479ad97a (by decide +kernel)
  have h := advance (base := 2631) (i := 189) hp h 0xa45b04a7e9bc963 (by decide +kernel)
  have h := advance (base := 2631) (i := 190) hp h 0xa45b04a7e9bc964 (by decide +kernel)
  have h := advance (base := 2631) (i := 191) hp h 0xa44a479ae97b (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section192 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 192, Sat v (unpack (saved i))) :
    ∀ i < 216, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 192) hp h 0xa44a479af97c (by decide +kernel)
  have h := advance (base := 2631) (i := 193) hp h 0xa44a479b097d (by decide +kernel)
  have h := advance (base := 2631) (i := 194) hp h 0xa449b2 (by decide +kernel)
  have h := advance (base := 2631) (i := 195) hp h 0xa449b3 (by decide +kernel)
  have h := advance (base := 2631) (i := 196) hp h 0xa449b4 (by decide +kernel)
  have h := advance (base := 2631) (i := 197) hp h 0xa449b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 198) hp h 0xa449b6 (by decide +kernel)
  have h := advance (base := 2631) (i := 199) hp h 0xa449b7 (by decide +kernel)
  have h := advance (base := 2631) (i := 200) hp h 0xa449b8 (by decide +kernel)
  have h := advance (base := 2631) (i := 201) hp h 0xa449b9 (by decide +kernel)
  have h := advance (base := 2631) (i := 202) hp h 0xa449ba (by decide +kernel)
  have h := advance (base := 2631) (i := 203) hp h 0xa449bb (by decide +kernel)
  have h := advance (base := 2631) (i := 204) hp h 0xa459bc (by decide +kernel)
  have h := advance (base := 2631) (i := 205) hp h 0xa459bd (by decide +kernel)
  have h := advance (base := 2631) (i := 206) hp h 0xa459be (by decide +kernel)
  have h := advance (base := 2631) (i := 207) hp h 0xa459bf (by decide +kernel)
  have h := advance (base := 2631) (i := 208) hp h 0xa459c0 (by decide +kernel)
  have h := advance (base := 2631) (i := 209) hp h 0xa459c1 (by decide +kernel)
  have h := advance (base := 2631) (i := 210) hp h 0xa459c2 (by decide +kernel)
  have h := advance (base := 2631) (i := 211) hp h 0xa459c3 (by decide +kernel)
  have h := advance (base := 2631) (i := 212) hp h 0xa459c4 (by decide +kernel)
  have h := advance (base := 2631) (i := 213) hp h 0xa459c5 (by decide +kernel)
  have h := advance (base := 2631) (i := 214) hp h 0xa459c6 (by decide +kernel)
  have h := advance (base := 2631) (i := 215) hp h 0xa459c7 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section216 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 216, Sat v (unpack (saved i))) :
    ∀ i < 240, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 216) hp h 0xa459c8 (by decide +kernel)
  have h := advance (base := 2631) (i := 217) hp h 0xa459c9 (by decide +kernel)
  have h := advance (base := 2631) (i := 218) hp h 0xa459ca (by decide +kernel)
  have h := advance (base := 2631) (i := 219) hp h 0xa44a479ada17 (by decide +kernel)
  have h := advance (base := 2631) (i := 220) hp h 0xa44a479ada18 (by decide +kernel)
  have h := advance (base := 2631) (i := 221) hp h 0xa44a479ada19 (by decide +kernel)
  have h := advance (base := 2631) (i := 222) hp h 0xa44a479ada1a (by decide +kernel)
  have h := advance (base := 2631) (i := 223) hp h 0xa44a479ada1b (by decide +kernel)
  have h := advance (base := 2631) (i := 224) hp h 0xa44a479ada1c (by decide +kernel)
  have h := advance (base := 2631) (i := 225) hp h 0xa44a479ada1d (by decide +kernel)
  have h := advance (base := 2631) (i := 226) hp h 0xa44a479ada1e (by decide +kernel)
  have h := advance (base := 2631) (i := 227) hp h 0xa44a479aea1f (by decide +kernel)
  have h := advance (base := 2631) (i := 228) hp h 0xa44a479aea20 (by decide +kernel)
  have h := advance (base := 2631) (i := 229) hp h 0xa44a479aea21 (by decide +kernel)
  have h := advance (base := 2631) (i := 230) hp h 0xa44a479afa22 (by decide +kernel)
  have h := advance (base := 2631) (i := 231) hp h 0xa44a479b0a23 (by decide +kernel)
  have h := advance (base := 2631) (i := 232) hp h 0xa660ec63c513a6227743788b656aec1cc44d62a55d878 (by decide +kernel)
  have h := advance (base := 2631) (i := 233) hp h 0xaffaf6aecae8a84afba79aeb7d077856565862a44c51e435 (by decide +kernel)
  have h := advance (base := 2631) (i := 234) hp h 0x4239f034928718e21a2a81a9238635457528435 (by decide +kernel)
  have h := advance (base := 2631) (i := 235) hp h 0x43844351254e63cae77af (by decide +kernel)
  have h := advance (base := 2631) (i := 236) hp h 0xac9ae4a71adeb31a84ae670f7e888b792aafb2232927777769f4e26564c377d4e44c5b32b12b3343744251354c63e6d1af2 (by decide +kernel)
  have h := advance (base := 2631) (i := 237) hp h 0x51951251b1f61d39243658b5a2e9291fb (by decide +kernel)
  have h := advance (base := 2631) (i := 238) hp h 0x52851e23466a221 (by decide +kernel)
  have h := advance (base := 2631) (i := 239) hp h 0x19a1b4ace0110694e7102437104528227235 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section240 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 240, Sat v (unpack (saved i))) :
    ∀ i < 264, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 240) hp h 0xac9ae8ae4a71adeb31a84954423acd45744c443ae11a122fa9ab121411a81a654e2a4ae72c2b3436d57719519799d2e98ba13b1d35425122940f19aa7c9a31 (by decide +kernel)
  have h := advance (base := 2631) (i := 241) hp h 0x8f59691e47775ab464474 (by decide +kernel)
  have h := advance (base := 2631) (i := 242) hp h 0x1a61071a51a9ac723523414179d2a3b3549f0f17cb16344855a2ec2e9a26a0e9a1a3bb0a25d2cb25328d3704b154e52e54111bae7ae213d8587acb0f0ec837a629dcaeb44c87457962a19c78e (by decide +kernel)
  have h := advance (base := 2631) (i := 243) hp h 0x84589361796b846a66a9ab2eab09d7a6e361a2e3fd3b7acd1a19a886d92929341fb11b37453091ace1b412616543f44a51353a6316ae1d3 (by decide +kernel)
  have h := advance (base := 2631) (i := 244) hp h 0xa39a42ab0a9ab0aa70a90abdaa9b088f4b2bb146803fbb1f687b198f18d8aab2528432c6a35584422a381a983d8699a11b528d5898bc5901981b945112256943d72951e21a65d (by decide +kernel)
  have h := advance (base := 2631) (i := 245) hp h 0xb19a6e2779662c6a3898791128589b77d2d55a062a5b04351ee52d24e (by decide +kernel)
  have h := advance (base := 2631) (i := 246) hp h 0x3fb400a90b2eb0a5d3affa6eab0a7027786a9a3b1d3b726c2c732528f8b7361a3b40f959b0fb3d96593fb1ab1c5d7582b07aa62521a842212419743d45151e56965d72921a (by decide +kernel)
  have h := advance (base := 2631) (i := 247) hp h 0xa6eb199879112d528577d5a062a5b04351ee52d24e (by decide +kernel)
  have h := advance (base := 2631) (i := 248) hp h 0xa41a2892686a9a3affa6ea66af29a8b0b1241971ca8e270f31643d451a9a51351e093a2e66d65da542182e81f60f044853a6a428f62f1d75a077c6b5468b092294709f0238 (by decide +kernel)
  have h := advance (base := 2631) (i := 249) hp h 0x78a8b5a6ea6762a22143566851e (by decide +kernel)
  have h := advance (base := 2631) (i := 250) hp h 0x370a9aa6ea5b26eb2eab0a2eae1b1dacd94bb3fb0f40e837b119dc3901a22301a11bc45dace1b42c7b4036ab4113b28d4429a19cc2eca586f2090 (by decide +kernel)
  have h := advance (base := 2631) (i := 251) hp h 0xa679a886da3b3611b412619a43f45351e528097667238740224 (by decide +kernel)
  have h := advance (base := 2631) (i := 252) hp h 0xb209f0a70a67a6e277b0baf2a5b2c93282b7b3cb2eb1d3b73252a4b3eaa4b1aa388f22c6b3bb42a3b9cba5876945daceb43b1198991228677d5a062a5b04351ef528235 (by decide +kernel)
  have h := advance (base := 2631) (i := 253) hp h 0xa70b2b8c9b0aaf2b195fb8f3a389a19d73fbaa9a393b79a83b02a4b3a293457542a510bf5ed48013b02c1a1a4cab8 (by decide +kernel)
  have h := advance (base := 2631) (i := 254) hp h 0xb2ea3ba2aa70a43b1d2e9b0e7b12a4af23b78e92b99f02caaad8f59cbb21b31a85aae88b8e24192773fd9a2325361 (by decide +kernel)
  have h := advance (base := 2631) (i := 255) hp h 0xb2ba6ea70b1926c8f32c6a38b4528d36554192469bb46950a393b2b089456a267977d23462a1f6519 (by decide +kernel)
  have h := advance (base := 2631) (i := 256) hp h 0xb2ca6e984a709a8b2eb1ab0c3b78f22c65d32a49eaa53b3a457ac9a519cc0a90bf9a128d47f5a35ef01662a36a4705199262351f8 (by decide +kernel)
  have h := advance (base := 2631) (i := 257) hp h 0xa70277a5e8c99f0b20a6ea5b2a8328b44438443b47a2ea423708f6b2e3b7b48a38b07aa48d3966400677b1c9a3926235aa62231f842252351965c62a80177d287 (by decide +kernel)
  have h := advance (base := 2631) (i := 258) hp h 0x243832833246834a66af29f0b207e888b31431670f6801e6a9b6d15fb3ada5ba354f11dcb4963c1e44850cb6d854c52d68708f43551251914e7771d345c9669653289688bc589a383b7ab93b005647f0bfa514571a91071982344ca1f6365924 (by decide +kernel)
  have h := advance (base := 2631) (i := 259) hp h 0xae14385120815140bfaf247c48077c1d778da81b08230987b0f8e79dc9a836fa399aa (by decide +kernel)
  have h := advance (base := 2631) (i := 260) hp h 0xb2c5fb6d12650cb48554c08f14e45c589b4bac6a5cade43b1319d012111f5411b51bd2c25932909cc7409a1195 (by decide +kernel)
  have h := advance (base := 2631) (i := 261) hp h 0xa90680affa6e2b66d1b288fdabd7e854c3ad068b4c4374424480e713169f69b0f0a5c3289505283b22382332341d31f68bc9242243654e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 262) hp h 0xaff8669f05fb6d18e43140cb54ca9b08fa353ad14e9716d8b4da3896677769f51244243b43845c121ade6765891b53868ed3b5422821aa6 (by decide +kernel)
  have h := advance (base := 2631) (i := 263) hp h 0xace1215931b59cc8ed422aa68212a38d328da389a1 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section264 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 264, Sat v (unpack (saved i))) :
    ∀ i < 288, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 264) hp h 0x43b003438a8f7988cd2a16c02b68e3121465a5bade676a352624435b46858fd11e1bd13bae326c1f455924fb4f589a5045c01045714ea4d2c9abc4ee2906731a89457409d9197a399a3 (by decide +kernel)
  have h := advance (base := 2631) (i := 265) hp h 0x8e32b7281b50ac6512ae11d378977c22fb089d9a399a3 (by decide +kernel)
  have h := advance (base := 2631) (i := 266) hp h 0x8669f02b68e4affa6e6c4a9b7e831626c443a353ad0f68fdb5162f541131a5cae143852e0815232540bf2385e75ed67967777c22180e945941a81230a39a38987a3bb0f9dc8e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 267) hp h 0xa66af2affa6eabd655277437b209f05130682c932823829024a22462f8ed4e84e742236aaa6aabb1cb1f8f28f43253b7a393613b0235a3b9262343701f81d766d0f02294486b553a (by decide +kernel)
  have h := advance (base := 2631) (i := 268) hp h 0x8bc437affa6eb20a7027732826cb53528a5cade1313864426ae6b008b36536aa543e0ad15ce5cd9cb6743b83013b52a3a39a38a28a3b33d9dc6a3959285b0f987 (by decide +kernel)
  have h := advance (base := 2631) (i := 269) hp h 0xa5cade676b0aae71313868e344208ba54ad15ce4706733b84649d9a397899a3 (by decide +kernel)
  have h := advance (base := 2631) (i := 270) hp h 0x7e895495688bb209f0af2a9aa9b3ad2b66d1a358fdb4aae2ad2abd0f60e90a8b4ea702c9b52439b54b5552823823325424a1d34f48ed0e7631422442aa6aabb1cb1f8f32c68f4a3828d3b7a399a12a49cc2ec293a589a8a2e6f2090 (by decide +kernel)
  have h := advance (base := 2631) (i := 271) hp h 0x6808e52b68e47acabd24aa9da9b8edb17a354226858fdaa61e3254b1c4f48f39cb7c6a382c5902258aab3834f59d2a3ba39b1f8f4 (by decide +kernel)
  have h := advance (base := 2631) (i := 272) hp h 0x2382b68e42b78e2612adc643b57a9baf60f7080a3551ea578fd7da1caad660b60c3868738743b52343b89d7a381eea39924911b46b0f9dc8e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 273) hp h 0xaf2b5699c9f08e52b68e46d18e2b31af6aecad7a7da9b44da353ad8fdb30386435b58a6952db57220521add658af532d30555d5b77d66f90b03b53969d708ba383d09244487e3161176 (by decide +kernel)
  have h := advance (base := 2631) (i := 274) hp h 0xadd65551f658b0baf5b3151132d9d0adc305b2855d93a7717d6aea6f93b5385396a387a27df3d03bb87f8663a71457d83b8a397e31761619249cc9d79fa75a8e2a2eaceae7af2a1259363f2cf1bd2a412154543b444 (by decide +kernel)
  have h := advance (base := 2631) (i := 275) hp h 0xaf2b5699c9f08e52b68e46d18e3b31af6aeca7da9b1cc44da353ad8fdb30386435b5954c4480f0b5a52151e2207da2541e452d680abd24a4f48ed9cc422aa69433b5a3835692421e1f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 276) hp h 0x30570332d44c565 (by decide +kernel)
  have h := advance (base := 2631) (i := 277) hp h 0x94370050a940aa6ac8a4f35842245201019d83d5891b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 278) hp h 0xa62ac8a38356a660ec44f21e1ca5191941f61bd9249cc9d7593873010ac4a4f (by decide +kernel)
  have h := advance (base := 2631) (i := 279) hp h 0x201220a66af24361ca2b68e48e2a9ba358fd38625452eae25d3b5d3b5a3835621eb5eaeb44c4bf8730940599d70a90209244681f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 280) hp h 0x64fa66af2acf1ca8e52b68e48e38e2a9ba358fd386b5f0fc46d44fab1ac8094aeb7007020a98733b53b84683969d79d9a38a393d09249261f61f85d123d709207 (by decide +kernel)
  have h := advance (base := 2631) (i := 281) hp h 0xaf299c9f08666d18e42b6a9ba358fdb56b31affaf6aec130b5bb5c699b60add51faf54df43b87606a1219df0108ed5891b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 282) hp h 0xadd662b31affaf67d64df38651f3b506a43b43480901012162b63e1bd7712ce593ae32742cb17828bac813444f (by decide +kernel)
  have h := advance (base := 2631) (i := 283) hp h 0xaeeae362d44128c54e2ce (by decide +kernel)
  have h := advance (base := 2631) (i := 284) hp h 0xb31aff91f99cb618667ac9d0ae7b28350b6243664f514b63afe4fb6997d307153b9df01044658915f0ee1b51f583d254ae252e (by decide +kernel)
  have h := advance (base := 2631) (i := 285) hp h 0x15f0ee1bd1f25932219cc9a1 (by decide +kernel)
  have h := advance (base := 2631) (i := 286) hp h 0x514523635b65446ac7ae67929d73969a13d02216cc1de (by decide +kernel)
  have h := advance (base := 2631) (i := 287) hp h 0xa7891fb61866b647e895495788b70fa67656a6ea617d616d457ac9a503865893b5a382e326cb6643b434121adc63e1b5af12ce9602a09df (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section288 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 288, Sat v (unpack (saved i))) :
    ∀ i < 312, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 288) hp h 0x314956971a9ba35 (by decide +kernel)
  have h := advance (base := 2631) (i := 289) hp h 0xa3812126511f1bc1b2a0ea069d739c5983af1c2a35a00 (by decide +kernel)
  have h := advance (base := 2631) (i := 290) hp h 0xb2c3b5af5874873a3e3959fba003919f47db883 (by decide +kernel)
  have h := advance (base := 2631) (i := 291) hp h 0x43443b436866b67addb68af54df7d67d4affaf606a62b010771589595873874a64460b6ab69 (by decide +kernel)
  have h := advance (base := 2631) (i := 292) hp h 0x2b72b5157553541279a72ae7a75af2ac71cd4446e4a009f49a5a35291a9c2d040f7f56e29fe3d6a403c5a08b2ea123893302cf30a69a26d9442a46bf3af3ab39f991875191aeb44fac8 (by decide +kernel)
  have h := advance (base := 2631) (i := 293) hp h 0xaeeae3a38a78b67b2099cb61b6b441a7e7b57b33567ac514ac7a74ae764162e62dae654f28b28c2cb2bba0ea062ec2d95557bcb6c7b8a9a9d73fb97f873792aa9aeb635a39944ab72a44c42cf189a120f1a2e7c8 (by decide +kernel)
  have h := advance (base := 2631) (i := 294) hp h 0xa38b6b91fb672e33d7b68affaf651f64fb6dafe8774fb6997d37d07d107153b9df01044676159515e15fa641bc1b2460a0ea069d739c5983af1c2a35a00 (by decide +kernel)
  have h := advance (base := 2631) (i := 295) hp h 0xafe87987e7d03b57e03959f4a00 (by decide +kernel)
  have h := advance (base := 2631) (i := 296) hp h 0x3953b5943700aa6ac84225717bf19415b (by decide +kernel)
  have h := advance (base := 2631) (i := 297) hp h 0xb0c2d7ac7a67b02554ae67e84b9aff4b3699b70873792aeb635ac88d3571943194aa615b4227bf (by decide +kernel)
  have h := advance (base := 2631) (i := 298) hp h 0xb2099cb617b3a74b6eaa3b2ca3eb249fb936b67b6bac6514ae1641817391b68af651f64fb6faeeae362d4418b028cac76c6b71a009f4a357a38cd635 (by decide +kernel)
  have h := advance (base := 2631) (i := 299) hp h 0xb249fba0075c9e28c881b3a5a6542b6c4109a934434389dd53b5146a262a8a178c33b6ad (by decide +kernel)
  have h := advance (base := 2631) (i := 300) hp h 0x6a269a6995691859548e289b77e8a030baecaf233f62a40f44da00514a3543893b10981cb26a403c5a1230a330 (by decide +kernel)
  have h := advance (base := 2631) (i := 301) hp h 0x9f49a5b72a3591f9f0b6187db06a9ca9b93b30570395644caffaf6aec566b73a3e3fb3d5a0634456cb7453b6a444344677c6c415f62b8cf18e434a9f51f42265c801 (by decide +kernel)
  have h := advance (base := 2631) (i := 302) hp h 0x75aa64460598 (by decide +kernel)
  have h := advance (base := 2631) (i := 303) hp h 0x9099d73fba25a5eac7ae46c497fa9a87d3056baa9caa96d153a9ccb14365af1a358d6a39a7333badc301552987158b0f4cface5931bd971314322180affaf6a7e6a0330a12a2e73980f18710256951f44d434 (by decide +kernel)
  have h := advance (base := 2631) (i := 304) hp h 0x1cd5e4b248c8aeca7d6ffa7e44c77c56562b43451f65c801422aa68d5941300a3832ba0e (by decide +kernel)
  have h := advance (base := 2631) (i := 305) hp h 0xacea65a64ab991f99c9f0b75b61441446443005b7214416f460a006ac15fa5fae448247d30544c1b533f56b6a318e1c259ab76b77b78aff7e83149600f89719df4223865f4aa6af18d5adc3b5434a382e3b66 (by decide +kernel)
  have h := advance (base := 2631) (i := 306) hp h 0x443446b7291f9f0b75b61a5fae46c4703305b28a008cc44c33f93756bb7975a1b058917a76d0107e8314386a4e0640f85024d63b5adca382e34340ee5255231f22219a19cc3fb96baa9a2e2e6a399a81f3227 (by decide +kernel)
  have h := advance (base := 2631) (i := 307) hp h 0x51fb7ab2091f9f0b75b61af6ac75597b37ac31495495714eae797145c54e2cea712a83866c13b5a382e3b66 (by decide +kernel)
  have h := advance (base := 2631) (i := 308) hp h 0x7e8affa7d53ba7e6a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 309) hp h 0x434b7ab729f0b75b61ac787d305a007acae662a33fae777d54e08cb7ca710afaf65bd3149549712ce3862a86c16c26353b53b8792794a38a399d7a0e9cba3b9dc959b0f987a8165cb7b (by decide +kernel)
  have h := advance (base := 2631) (i := 310) hp h 0x314956960a9b9dfa352a09712ce (by decide +kernel)
  have h := advance (base := 2631) (i := 311) hp h 0xb617ac9f0ae7b75b28a00866b7270330544c33f56bb7aac708a54eae6589a65b7d51443843b10926211e12118e1b5b7eaffaf6a7d27a53bb7ca7e13b8a54c48bc422198aa64ca821365941300a3832ba0e (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section312 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 312, Sat v (unpack (saved i))) :
    ∀ i < 336, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 312) hp h 0x414b209f09df42298b2b67e87ef79d2a8b7fb0f39aa9fae7a73affa7eaf12d029d44484e2cb552247a0eae22ec43951362b77c6a653a87d93d8cd8c9a35a002d76e11553fbaa9944a392a42cfa12a2e6f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 313) hp h 0x422b209f07e87ef79d2a8b617acb7f2ceaa6affa7eae744498bb80a388d394387d53a6a677c62b513439ae2834243a9b849a35 (by decide +kernel)
  have h := advance (base := 2631) (i := 314) hp h 0x9f0b617acb7f30587dae744453a6a36b233f9a5a00 (by decide +kernel)
  have h := advance (base := 2631) (i := 315) hp h 0xa38a3e9a9b619f0514aa38d3b249fb2a872433b787b827d6936add8cd524a3522aa001f02d7643 (by decide +kernel)
  have h := advance (base := 2631) (i := 316) hp h 0x7d47d955d7d664faf58dab0e6c08cd2a22a812b6f98d32a32b9a352b80e5a38ae7a73af2a00b7f63e4442d72cb5526e1a0e9d7 (by decide +kernel)
  have h := advance (base := 2631) (i := 317) hp h 0x7e8b617ac99c9f0b7faffaeca7dae7a7379d2a86c444da7e4442c156955254783d7296eaae228743951362bb838df3b22a32bba062d96441f0220521add6e7b8487d30553a3446a4 (by decide +kernel)
  have h := advance (base := 2631) (i := 318) hp h 0xb85b81 (by decide +kernel)
  have h := advance (base := 2631) (i := 319) hp h 0x2b69f0b7fae72a82ceb8615145eace75c1b0a9b76da35 (by decide +kernel)
  have h := advance (base := 2631) (i := 320) hp h 0x7b7073a1486906d (by decide +kernel)
  have h := advance (base := 2631) (i := 321) hp h 0x414b0f24784e (by decide +kernel)
  have h := advance (base := 2631) (i := 322) hp h 0x7e8b619f0b7fb31aff7ac2a8ab0ac12c1acd79db8763e7b47b55139cc9d043d439ae283d9df4221a3aa61254f9b882d0b89a388d394387d30562a32d778 (by decide +kernel)
  have h := advance (base := 2631) (i := 323) hp h 0xa00b61b7fb023952d77ac3b5ae77998d0444adcb2b552511a426e377daeeb2e33d8798d6301 (by decide +kernel)
  have h := advance (base := 2631) (i := 324) hp h 0xb20b61b8a7e87efb7fa38a3e7acaeca7eb249fbae72c144d5698c84445456bb6be6ba3919df72983d287ae2439b8ba359f493b6cb55d79e708adc87e511aee (by decide +kernel)
  have h := advance (base := 2631) (i := 325) hp h 0xa359f493b70855d (by decide +kernel)
  have h := advance (base := 2631) (i := 326) hp h 0xa38a3e91f99cb61b7f9f0b8a7e8b07b249fb7acaec8c8ae744d4445695456bb6be6ba3919df729b8c2e428c55853eae387eb8da003953b5799879adc7da3050ee32033f1f583d21aae265d43951e (by decide +kernel)
  have h := advance (base := 2631) (i := 327) hp h 0x87d305ac76c4aedb2c33f53a8d271f6a33009d777ca0e77832b (by decide +kernel)
  have h := advance (base := 2631) (i := 328) hp h 0x434080511513516b2cab0680aee1f5acda6b7471db2a72e31f2249a03a0675e959a048c539b39caceaeca7d79288445d45e44da7e113115569253258723a0ea153449d73059fa87755d9f13af70a705a353cd8823ca (by decide +kernel)
  have h := advance (base := 2631) (i := 329) hp h 0xb20b7f91f9f0b61b8eb8a7e87ef7ac869a0eb31affaeca7eae79cb44d4445695456ba6bbb8f39555d5e077187b0c062b3b8a39a3b9dcb9043d439122ae21768358843963d0 (by decide +kernel)
  have h := advance (base := 2631) (i := 330) hp h 0xb8eb8ab7f99cb61b2ca0e7ac356ae74445456be9dfb91aeeae353e28c28b2c12cb83d63eae2511439 (by decide +kernel)
  have h := advance (base := 2631) (i := 331) hp h 0xb20b7f99c91f9f0b61b8eb8a7e87ef7b37acaffaeca7ea74ae744d4445695525456ba394395b8f55db929d79fa75a8326e1aceae22d745e43928c11553eae387b7718823b862b7052e6a395169f11f3a12257 (by decide +kernel)
  have h := advance (base := 2631) (i := 332) hp h 0xb8a7e8b7f91f9f0b61aeca7dab07ac44da7eae75694445456ba6bb6be9df729b8eb93a00834a35ae243942b9d83d5a0639c3af8ce5807978caa9e142adcb27b260ee511401a401f5aee3d621a877a087da30534651e65f (by decide +kernel)
  have h := advance (base := 2631) (i := 333) hp h 0x927a35af1ae6ab0b06a9badcacd75c956834745a65aecae28c114444d4393d59fb569518511a064251faaee8c5afe2f86fa7d155d51e93765e8cf21aa9f729422 (by decide +kernel)
  have h := advance (base := 2631) (i := 334) hp h 0x516511a92513a900931f5aee798716224afea7e7d06f92f656951e55d66765d66830521a36a365729a41a0e422a38aa69418d5 (by decide +kernel)
  have h := advance (base := 2631) (i := 335) hp h 0x9ccaf1ad49a5a90ab0a66adca55acd7b40931a174471771697f3fba7eaa9569a394c5b9643911484984632d2ce3fd305aad4bf99c6f928cafe62daee (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section336 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 336, Sat v (unpack (saved i))) :
    ∀ i < 360, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 336) hp h 0xad4ab229c28b47dad3afe6f955d30031aa068c5 (by decide +kernel)
  have h := advance (base := 2631) (i := 337) hp h 0xb2cb947e8b8ab7f99c91f9f03568d2af1b31affaeca7dab0adc44da7eacd569b95a008c4744b981a21c1186740b97869a0e1221bc43d76d511aee778afe32d6f930555d (by decide +kernel)
  have h := advance (base := 2631) (i := 338) hp h 0xafe53a930545b07b2c7d06f92f6a9b6ba56992a9f744c55f55d6a3189a35af130e94177cadc8d5778aa632d42284972911443951e51a65d1fd21a (by decide +kernel)
  have h := advance (base := 2631) (i := 339) hp h 0x7e8b7f99cb61b31affaecab07ac44dacdae7444b8ab94af1adcb99a38a3e9fb8c11a1745a9ba35b9aaee49d51162dab643928cae111429f84981a3864223b5aa68d5 (by decide +kernel)
  have h := advance (base := 2631) (i := 340) hp h 0xaf1ae6ad4b9bb7f91f9f0adca5fae4a55af6ab06c40f831495670facd437a9b093516080a354511f5680971abd24a3869609df422aa62548d53b5a3841439a1a21959a19cc4f4 (by decide +kernel)
  have h := advance (base := 2631) (i := 341) hp h 0xa5f6ba0f89d73961004379a12211951f214a516adc3d07a5 (by decide +kernel)
  have h := advance (base := 2631) (i := 342) hp h 0x9f0a9b2a8a353ad2d72ce29079815863e813513102437 (by decide +kernel)
  have h := advance (base := 2631) (i := 343) hp h 0x22424a680a5b080528a552025f6941b36a389a1 (by decide +kernel)
  have h := advance (base := 2631) (i := 344) hp h 0xb9bb20b7fb619f0a67af61cd7b37ac314955954956957a74ae7a9b44412fa3555213a97191fb9cb9e545a5fae46ba6be0f83869d73939df437100960b9f238528ab61f54a1adc7993b13b57c5a38b9d (by decide +kernel)
  have h := advance (base := 2631) (i := 345) hp h 0x224b209f0b0c238252ba0b9b52852d451af67f3ade68031661295470f386ad2091a61093ace55da54ad14705cd5ce6736740219413b89d7058a38a3996c4c59cb569a3ba819dc98775eb0f (by decide +kernel)
  have h := advance (base := 2631) (i := 346) hp h 0x2d015045680476ad2 (by decide +kernel)
  have h := advance (base := 2631) (i := 347) hp h 0xba0b61b9b9f0b7f4517aca67af6a73ad551e31495670f17fa9b093a353ada550aa76d5af740ba120e4a9ba24822a87982d749f643 (by decide +kernel)
  have h := advance (base := 2631) (i := 348) hp h 0xb209f0b7fab0acdba0451b617acae7444b9baf61cb95670f612a9b563091a35328aceba343743d0f80ffa5f8135452a82c12907617889df422365aa6b1c966a3841486939a1221a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 349) hp h 0xf8666656a67af6215b09aada5f96951e65cb2153320a5bd4e4aae0af06908c4435485470112b02ae5919f99f7b2eb2cb1db1a3251ba1b936111c11b859858b11b0f83c837421410a3d (by decide +kernel)
  have h := advance (base := 2631) (i := 350) hp h 0xaf67acba420e70f316954955ae7b09afaaadaac2153fd4019608468118482c1ba510052365d5322125bc4b11db49f63e2cb2cd2a32a446e4650aa09356b4511854381090ef81f8222e4b2e7c5a42b2b (by decide +kernel)
  have h := advance (base := 2631) (i := 351) hp h 0x30e31030582467a4ef826b279f79f9b09ac6aae81cb2cb2e2a27982fe7d581f82227b06151e93f3002a43014d432b2cd36177c848a0da0c411a378a09a4a1081220e65531731a9ffa0633d7fe65d (by decide +kernel)
  have h := advance (base := 2631) (i := 352) hp h 0x43801043eba48da589a6516f10944c23783031136bba733f36556b18e12986eb2ca0e81f32b300 (by decide +kernel)
  have h := advance (base := 2631) (i := 353) hp h 0x300b0977c6a333c9fc75a367a6535e138785 (by decide +kernel)
  have h := advance (base := 2631) (i := 354) hp h 0x9fc75a367a6535e138785 (by decide +kernel)
  have h := advance (base := 2631) (i := 355) hp h 0xefadca6558975d75c75a58e0a0591590a9d0ac0795a64dd55814d6d96d1a74a755af6432d52d72a32a864a4dc2a193c26d5a062baff70f17d9699659689f09ea91ea43 (by decide +kernel)
  have h := advance (base := 2631) (i := 356) hp h 0xadd66766a668523ba6ba47ac9a57e86580f7b09aac8daae7a75a00affaec6807d9a6b26d1db51363e62b77c7737745a04d38a546606446a775ba844d44453a6a333f30e3109f79f9b2cb1aba9baa97f97ea0ea3b9ea766bab7c62e26f02cd08e0b180935573133d75b9fface36b59435e3741bc4c957a13e4cb78d (by decide +kernel)
  have h := advance (base := 2631) (i := 357) hp h 0x9fca0fa25ab7a9a4324199e1ba46ffb094c47257fe97f65d64f9d77d0933748 (by decide +kernel)
  have h := advance (base := 2631) (i := 358) hp h 0x1f02259a5a007b9 (by decide +kernel)
  have h := advance (base := 2631) (i := 359) hp h 0xa38940077a73af2ba42a3552bacaadaac8da2bb2cb6ea0e607aa0655d543949aaea0ebad3fd9fa6e1bae6442d92912979a59abb28b2e93a9448c92a4a2f2d8a04 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section360 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 360, Sat v (unpack (saved i))) :
    ∀ i < 384, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 360) hp h 0x63b63ebac0ea514ba4ae7a730e668043651e524aac0e7a6bab0444203acd5525406ea1d5bafb2ca3e9a9b2429522a9361f08cd643a352d7a00 (by decide +kernel)
  have h := advance (base := 2631) (i := 361) hp h 0xa389f79a9affba4af92ae295aac6376301dbaeea6b83d68024432030e69b5e253b0c0547080144533118 (by decide +kernel)
  have h := advance (base := 2631) (i := 362) hp h 0x6b4294affaf6aeca7dae22a853b0f7a7e6654ff0710454b15321181441384435485468b38afab044d43d2b02acb2f8085855691229f99f41a61928569ea4c9b0ca3b4c583297e (by decide +kernel)
  have h := advance (base := 2631) (i := 363) hp h 0x53bae2a932954435489a92b09f9a3b9dc9ea837842b0f52d85843a11b13e (by decide +kernel)
  have h := advance (base := 2631) (i := 364) hp h 0xae2aee77699c12daac83d320bb36ab53a69c78244431072a44c9f9096a3b0b99ea842 (by decide +kernel)
  have h := advance (base := 2631) (i := 365) hp h 0x79879a1dbaffaeeba4b2ca6bafab1a2436802445d3832835a9a90990f9e086984b32e35e374bb2bb41441185334b10800450c002d47a (by decide +kernel)
  have h := advance (base := 2631) (i := 366) hp h 0xae2631ba42b7a79314aeeb2c2432445d3832835afaad5af6bb512db1a9092d590f0f749f6388452a384b4b12b09cb32e1189f9a3b35e9ea6658428080b97328af09613844c53a444 (by decide +kernel)
  have h := advance (base := 2631) (i := 367) hp h 0x631ba42b7314b2cad5af6bb56382b09f9bb6680439a6b4431d053bb7c8af6b177d78a7886ab35e36736b9fc9ff2d597e33d2a3a3b3559ea (by decide +kernel)
  have h := advance (base := 2631) (i := 368) hp h 0x6804392d751f5127e8b2fb09aaca6b443bb165caff1db1d053bb7c8016388af6b16b36b477d2b07883603439f99faa3ba062d52492a321e9ea66535535e33d9ff36b78a (by decide +kernel)
  have h := advance (base := 2631) (i := 369) hp h 0xaeea79314ba49a52d7affafabb1b2cb1abb549f5136381caab64a62b00f40e89f9bb7bb8ae22432445d38328358494b19092d590f1183e02a384b9cb32ea3b35e9ea6658088427328af0b909613844c53a444 (by decide +kernel)
  have h := advance (base := 2631) (i := 370) hp h 0xba4ae7a75ad57e88daaff2d72b527abb1b2cbb963262a51129726dac69ab94093a67ab2e2a38c99442d52359fa832a2eae2a1252f257 (by decide +kernel)
  have h := advance (base := 2631) (i := 371) hp h 0x680a6b1db49f513ab64390e8443 (by decide +kernel)
  have h := advance (base := 2631) (i := 372) hp h 0x532511080aee0c047a02d0454b1 (by decide +kernel)
  have h := advance (base := 2631) (i := 373) hp h 0x1586e36e16e54ba554a75ad5b31affaeca7dba40f1a9bbbba7eafaaadaac8da1eca35ae20f5114bbc65c3fd40121353383d8468488131182c19cc9cb9cf1444434b6548ab044d43d2ae2b05855769f79f9b2c869a3b86a1221241a69409ea26d1c74b259f1384618ab190 (by decide +kernel)
  have h := advance (base := 2631) (i := 374) hp h 0x940b1ab0c26d12c69c4d353a77d31633f340af631035e1cc9f96657aca3bae79ea44484280844c7326a90961d00b9a6b5d3 (by decide +kernel)
  have h := advance (base := 2631) (i := 375) hp h 0xa38a9bb0cb03aadaac2b64da8a5af227533eaf6669bb0bbabbdbbe2a32bb2cba06a0c4107bc6e8 (by decide +kernel)
  have h := advance (base := 2631) (i := 376) hp h 0xb2c63da9ab0aa9b314657b03aadaac7ac6413fd8a5ae77bf33e2d6bba64bbbd55215b444bbf97e9e077d62a8787ca2e92a4702944ac8b2e4549ab19f (by decide +kernel)
  have h := advance (base := 2631) (i := 377) hp h 0xb28813a00bb07acba4ba6ae7a75a73aac7e8641aff7bfbacbba7bb4db7b8bbd55215b54e444b7c53b27abc0a389a99f78d319d452ac870026d69b62a30e77d33f (by decide +kernel)
  have h := advance (base := 2631) (i := 378) hp h 0xb248109366ad26d78c62a (by decide +kernel)
  have h := advance (base := 2631) (i := 379) hp h 0xba47acb03aaca75ba67e8b31affbc19f4a359a59d0405a9c8cd3d7835625ae2a6ba5a1dbbb0636513641bbb2ac439b7c53b4eabc2a3e3fbb2c3d5a062d95557bf15b1991ab450458ac809a6fe7507d787a4e062a30b77e344 (by decide +kernel)
  have h := advance (base := 2631) (i := 380) hp h 0xac651967a1f6234 (by decide +kernel)
  have h := advance (base := 2631) (i := 381) hp h 0x9407d9addbc4436ab04485851611a6 (by decide +kernel)
  have h := advance (base := 2631) (i := 382) hp h 0x926a3bb1a9ea8f263c0cb5190821f8692264 (by decide +kernel)
  have h := advance (base := 2631) (i := 383) hp h 0x51f700bc69f93105606530942030a91eb5b0 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section384 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 384, Sat v (unpack (saved i))) :
    ∀ i < 408, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 384) hp h 0xa9381f940b1a30516fa66af21cc90c1097eea949f0b0ba7e9df8e52b677c8a59edbc751343864344d1eb56e56020331051e9f96580fda3b8099dc9ea7313558e733db0f4c54184c940b35e8ff32e (by decide +kernel)
  have h := advance (base := 2631) (i := 385) hp h 0xbc57d730032b6584a5ab64a267a1f6234 (by decide +kernel)
  have h := advance (base := 2631) (i := 386) hp h 0xb2c554154924bc8bc964162a5b087a0a960da57 (by decide +kernel)
  have h := advance (base := 2631) (i := 387) hp h 0xac651967a2351f8 (by decide +kernel)
  have h := advance (base := 2631) (i := 388) hp h 0x9477007d960d93eaf2aaca62adda57b2b8ed0eca42b2e944926bcb52408022a68024a (by decide +kernel)
  have h := advance (base := 2631) (i := 389) hp h 0x88b53baf28e28e38e42b6ba42b7b31af6aeca9bb03aadaac8da5541cc3fd4018ed1548f98fba8d3209cc9cb9cf5fbbcaa389a99f73b530e69bbcc16f87855f81d44d0941090a94385b051f1eb651203 (by decide +kernel)
  have h := advance (base := 2631) (i := 390) hp h 0x7643e43843620eae7a5e63b129a5ba5cade66a6891131319d012e541b28182290b169792c26851b51e3697a389f72e42ae7c5149b2b459a42a50589594b0b9cfa28 (by decide +kernel)
  have h := advance (base := 2631) (i := 391) hp h 0xa6eac7b09aac12d44c56bbce52365c8015bd18e0af1aca51459 (by decide +kernel)
  have h := advance (base := 2631) (i := 392) hp h 0x86e9f7a67b09aaca6ebcf4421316a2a5c8a577d62a43551e52a65d23e21a (by decide +kernel)
  have h := advance (base := 2631) (i := 393) hp h 0x442448b2fb09aacb2ca6e13169f6a2b1a699a5c89e8a577d7ee96594867a33e78b62aa678b80f043551e52b65d21a23f9f9b2eb1d325361a3b9ea2341f62189228a0411aaeb21969 (by decide +kernel)
  have h := advance (base := 2631) (i := 394) hp h 0x69f131b2fb09aaca6eb2ca78a62a5c6a2b1a94844c67a43889b2818a577d5e77ee96556b52eb0a8b818e1cb62a0bfae2519a515d358545ab391adb219f9aaeb2eb1d325361a3b9ea2341a61f618c9228a0411 (by decide +kernel)
  have h := advance (base := 2631) (i := 395) hp h 0xb2cb09b03554b1abd1154bd253d54177c28d2a32c681f63c109512438 (by decide +kernel)
  have h := advance (base := 2631) (i := 396) hp h 0xac7ba4bc3ae6aadaacaf2bcd8c78e22b76d1affa8b3fd7e83169d620e811bd3bd0 (by decide +kernel)
  have h := advance (base := 2631) (i := 397) hp h 0xa38a3e9f77b2a66af2aa48f3b242b78e3400b19b14b2ba42b2eb1d1ba86a12443d5136431f023e52a472a5b0215d7685 (by decide +kernel)
  have h := advance (base := 2631) (i := 398) hp h 0x88b316a6e6a353a (by decide +kernel)
  have h := advance (base := 2631) (i := 399) hp h 0x552b20b217b2a66af214cb2faadaacaae5136d12b62b78e25896ea3fe64362fa5e08b4ba1553fd5918fa1eb77c443a540506f4203bd6bd551eaffaf6b2c65813006ab1a32b53a4e18f23008879ea9f9b46 (by decide +kernel)
  have h := advance (base := 2631) (i := 400) hp h 0xba4b09b03aadaac8daa94a8b9d6bc3af26d12b78e28e5a5ea9a3fdbd454c44355208908b8f56ea155a54a57b216f460daae40b5514ba5918142d4292050bd743a43943dae2bd5b2cb1a1b911b122858b0f8374108693fbaa9a39b46a2e40ea3db114218ec (by decide +kernel)
  have h := advance (base := 2631) (i := 401) hp h 0x2fe8786ff7d5305adc62a51e6546536518d96c35f82a68db2a777977877631030eb09ac7ab28e0aae3179f99f765c0073119ffb2eb2c4bd3678d68d230193f30033d33036132ba1284691b24315eae243944c56b18c7fd411a0d (by decide +kernel)
  have h := advance (base := 2631) (i := 402) hp h 0xa9479c8d96c387c8db0779dfa66aefaadae4aeeae3aae62d441ab043a43958511aae211483d8469cb9cc854b0a7ac2c16326302979abb2ea3b8d69d21a811c859b1183c421a134108372bb28b99774f8d2b2c9a9295 (by decide +kernel)
  have h := advance (base := 2631) (i := 403) hp h 0x64f545ac6514b03aadaacae45526e66e36e11584013fdbda3bb8253873966796777d0afeaeeae362d441439ae211483da8d3b8a397b68469cb2cba3b28b9973b1384848 (by decide +kernel)
  have h := advance (base := 2631) (i := 404) hp h 0x523077ba4bd8078635b09b03afaaadaac5455afa6665c552a5f7ba7bb8016ea6e36e10f8a9b2d6401a9a7e88cc64baff1581ec533118bdb16f8787d594853a62a6542a68db2a74b36a07788e0aae4bd31140b34032e84b11443944944b44c56b18e16716892a92cb2cb2e8d28d630093f30131a330a06a12343a2e91b66e80f15ebd918c3707fd815411 (by decide +kernel)
  have h := advance (base := 2631) (i := 405) hp h 0x7d56ffba451eb09aac94879c5f82a68dbadca558e0aae51143445156909356172970f311aff34036777865d21a51a1fd92ab2c8d230032b31aa0fa064197fe725 (by decide +kernel)
  have h := advance (base := 2631) (i := 406) hp h 0x79c87cadcaee511 (by decide +kernel)
  have h := advance (base := 2631) (i := 407) hp h 0xba4bd8b03afaaad5455521556e5a9b8cc156bdc5326e66e13fd11910173cbddbde3bb3966baaf1adc511434aee451afe55d6f9 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section408 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 408, Sat v (unpack (saved i))) :
    ∀ i < 432, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 408) hp h 0x3966baaf1adc511434aeeafe7d06f951e55d100451 (by decide +kernel)
  have h := advance (base := 2631) (i := 409) hp h 0xadc798ba4985bde511516434afa3bbaee451532afe87987b55d68c9316fb3933923b1880705b8d3c2a009fc39525d97e3b81f2a3991ba3b (by decide +kernel)
  have h := advance (base := 2631) (i := 410) hp h 0x9ffbdfba4bd8bdeafa5453ba3bb5326cfbe0957a02affb278ca68c21525e539101be1af16391df79b7996ba6bc62b2253933927719a53b17a0ae3a006c753e3953c23b89fca392d597e28ba3b997 (by decide +kernel)
  have h := advance (base := 2631) (i := 411) hp h 0x1df7a22253949a5a00 (by decide +kernel)
  have h := advance (base := 2631) (i := 412) hp h 0xba4bd8aad545bde3bb3ba7536cfbe24013c79fe3d6a40a088255286c9be067e204add7de436ab0acd580746be3adc511aeeafe8827d239439fa003afa35 (by decide +kernel)
  have h := advance (base := 2631) (i := 413) hp h 0xbd8ba4b09be494879c5f82a6adca558e0434080680a6b20351e66710045156966a9a5b28a008cc6ff55f5613113679fcbdd72233f33c30e3009f78d2b2c (by decide +kernel)
  have h := advance (base := 2631) (i := 414) hp h 0x9ffa7c33d2f63019d98d6b26b2e8ca9f993b310a3533fa00 (by decide +kernel)
  have h := advance (base := 2631) (i := 415) hp h 0xa9bb0c7fa33f316a7c8cc305aec2f67d593779c8d944d5669daadcb2f4349fe520a40651b2e30e8d69f7301b2c3308d2a12300a2e33c9fa (by decide +kernel)
  have h := advance (base := 2631) (i := 416) hp h 0xa7c16f203a7f2f6bd8ba444c65065caac801653be69da9fe3d6a40a08be7a009f492730b16434618e56d (by decide +kernel)
  have h := advance (base := 2631) (i := 417) hp h 0x9da3c7afe9fe7d2a403d6a0839f3afa35a003948827de (by decide +kernel)
  have h := advance (base := 2631) (i := 418) hp h 0x75d835be5523ba4a65a64ae2a6bb0943965c460441447446ae3afe9317fc59abe887987b87c64f8773bb7d2be99ff3933b13928807dc7e03c29f49fca0097e1c139515e3b891ba39a3b (by decide +kernel)
  have h := advance (base := 2631) (i := 419) hp h 0x53a4412b790fa9dba4afbab0439a758ceaadae226d8322433fd84b3873bb5851a5bda (by decide +kernel)
  have h := advance (base := 2631) (i := 420) hp h 0xbeb545ac6077a9dba4ae3a5f0e88ceb09aadaac94862a0f87d56ff65c4055f87e8801a00ab2aff33e00777866990f8dbaae2a76543114bd34032e2827f94017f89098108b484b243ae243944c44b44956b18e16716892a92cb2ca3b8d230093f31a91ba0615e34318c66e7fd411815370bd9 (by decide +kernel)
  have h := advance (base := 2631) (i := 421) hp h 0xbd8ba4beabe5523bdfbec64fbebae3afe87c7d03bb396 (by decide +kernel)
  have h := advance (base := 2631) (i := 422) hp h 0x3ba8e02a6 (by decide +kernel)
  have h := advance (base := 2631) (i := 423) hp h 0xe762f0e629266b (by decide +kernel)
  have h := advance (base := 2631) (i := 424) hp h 0x51e521436076528ac79df0e6af3444445a5cae6ae71500ed1318c31e18ed8fb8f98ffb0bbcda8d3849cb42d6c23b83b1a39a37a3b9d299790121e1e8 (by decide +kernel)
  have h := advance (base := 2631) (i := 425) hp h 0x720214ac7b0bae6bd8ba48c76c3a90768189217bf043551445c44faf21e78eda8d3b8a395968fb3843b18f99cb1bca3b192997 (by decide +kernel)
  have h := advance (base := 2631) (i := 426) hp h 0xba4bd8b09aadaacbee6cfbed7aaae66c16c36c21da6359483bb3968c38c24013fd2b1bef771afb873387af5aebabaaddab7ac84e34c4bf19858ff2b6ae7af2444514436 (by decide +kernel)
  have h := advance (base := 2631) (i := 427) hp h 0xba4bd8bee6cfbed6c16c36c24b41439483bb7aa635bf2957a0275d8e5affaf6ae7af24b3b7c44451469989f43643b889add0fd208af52258738749a5a003953943b83b57dfa3980987f8813c23c79fc9ff42d97e33da3b3559dc862a3711fa041b2 (by decide +kernel)
  have h := advance (base := 2631) (i := 428) hp h 0xadd523ba4bf3aeebd8af5511b09bee873874adc77cbed79979c79b1df87a3bb2252013969a5a0275d8e589fa00ae73953944443b83b57df43ba3980987f8813c23c79fc9ff42d97e33da3b3559dc862a3711fa041b2 (by decide +kernel)
  have h := advance (base := 2631) (i := 429) hp h 0xba4bf4aeebd88e5b09b03beeae7af277cbed89fac744497eae66c16c36c24363bb51462d6416357947923916c67a39f4a003953b8a39a3b7bb2d528b7a13c79ff3933b1997 (by decide +kernel)
  have h := advance (base := 2631) (i := 430) hp h 0x8e5bd8ba4bf4ae7af2beebedac7444ae66c36bf4363bb514635794792bf53d59fc9fb3c2a3e79fa066ca39c3943afa00a35 (by decide +kernel)
  have h := advance (base := 2631) (i := 431) hp h 0xafbba4bd8b09aadaacbeebedac7ae66c16c36c287a3bb387bf465c64fbf63967d0792aeb1da635ab7ac84c48c34018c23fdbf19858ff2b6ae7af2444514436 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section432 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 432, Sat v (unpack (saved i))) :
    ∀ i < 456, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 432) hp h 0xba4aadaacbd8bf7beebedac7ae66c16c36c29483bb753a7869944253d53b541457b7caffac9a504e26563149559605894e7523401a8d28d8b443b9703b829d384a3939d3b1a3b95c8621b211f (by decide +kernel)
  have h := advance (base := 2631) (i := 433) hp h 0x6c2545ae66c16c3ad8ba4a8e948753aadaac77169945753bacaaff7133149559579549609734013963fda8d97042d79296d3b83846359cba393b1512a3ba3743b8629d211f974181 (by decide +kernel)
  have h := advance (base := 2631) (i := 434) hp h 0x314955954957a94bf8ba4396973a9d9dfaada9240b8619604013fdaa6aae97096db2182675476867658145c43845a4595895371b56931ac1ad9f79f9ad89cf9cc9cb9a39a1a3b2232212642349ea (by decide +kernel)
  have h := advance (base := 2631) (i := 435) hp h 0x396314a82ba4a7c948bf80106a29306f9aad2f658933e44c56b21489ba6566918e3fd51f43843e10912982686eaaeb2c81f30032b31aa0fa064197fe8a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 436) hp h 0xa9a71e33c16fbf830044c56c33b66651f438434109adc81f81b79cb2c8cd9f7a3530ea0033f (by decide +kernel)
  have h := advance (base := 2631) (i := 437) hp h 0x1ab30b18e34456c (by decide +kernel)
  have h := advance (base := 2631) (i := 438) hp h 0xa9bb0c33e3941443c29d8396669443a02add51fb7c7df43889b10967d7fa81d82d65e8c930c345a33a07 (by decide +kernel)
  have h := advance (base := 2631) (i := 439) hp h 0xac7ba4bf8afe12daac44cbf98da87cbfaaffaf6aec53bbcdb7c5660925654b269a69b7ac8a5589ae7a65051bfb89f2f6bfc3d59fc6239fba5aa3ea06bfea009f4a3530bbfda9c93b3444588a009a40f74ab263c5a4030aa12330 (by decide +kernel)
  have h := advance (base := 2631) (i := 440) hp h 0xa8eba4bf8ac7b03aadaacae6bff3d939629b554387a71adeb31ac954eae143888b960954458459ae722fb133fd10a7ac22e52eae25d324c226b39b217b2aae40b8bd2811d35126417c015b1ac9f7b2cb1a2c628d2859a2987419b0f95c (by decide +kernel)
  have h := advance (base := 2631) (i := 441) hp h 0x33baad9873fdb0f9a28e9419aaeb218f563c5121d38b8 (by decide +kernel)
  have h := advance (base := 2631) (i := 442) hp h 0x8f296563c777512 (by decide +kernel)
  have h := advance (base := 2631) (i := 443) hp h 0x7ac6d12b7ac6a949f0a92a7788b316bf8b2ca5eae167a9dfb09b036f9b1a44322f96044c554b1356bc0122180e23475058145ac029eaa3b9f91ad15b18e7c08a564177c512 (by decide +kernel)
  have h := advance (base := 2631) (i := 444) hp h 0xa5cade109b2c1319cc81f5419a12a328d (by decide +kernel)
  have h := advance (base := 2631) (i := 445) hp h 0xb2cbf8ba4ac788b314612955b1ab03aadaacae66c33fd40196079229b96d970554154c04438c03ae7af22c154e514a712cb6389cf9cb2a32b09f99a3a3b2239ea2649656920d6082 (by decide +kernel)
  have h := advance (base := 2631) (i := 446) hp h 0x8a55e718e0bf1aca51459 (by decide +kernel)
  have h := advance (base := 2631) (i := 447) hp h 0x15b1b5aee552154b139137c0589c00ba46410103bb512a4d4384ef109 (by decide +kernel)
  have h := advance (base := 2631) (i := 448) hp h 0x88bba4ac7b09b03aacae6960792c0586e9f729b554c0677cc071291ac43e459512a516416375b02ae0a92c17ac (by decide +kernel)
  have h := advance (base := 2631) (i := 449) hp h 0xafec00bf8ba46f92f67d09303bbb09aad44c21456b7d94073fd65c1853e23e1c08affaf653b65851f69b32d32b43830e3001099f781fb2c (by decide +kernel)
  have h := advance (base := 2631) (i := 450) hp h 0xb31affaf6aecc00bf8ba49d1ac753bb7c3bbaacb2aa0212d6c369a69969c69b8a540544cbcda005650925667ac33e589669a6551f43810981e8c93e232d31030e9f99f7b2eb2c82281f3012a33302bba12a06a2e9fa94bbfcc092143907fe9dc8a0 (by decide +kernel)
  have h := advance (base := 2631) (i := 451) hp h 0x43843eac71096c3c0486e1291b5589010a4d4ef (by decide +kernel)
  have h := advance (base := 2631) (i := 452) hp h 0x589ac7bf8ba4affa6e89296fa5008800f45c12db03aac96045aad500d44c2b755407d5da01f52eabd45fb1324611725a2265788bd1d35126417c015b1ad9f9b2e9a3b1d1971ba (by decide +kernel)
  have h := advance (base := 2631) (i := 453) hp h 0xb1aae2a5baffa6eb2fb09aadaac5d383324483283d314bf83fd213a8c96d65c9d6437c00c093bba849d967a9cb9d1234c0c750ace1b558f11069224e0b909a45a1ad9f9a3b9a39ea223264 (by decide +kernel)
  have h := advance (base := 2631) (i := 454) hp h 0x68008152e439ac6bf8ba4affa6e0bfc00b09b03aad3149549555e73bb3fd96dc0977c67a253a849d95122349cb6416376381e22c12ae2b09f79f9b2ca3b9a3b1a9ea2239652640d6082692 (by decide +kernel)
  have h := advance (base := 2631) (i := 455) hp h 0xb2c9a1221c0d (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section456 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 456, Sat v (unpack (saved i))) :
    ∀ i < 480, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 456) hp h 0xbf8ba4afec00ac7b09b03aadaac3bb12d6c33fd93544ca8b9d6c0a88b31431661295596096d21456b2121851dbc0bc09a849d99cc9d1c0ec0c1b5c0f9f71ac459a510bf5e777c5126416372ae2c17ac2b70a95b0 (by decide +kernel)
  have h := advance (base := 2631) (i := 457) hp h 0x88b31470f316955a949f0bf8a9da6e96da619dfb09aadc0044c96040156b9701853889cb9cfc0bac667a9738619e953740baaeaa6b2176845c5891b575458145a1ad9f9a3b9a335f2232212349ea693264 (by decide +kernel)
  have h := advance (base := 2631) (i := 458) hp h 0xbf8ba4c00ac7aadaac3bb3fd4056c387ca00c1012d44cc11affaf6aecbcd53bb7c0927ac69b8a5589ae733ea6554e669bfc51f21456b43843e18e10912982686eb2c81f2a32cb2bba0fa067feaae4198a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 459) hp h 0xc00bf8ba4ac73bbaac6c3a9d405a00c123d59fc75a954a65affaf653bb7c69d8a533e66951f43810923781e8308c9311a33a0734565e7fa89b (by decide +kernel)
  have h := advance (base := 2631) (i := 460) hp h 0xb28a0081d8c9a33a0734565e7fa (by decide +kernel)
  have h := advance (base := 2631) (i := 461) hp h 0x43807a144443316109addaf67d9b7c659237830311c149f4a3530ba9c93b34481c8a0b2640f3c5a40a1230a330 (by decide +kernel)
  have h := advance (base := 2631) (i := 462) hp h 0xbf8ba4ac7aacc003bb87c6c3c1395775d8e5affaf6a65af253bb7c16f69a69b8a589f44c835a6b69dbfc3d59fc9fba3ea06c1551f51466962a33e77e1d0a003446a7a35352 (by decide +kernel)
  have h := advance (base := 2631) (i := 463) hp h 0xbf8ba4b09aadaacc164424440066996a2ae7ab29488a57ac8e48e25f833e3fdbcd224669aff131437316a5c52a23e9f7bd1 (by decide +kernel)
  have h := advance (base := 2631) (i := 464) hp h 0xb468f22c692028d99ea3735f9a4 (by decide +kernel)
  have h := advance (base := 2631) (i := 465) hp h 0x443548547aec2b02ae9f99f7b2cb1a50ec1854c6d1af263e2cb2a3a719cb9cfa3b9a39ea96556307545101319759f1c7 (by decide +kernel)
  have h := advance (base := 2631) (i := 466) hp h 0x443ba462b62c62f512b09b03aadaacaff89255296095670f9556ea2d640155b970c192872c17292b76d118556964308b54c4511f05afa5446447247023e1099f752bb2c23fb1a9f92c62859876f52ed9a319715a2bdb1140eb46 (by decide +kernel)
  have h := advance (base := 2631) (i := 467) hp h 0xbf8ba42149fcb09b03aac212a9a5521db6ea51362baff96095631470f96d2d655b6f4c1aa5eae46c01446d19cb3a518517daf22c156b0930aa5a85a92ae2b09f79f9b2ca3bb1a9ea965 (by decide +kernel)
  have h := advance (base := 2631) (i := 468) hp h 0xa949f0bf89df79c6c3aad522adcae4658434af6ab096070f9555854019709cf5f8a5508009368045151c24a1ff92cb2e8d61a89a3197 (by decide +kernel)
  have h := advance (base := 2631) (i := 469) hp h 0x9f087cc17b0953a6a377cc1b79cadc434ab05851a5c1c18044d56972218773cbdd (by decide +kernel)
  have h := advance (base := 2631) (i := 470) hp h 0x56955d6f9396722 (by decide +kernel)
  have h := advance (base := 2631) (i := 471) hp h 0x44d562434aff62b (by decide +kernel)
  have h := advance (base := 2631) (i := 472) hp h 0xa80afebf8a9aba4c17522214b09aadaac53aadd6623fd6a377c5bcc1b8c8545ae4c1d9483bba7887987b20220c52852dadf680c1ec1faec9605ba314955a8d96d4013b89cb970a39384a3b3b19d291b9573966baaf1adc5161f2210249974959410 (by decide +kernel)
  have h := advance (base := 2631) (i := 473) hp h 0xc1f44e09277162a443589948adca6579c144 (by decide +kernel)
  have h := advance (base := 2631) (i := 474) hp h 0x771774773787bf89fac1733c53a3006b26b05c49a5a0033f31030e9f99f7a3bb2c9eab1a766812a2833d3557838091380b1a650a0589 (by decide +kernel)
  have h := advance (base := 2631) (i := 475) hp h 0x6ff30055f8d230eb2c9f7 (by decide +kernel)
  have h := advance (base := 2631) (i := 476) hp h 0xa9aafec17ba4bf8aac522c2033c71e97e7f73162f672921365e4a7affaf6aec24425d2f833b0f7a6b39187ec21c2262b1d05164a3bbb1f28c8b8da0039533f33e2241ff92ca3b91bc2387c87955d3bb3b58af35533d9ff3c7706 (by decide +kernel)
  have h := advance (base := 2631) (i := 477) hp h 0x97e7f7ac6213520ae125d66623033b99d9dc7fd (by decide +kernel)
  have h := advance (base := 2631) (i := 478) hp h 0x87987b3b13b8a39a3b91b (by decide +kernel)
  have h := advance (base := 2631) (i := 479) hp h 0xc24bf8c17ba4ac6b09aadaac3fd077c2521465c07b43751f56b446449443af61850eeae41449603149551f2a8d96d9cb401970384c2694867a2348d2502b2ca4e92a0101675891b5 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section480 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 480, Sat v (unpack (saved i))) :
    ∀ i < 504, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 480) hp h 0xbf8ba4c17afaaadaac3fdc24ac6c2725d22153333b118b0921365c43751f443af6210ae40e8144960314aefa8d44996d9cb99d9d2974410959b0f987a3892a3b5502a4e0105891b5167 (by decide +kernel)
  have h := advance (base := 2631) (i := 481) hp h 0xadc62b77179c948 (by decide +kernel)
  have h := advance (base := 2631) (i := 482) hp h 0xbf8ba4c17afec28aac4434473d59fb75a954832a3ea65affaf6a7da6ba06144c29a7e43451f65c0ff80145066933ea009279f4a3516418e56c3442f830b39c6503af203877 (by decide +kernel)
  have h := advance (base := 2631) (i := 483) hp h 0x9a59279f4a3530b35255e802804661a61aeaab7b24b26add07b9d64c8a3e362a405b871cb2c667b2e8091d2b1d73171520c1d1aee0a726e1fa2115baaff62b47b43448373725176820830216f701a658d045b0c70a0 (by decide +kernel)
  have h := advance (base := 2631) (i := 484) hp h 0x72ba2ea121bf193 (by decide +kernel)
  have h := advance (base := 2631) (i := 485) hp h 0xa81ba4c28c2a26aafebf8aac75a9fb9549fa8329fcacea65a3eaffaf6aec80eae245e44d43956952271f729add0fd4a62f63d5a06344c295184a3c2bb28a008cc8ab39433e7df2245761ff92cb2e80cc2c4ca4c935e345a07a333a79377054bf (by decide +kernel)
  have h := advance (base := 2631) (i := 486) hp h 0x26aba4c17c2ac28afebf853eaac954832affaf6aeca7dae26a044da7e43956952271f7294a6c2d7234c66a465e77c21a62b4a31ff92cb2e8d672589da00a35a9c40fa1233030187c4bf3bb6fa39d (by decide +kernel)
  have h := advance (base := 2631) (i := 487) hp h 0xba4bf8aacc2ec1753ac2ac2875a9fb9549fa832a65a3eaffaeca7d80eae213844da7e6aebbb56962b72978177c78b6a433ea00a3542535234e34431aa06 (by decide +kernel)
  have h := advance (base := 2631) (i := 488) hp h 0x9477d9a7887cb2faacabaadda7eae34e34e95220ff80133eac643952c67a441450ac7ac86c36fe2338cd245a35a00 (by decide +kernel)
  have h := advance (base := 2631) (i := 489) hp h 0x44c44f450c2fbf8a0016f0ffa35add0fd72eaf57d48028743afb243a839ca3ea88a06 (by decide +kernel)
  have h := advance (base := 2631) (i := 490) hp h 0xc2fbf8a008348e4ae3a35ae2ae7a7543944426d52253eadd0fd8acaf57d48028743afb243a839ca3ea88a06 (by decide +kernel)
  have h := advance (base := 2631) (i := 491) hp h 0x8e4834c2fba4bf8a75ae2ae326da00a359f4883c32441ac7c308da6bf3afc31ac8aeb70487439139c9fb425a3e3a8a06a88 (by decide +kernel)
  have h := advance (base := 2631) (i := 492) hp h 0xc33c2fba4bf8a9ba6eae3ac0aac8cc88b878af6a7da7e4fc8a533e5c4acfaf57d964f7d62018738743bb0e551fadc79b3947df87f8813953b53b8809a393963c73c289fa028e5ae775d9ff33d35542d9fc97ea37a3b9dc862a042bb1b228b11f53e43b444 (by decide +kernel)
  have h := advance (base := 2631) (i := 493) hp h 0xc2fba4bf8a6eac0aac88baf6a7da7e4fc8a5c348dac3333e5c4acf0b07d926da756d17ac08bbcd (by decide +kernel)
  have h := advance (base := 2631) (i := 494) hp h 0xbf8c35a6575c58975a1b0a9ba3576dc2fa6eafbae388b386137af6aec17a092132ba4b03aac1548a533e5c4576acf0b00ffaf50e58739d873c80e76a4e906a01044508b6d1a75af226d63e7d62012cb3b528b809 (by decide +kernel)
  have h := advance (base := 2631) (i := 495) hp h 0x4b7c36b1681d04cb0a01a6d77b27680a00b50b147280523e8a89f79e1a26 (by decide +kernel)
  have h := advance (base := 2631) (i := 496) hp h 0x9a5224c36aeeae326b26d878afaa65b28b0ab0b78b441a75118b161d245b43a51863b5c4c3714f8ef8f09e09e4a24a28a42 (by decide +kernel)
  have h := advance (base := 2631) (i := 497) hp h 0x14f08b8ef0b07ec (by decide +kernel)
  have h := advance (base := 2631) (i := 498) hp h 0xa6eae326d87887ab03afaaaca6515444153ca7511876113344e45b43aa8d522add540c388bc9f48837db7dd55e5b83a63c13c60f4a3ea4067db2cb1a81f890c394b76d204cb0e01aa2a4719ea0b57660a0 (by decide +kernel)
  have h := advance (base := 2631) (i := 499) hp h 0x8ef8f0c369e09e4b0ab0ba24a28a42 (by decide +kernel)
  have h := advance (base := 2631) (i := 500) hp h 0xae714fa6e87887ab03aaca65154c3b6eab14b15b16b24b26b28a3ea409a59f4b2cb2e883b1ab1d8908f27b117d9eaa2ab0e58a2ba09255555ec3aa622250ec1f0644 (by decide +kernel)
  have h := advance (base := 2631) (i := 501) hp h 0x26b87826dc36afdaeeae3afaa65a75b0a9d6118c3c6e054b4b76d26d5441b0ea8e43a45b51163b1eac3a2259a5b283cab16c3b1e52037df87f5aec375b946a8850169f7484a260cb9e10acb238a89f1805a2a9f9a40887b267c36ec05206b4e1 (by decide +kernel)
  have h := advance (base := 2631) (i := 502) hp h 0xaeeae3ad3a8db1253c53e4418a543a33e5115223d8adc8132251ea1df63ba752c12b826d27429126f28a47e94f994ab22ac3af5f55462a86cf947952b2f (by decide +kernel)
  have h := advance (base := 2631) (i := 503) hp h 0x7d493aa8cae3addb289d69a56e0c3e54b4452c1450291139 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section504 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 504, Sat v (unpack (saved i))) :
    ∀ i < 528, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 504) hp h 0xaf73a73a88c9a8fa6526ab2faac118a88143762761aee58a7606c7a8d45c3af43aa35511adcaf17a26bb3ca39d (by decide +kernel)
  have h := advance (base := 2631) (i := 505) hp h 0x78228ac36afdafbae32b8b0a9d654b4b76d56e0441048a8eab043a4bf3bb5117d958563badd16b1ea0fc52421d22a1e79a96dba269cc (by decide +kernel)
  have h := advance (base := 2631) (i := 506) hp h 0xae3c3dc36b03aaca6515413716eb0ab0b761ac8a8dafa118c3fc41c4098e34a98da26999a243b5a42a2899174b3ab582a8aa5058b (by decide +kernel)
  have h := advance (base := 2631) (i := 507) hp h 0xb24c36b14b0aa85b0ba269a919d3df1bd3e05949cb9cfa24a28a42 (by decide +kernel)
  have h := advance (base := 2631) (i := 508) hp h 0xafbb03154c42a5e14f1438f5c3d16ea62ac88da7d9add60da5708b445555452436ac650ba4f01067ac43a3e9ccb2cb1a94058f23414d1ee5150ec7b17b4b1d2c3b2e6eda40b26 (by decide +kernel)
  have h := advance (base := 2631) (i := 509) hp h 0x58a593597a70b0e1bd9d2a2aa40b26b15c3b8f12a1a352c38fd (by decide +kernel)
  have h := advance (base := 2631) (i := 510) hp h 0x6d97b3a78c36a3e277a85b0cb2c53b9cc6998932c85596f12c590238a1c08f599cafd9d6899182c45a50010092457a4f55d44f509a621a53af0ec150a358fd90e7f315706a5574dfadd0fc4362205151f0 (by decide +kernel)
  have h := advance (base := 2631) (i := 511) hp h 0xae3afcc44a65137441b209f099c28c87d16eac844f194c4614f54b08a2c158c (by decide +kernel)
  have h := advance (base := 2631) (i := 512) hp h 0xa8da7414fa3eaeeafbae3c44c47a65137154b2c9cc9f099c45b28c6db87d3565742c12ce1924b76d56d204ca8ea88b0f85811b43ac3f5113a83af63b98ea351e776d3ca23321d0a1521add7df5b787f01a8294700b7 (by decide +kernel)
  have h := advance (base := 2631) (i := 513) hp h 0x76158c2c0c369df422414a50ae72b82bbb0db0ba9f40c40339aacd08a75e406b1893d1a2a352a23af76454538a45c6be975af1181adc44d55d6fcafeaee62d51128a439996993ae2a9e3ab24741038984d (by decide +kernel)
  have h := advance (base := 2631) (i := 514) hp h 0xa7414fc47a3eafbae3afcc44a6513715427fab0b2c9cc9f099c45b1333566db87d28c44e28b2ce2ec55daeaab79d66e0c49a8d2c14b76d36d204ca8ab0ec4816b4c85805848ac8a83b8a35a3976da2a0a1a2e7c83bd94c8291740b70f163b1e72332054705b701a (by decide +kernel)
  have h := advance (base := 2631) (i := 515) hp h 0x13517dc36a79a70ab044d699b0c55dc44a62aeaab716bb204c85805847b38ac8a82a12a40eca352c343590e8fd8f63863857f3a2e3b8a39a2a2d86441ed21d521add7df5b71740b015708b445 (by decide +kernel)
  have h := advance (base := 2631) (i := 516) hp h 0xb16a3593a350c3616ca79a708ef2a1191b0db0ca622c340690e8fd7b48f61573867f30eca2e4456ea08ba570b060c5b73b82a4adda390fca2a2202d81f0644 (by decide +kernel)
  have h := advance (base := 2631) (i := 517) hp h 0xa3ea6eafbae3afcc44b2c9cc137b209f099c89389187dc47c4a6d9356c4b19215290238ac4c4253afb0160a154a5744508b (by decide +kernel)
  have h := advance (base := 2631) (i := 518) hp h 0xa5e14fc36143c3b8f18f3a85b0b8d32a1a35b1950a60b2c3b2ba4fa578fda4208b1bda284459cf010594 (by decide +kernel)
  have h := advance (base := 2631) (i := 519) hp h 0xb16a35c36c44c4daeeae3a65b0ab0d9f099ca2613740687d28ca38761af9b028b0a8ca8d2c11181549d63b57007d6ac8add5710fc194220c4e54b6e04411ea43a63b511 (by decide +kernel)
  have h := advance (base := 2631) (i := 520) hp h 0xa65ae3c36137b0ac449f087dc4db24936c4f8ac3af990a8d3ff761422 (by decide +kernel)
  have h := advance (base := 2631) (i := 521) hp h 0xaac4229dfc36a9cb2899ca9fb0ab0b9a5b1872f3ff4038f116ca746fcafeaf5aeeacfadd78128c93d3af38a3535c6990b24a3e3624149022229332d91e8993b263aba40389a1240f7477bcacd641ab0514436 (by decide +kernel)
  have h := advance (base := 2631) (i := 522) hp h 0x46d47046aa935cbadd7d7ae1ac6436511522ab0adc225acd7478131d91f09136eac36a35b0ba9c8063f940f98db0155244444aae78eda8d3af580938b26a40b2e9299441651a8 (by decide +kernel)
  have h := advance (base := 2631) (i := 523) hp h 0x8cd3a8aeeae3a8da8883da0aa06ae2c3639c245874233af5acfc52ab1466ad15a6674794528ae6439ac7441 (by decide +kernel)
  have h := advance (base := 2631) (i := 524) hp h 0x5cca93a87a923a5235390b01b24257a1240f7478e7932acdae7af2afea7caf5ab0ae387f93aadd436441b28514ac755094f641ae67bc7946362ac2d22d9a16a06a3e (by decide +kernel)
  have h := advance (base := 2631) (i := 525) hp h 0xa93a873a5b24c54ab15cb46aae1addac6436511522ab0adc225acd7972587472a43db40fa0aa12a3e2cf902 (by decide +kernel)
  have h := advance (base := 2631) (i := 526) hp h 0xb24a8daeead3a9cb28a3e7af9a5b2c362940c539387d4b26acfa40b2e944c5539ca062bb28e2a347e5f5ab2 (by decide +kernel)
  have h := advance (base := 2631) (i := 527) hp h 0x4445456bcaf1a66adca897ae2c1a0a96083dc36aec315ae244d43956a511729aee287afe77f2f9 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section528 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 528, Sat v (unpack (saved i))) :
    ∀ i < 552, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 528) hp h 0xc36c50aeeae3afcb28c51b0ab0b38a9a576183d8edab9ae2ae7af24d1115c5693698d8028cda240fda42a289913aba8aa0839f34b787291c57436441514ac7635ae6795 (by decide +kernel)
  have h := advance (base := 2631) (i := 529) hp h 0x450436ae373b139196ac652f4419e12911b267554bb01a06235af22d9257514a1264140f7bc (by decide +kernel)
  have h := advance (base := 2631) (i := 530) hp h 0xaeeafcc50a9cb289a59f4c5176183d8edae2ae7a73c583af9366fe9387d4b24ac8b26adda3e362a40b2cb2e940944c59ab04444395805525115221a66eaadc1b2797a061445462ac2251f06442d9 (by decide +kernel)
  have h := advance (base := 2631) (i := 531) hp h 0x6d254b9366feb0fb01b24ac8552a3e85811bc3f (by decide +kernel)
  have h := advance (base := 2631) (i := 532) hp h 0xab0afc9369382fb60a7d4580b24b26a57adda3ea40661b2cb2e9441a89401a674fc5b08b15244544a159165912929b119d240f7ae9018e70a9998b0f5b221e9111ee (by decide +kernel)
  have h := advance (base := 2631) (i := 533) hp h 0xc50a8dad3a9cb283af9a59f4c5cae72c14442912ac47e546ab21445f5 (by decide +kernel)
  have h := advance (base := 2631) (i := 534) hp h 0xa8dae3afcb283af9366fe938b24ac8b26a3ea40c5d4414501399a5509a4f0103621962912c154b1529021991b51c058a597b0e9d2a2a (by decide +kernel)
  have h := advance (base := 2631) (i := 535) hp h 0xaf5aebaddac852144f435 (by decide +kernel)
  have h := advance (base := 2631) (i := 536) hp h 0xb28aeeae3afcc369f4b0a883c5ec5a2fb72e8ac8063af53e62d38a079c5f87587639f9df7618ed6251b1ae7af2ab544451446601e44f43b5dbac811e704c5685ba243bda42a8aa08 (by decide +kernel)
  have h := advance (base := 2631) (i := 537) hp h 0xc3654bac8ad3c602fbb0a2b8aeba3528a26f8758740c27070823c93ca07a3a0add7dd17311e88917812986ea2685cb233a8a88a0639c3c685e3aba8a399a09a04a3c (by decide +kernel)
  have h := advance (base := 2631) (i := 538) hp h 0x3a868ea8885e8e73ab399 (by decide +kernel)
  have h := advance (base := 2631) (i := 539) hp h 0x43b43ec36ac8afbae3c602fbb0ab0db0baeb70270016d441a35874457406a50c61ae78eda8d3b83b5a39a38a28a269ccc6285c11e1b115058a8f6b0ea2ea2a (by decide +kernel)
  have h := advance (base := 2631) (i := 540) hp h 0x87fab0a50b238f7ab72b69e1aeeae3ad387875644c85c59384444109c54b0ba0c41508b511e73a43b17e562af651f64f2052451e74735aa463 (by decide +kernel)
  have h := advance (base := 2631) (i := 541) hp h 0x8f6aeb875c6494c7073bd3caa8a3a08ec (by decide +kernel)
  have h := advance (base := 2631) (i := 542) hp h 0x88c8e92ba7adaf639d0a951f3ca5b164f1ed707205 (by decide +kernel)
  have h := advance (base := 2631) (i := 543) hp h 0xae7c36ac9a51aeb7004bf6fe702a6ec60b0ab0c876874a359df90e8eda8d3b83b5a39a38a269ccc66b0ea88a2a3a8a2ec65 (by decide +kernel)
  have h := advance (base := 2631) (i := 544) hp h 0xac8c36aeeae316d4bf457048c63c674b7af22b851428a62d (by decide +kernel)
  have h := advance (base := 2631) (i := 545) hp h 0x7b47b5ae7c367ae1e17afb0aa85b0cb0bb117baa8d9cc9cbb24a26a24a389a9a423b519db2ea289121bdb1d9cf594a505827b154c0880cb08f14e45c09f44509e15715959b1a51c59e4 (by decide +kernel)
  have h := advance (base := 2631) (i := 546) hp h 0x9a9a3ec363e0b0aa85b0b9cba24a42a289cf5941bd19d (by decide +kernel)
  have h := advance (base := 2631) (i := 547) hp h 0xc36b0ac6aa26a859cc5938f61bda2ea2a19f9ab (by decide +kernel)
  have h := advance (base := 2631) (i := 548) hp h 0xc36a6eafbae3c60b0ab0db0c441a3540690ec6855d45244fa6272b13419128a1b11572b876155554ba8d2ba150b0e8fd454c690ecc6b010a4f50a3b5a38a269cc8937f306a4dfadd0fc43621d5151ed (by decide +kernel)
  have h := advance (base := 2631) (i := 549) hp h 0x445a782fbae7c3669f6993af53c53e54d08bb0cafba351338a88fda5790e9cb44ea2e8937b455da620ec4357f30b05b7add52121d1ed6442bab0ea2aa393b860c (by decide +kernel)
  have h := advance (base := 2631) (i := 550) hp h 0x8fd8f6a79c36a62aea386b0c38590e6db7b40ec435c6d1570ed1741ed7df21dadd521 (by decide +kernel)
  have h := advance (base := 2631) (i := 551) hp h 0x8fc6012cec36c6cc502fb4bfaeeafbae3b0ab0cab0aea38690e8563856dc44453e55328a28c2b899c5fc4846d514cb0ea8e45b3bb5851a511a43a511adc63b5ac1e701623321d47046dacf7df7d687f3b5809a3828ba262cb8290b70a176a9f1a2aa399f93b82b079b548144 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section552 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 552, Sat v (unpack (saved i))) :
    ∀ i < 576, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 552) hp h 0x3c63bae31e721d2334a8add7df5b787f8290b747004c01a (by decide +kernel)
  have h := advance (base := 2631) (i := 553) hp h 0x444aeeae3b0ab0ca26ab053e90e856a298a828a5532b814c4b76d36d46d245ba8aa8db0e0a16d5a8e3cac7051143a11a1a517458494c3b83bda39a2ea2a (by decide +kernel)
  have h := advance (base := 2631) (i := 554) hp h 0x63d62d7ad7ae8a88aab0ea8aa34a2a3bda2e (by decide +kernel)
  have h := advance (base := 2631) (i := 555) hp h 0xc36c60ae8a6eaeeae32fbc6cb0ab0db0ba35ab0a264069cc893ab7c6ec6f76dc71150ae71a51748ed584a8d3b8a39a2894cc7263b4351e721d521addaf57df8758743ca3a039d8eca8a3bd8e9b0ea88a2a3a8a2e (by decide +kernel)
  have h := advance (base := 2631) (i := 556) hp h 0x150ae71a58ed582a8d3b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 557) hp h 0xc36c60c73c6cac8aeeae32fbb0db0ca35a38ab0856406c7444453e28a8b02b85718ed191a8d11a3b543a7d6511add63b6631e721d (by decide +kernel)
  have h := advance (base := 2631) (i := 558) hp h 0xae8c6cc36c60aeeae32fbab0b0ca3585690eaea9d6c73a389a9c758fd3863b560b7d6582a57add1a516b11a15713443a44528a51152408b2b863b22a6e01ea (by decide +kernel)
  have h := advance (base := 2631) (i := 559) hp h 0x2fbc36c60a6eaeeb0ab0ca35984c6cc7670055d70245144e44d188aec88e88d88ca8da8ab0ea883b53b83a8a38a39a26a2a73aa2e3bd82910c8b51d362e233435528 (by decide +kernel)
  have h := advance (base := 2631) (i := 560) hp h 0xae708bab02fcc36994805445b0ab0db0cb0b40840690e2011578edaf31a5a8d5825843b53b8a38a39a26a2898e9913a83aba883898e72b9410901 (by decide +kernel)
  have h := advance (base := 2631) (i := 561) hp h 0x3a04216fba13410933747 (by decide +kernel)
  have h := advance (base := 2631) (i := 562) hp h 0xc36acd3afb0ab0b8aba289918cb3ab54526aa8a389aeeae344174b5823b5a38a2698eb233a8a88a065853bbc79a0983ca3cae2a044393995116bbadcaf1 (by decide +kernel)
  have h := advance (base := 2631) (i := 563) hp h 0x3af6ffc36994b0ab0c856c7aa39a423b8a2487b58498daeeae31a58c944111a79b43aadc511 (by decide +kernel)
  have h := advance (base := 2631) (i := 564) hp h 0xab0c50aeeafcc60c36c7735099493a995b0ab0db0c80572d99c40840640a0fd16c61c3020d3a57952c78444c7ba8d6d483d2b8ae22a2439545511adcaf16bb39c5246cf1df22a9a9a26a0698ea883a8 (by decide +kernel)
  have h := advance (base := 2631) (i := 565) hp h 0x74dc362fc350b0ab0b99c75387cae3c7c441ac76c38c98cb98d991a24a28a42 (by decide +kernel)
  have h := advance (base := 2631) (i := 566) hp h 0x8a7802ab0a50c369df98d2fc201b0ab0ba24adda42436a289913aba8aa0858ba65138441ac7ae698ea26a388cb6c13b5a8d39f8ed795af2635514 (by decide +kernel)
  have h := advance (base := 2631) (i := 567) hp h 0xb11ab0aca38995fa09af6a3ca049013992b9a93674af258343851451f41b41ca12a2e40fa9c74c8c993763564f7947d1ae6afeac7ae3441 (by decide +kernel)
  have h := advance (base := 2631) (i := 568) hp h 0xa28ab098d8c99913aba8a389a08c7f4213a06fbaf5add436a134108e7af2514635795 (by decide +kernel)
  have h := advance (base := 2631) (i := 569) hp h 0xae3afcc50c36b0db0cb0bc60a35408406c7c441ac7ae6c7772d80516c0fd436ac6ae199535093a8c740a99cc7d457c7eb24b233a88c9a3ea886c2a066c33bbc80a393b8a8d39c8ed794af2635514 (by decide +kernel)
  have h := advance (base := 2631) (i := 570) hp h 0xa399f9a40a42ad3c81c50b240c2945887b2687826d16fa3e8a8560b158ca8043aa6eda75b2cc3b83f1440fd6c86040cb0b907a4845fc02fb0e9104c105a72d732b2821e9f42491ee7a347351546563c5aa (by decide +kernel)
  have h := advance (base := 2631) (i := 571) hp h 0x5fc484b0ea2a9ea02f607 (by decide +kernel)
  have h := advance (base := 2631) (i := 572) hp h 0x87f88326fc81c369f19f42b8878a2ab28b0eb165fcc3b0cb (by decide +kernel)
  have h := advance (base := 2631) (i := 573) hp h 0x5fcb0ea2a9ea8ae73205ac83 (by decide +kernel)
  have h := advance (base := 2631) (i := 574) hp h 0xb01b24b23c50c81a6eae3ab0a50a3e16f26b87a26d441b2ca75b1a75054b89058f09a0cf14dc826f1c844c0c850cb8ef8f27149ea059a2a02cb0e4872ba (by decide +kernel)
  have h := advance (base := 2631) (i := 575) hp h 0xaeec50c36c81b0ab0b26b87826da75c86b149e17499e0c3ba2609aa249f7a42885a289e48aa8408020b90fd651203a6b1e54735aa463 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section576 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 576, Sat v (unpack (saved i))) :
    ∀ i < 600, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 576) hp h 0xb14c50c36c81c8716fb0ab0b26b8789e09e1a24a26a429f7a288859e455f1758aa76345972a44d17c (by decide +kernel)
  have h := advance (base := 2631) (i := 577) hp h 0x9f19eab1a87f76655e17145844d17c8ae732 (by decide +kernel)
  have h := advance (base := 2631) (i := 578) hp h 0x55e17144d458 (by decide +kernel)
  have h := advance (base := 2631) (i := 579) hp h 0xc50a6ec81c88c8716fa7c26b87887a26db24b238768a8a75a3e9df8edb2cc89a2ab0e7ad5fc88caec320c8a30b9f4b28b1672d805c3b0fd63c1e50cb20309651e44c435 (by decide +kernel)
  have h := advance (base := 2631) (i := 580) hp h 0xc81a7c26d876a759df8eda8dc88c87c5016fc8b9f9a40b263c6b155877621718839f4b2826b8a872d17c88756017744d45a (by decide +kernel)
  have h := advance (base := 2631) (i := 581) hp h 0x9f9a40a42570574096c36ac8310b26a5ab0a16cb15a2430498d9f0762aac17c625562320 (by decide +kernel)
  have h := advance (base := 2631) (i := 582) hp h 0x5d45fca6baf21d051462a (by decide +kernel)
  have h := advance (base := 2631) (i := 583) hp h 0x96570c8cc362fcb0ac8db2e5738b280c0fd07a35b30e30b9f79f4a26b289e1b16b23c3b83f7620cb0b917cc8e562b0e31aa2a3089f1 (by decide +kernel)
  have h := advance (base := 2631) (i := 584) hp h 0x275c362b828a72a72f72db24a9fb28a3e4229f48a53bebfd308a0631a (by decide +kernel)
  have h := advance (base := 2631) (i := 585) hp h 0x72fa9f4228eda8c9d689972db289f41ab30b182320562 (by decide +kernel)
  have h := advance (base := 2631) (i := 586) hp h 0xaec182c36a771adb0cb0b9f9930a28a849cf9e48941a5180 (by decide +kernel)
  have h := advance (base := 2631) (i := 587) hp h 0xa74c8cc36a7c27fb0ab0d27827613569bc90c918a88aa8aca354069358eda8b9d6899c925623173202fe30e9e19f7a26 (by decide +kernel)
  have h := advance (base := 2631) (i := 588) hp h 0x899aecc36182a77b0cb0b1ad9309f9a84a289cf9e48941a5180 (by decide +kernel)
  have h := advance (base := 2631) (i := 589) hp h 0x8a88ac8aa28ac8cc36b14a352b8b0db0c40690e8eda8c9d678262ac3b2fe317562c94131a5c4381075152331ed (by decide +kernel)
  have h := advance (base := 2631) (i := 590) hp h 0xc8c13644653fc93c95a802fc72f72aa7fa9fb248ef6a2422a3eb15b168a5b2cb26b28b1aa409f48f21ab30b3be3c5bfd3081aa30a8a1a0691131a13d341562a2a7143709ea89057913119ca5c78e67543862a2345151ee (by decide +kernel)
  have h := advance (base := 2631) (i := 591) hp h 0xa70b2cb2e144b1a4435fe53b53d542ad52772c6285987b0f7ad8e72baa6640f555a439a8c3678d293b0ab0cb0b2a4a26a287518221094385126362ab3c59f4b2890eb161579621a59e1 (by decide +kernel)
  have h := advance (base := 2631) (i := 592) hp h 0x1045ca4e14e50114444308f0cb088 (by decide +kernel)
  have h := advance (base := 2631) (i := 593) hp h 0xa0658aa7f1abbfd1b580196065caf6aec51fc1f (by decide +kernel)
  have h := advance (base := 2631) (i := 594) hp h 0x2fc72a6a77818ab8a9b24a9cb28b26a3e9f4a40c971ab3bec983081aaa8072fa9f422c99b0ea8631aa2a5629d21815979751c0 (by decide +kernel)
  have h := advance (base := 2631) (i := 595) hp h 0x1abc36182b0a899a269e13be1aa1819751c05979d2a2aa40b26b158ca96214469f44314653d2aa285 (by decide +kernel)
  have h := advance (base := 2631) (i := 596) hp h 0x1821bdb28b23a9aaecac7b2faac899971b16954319960322762b0cb0ea8817d77769f90e3a853d8cc81d3ae2851096ca2aa4389f1512a2a6429f97f665620d5201db2186382612b06902c11101e252c (by decide +kernel)
  have h := advance (base := 2631) (i := 597) hp h 0xc36a92b0aa84a269e19ccb23593c9b9f43acb289f0b168cc962144443146c9c1ad9f9a2a9f19d22aa1aa28518153d89769f (by decide +kernel)
  have h := advance (base := 2631) (i := 598) hp h 0xb0ea86b0fc8cc36987b0aa269e134e31a562911c9dc980108efa4db15b164edb26a9cb28352109a409f443810ac97a2a3be1ab3701aa23a13d1ee51562a78e19c579 (by decide +kernel)
  have h := advance (base := 2631) (i := 599) hp h 0xb0eb0fc8cc36ac8177a7c414b0ab0c935a26930a8ba849d69ccc9e2fe93793b1a5317a3556290e98418097196ba2ea2aa399f99453101ad3651bd593010a4d4ee1092334381ed21651552062a78813b7f10f8a5f4436c253d2a2283 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section600 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 600, Sat v (unpack (saved i))) :
    ∀ i < 624, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 600) hp h 0x2fe93b1a5c36317a35b0c31998456c188 (by decide +kernel)
  have h := advance (base := 2631) (i := 601) hp h 0xb1674c3ad81d8cc96276245cc3631895961388c8efa949f010914477758ab0b0d69dfaad43844351208f09a96041063c45a1b59747ad1adae79f954fa282cf9e46ee2de (by decide +kernel)
  have h := advance (base := 2631) (i := 602) hp h 0x9648f177763c512 (by decide +kernel)
  have h := advance (base := 2631) (i := 603) hp h 0x7ad6d2b06a9cca2b15b186d6b26a9fa40422c978a56a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 604) hp h 0xae7ad5a965fec9858a1b5960aac4229f0a9f8cf1442a84432d054f (by decide +kernel)
  have h := advance (base := 2631) (i := 605) hp h 0x95a95988c318c36975b0aa269e1ca1a9cb2840f9f4bfd1abca46d2a5e443146ca3438a5c10913181c542b26a403c59a82ab293 (by decide +kernel)
  have h := advance (base := 2631) (i := 606) hp h 0x438c1fc8c56610977277c81d81b81c8a5a9cb28b24b269f4a3ea403c530b41430a3443308a0a1240f (by decide +kernel)
  have h := advance (base := 2631) (i := 607) hp h 0xb06b28352c8c566a069f4332bfd9022b9af2ca651f51465c62a8017804226a2a9f53b8cf443144 (by decide +kernel)
  have h := advance (base := 2631) (i := 608) hp h 0xaee78e78877f77e780b2937369969c3646b1347319a06344310345839a6b1d06a733ea01b0b3172fe9e19e7b23a299f9a289e434f31e341a09a04a3c (by decide +kernel)
  have h := advance (base := 2631) (i := 609) hp h 0xb2c16bc8cc361778afb0ab0db0cb0ba26c9ac9fa06ca09e1b0434d803ca5affaf6aec566ca7a353ad81d8cc4084069f010914443844351f53b65c6a28019e80fb66534369035e6b4261ca862a514af21e88e78ed4103209013103309f934fa289e4 (by decide +kernel)
  have h := advance (base := 2631) (i := 610) hp h 0x53d69f8998a518e56d346a0831e562182 (by decide +kernel)
  have h := advance (base := 2631) (i := 611) hp h 0x9e08c881b9e3a7fc8cc36b141ac30e144109afeb0ab0b443438a243ffa423cc422a2830d9e49638f01492ae2ad935a8b9d6caa6a277c28653b512989aff63cb119607ae2c1 (by decide +kernel)
  have h := advance (base := 2631) (i := 612) hp h 0xc8fc8cc36a7cc96b0ab0cb0b930a84ca99f7a38a3e1ac30e941b2498090acab2fe93b1a5317a3556218096c9719cb1bda24a42a289cf36a894594575010198a4e5026c02a244328353d13b13178ca5c62a1074382335151ed (by decide +kernel)
  have h := advance (base := 2631) (i := 613) hp h 0x88530ec36a7ca65b0ab0cb0b930a841ac950a38a3eb07941b24980185b1456f2fa9df761a8d3203c156287e17d966322963964b19a35b2b971a421bda289cf9e45942fc58101057045a458a4ec961375026c02a244328353d (by decide +kernel)
  have h := advance (base := 2631) (i := 614) hp h 0xa8f937322a2e96b (by decide +kernel)
  have h := advance (base := 2631) (i := 615) hp h 0x1c0597ace01075ea4ea4db0f5014ed9872a379a6782850e853d443 (by decide +kernel)
  have h := advance (base := 2631) (i := 616) hp h 0xc36a7db2cb0ab0cb0bb1aa26745a28965324a849ea3239cc975cae9e4b05963185b1656ca9cb2831940f927a869d2caf164447ac753d6bf2852a3 (by decide +kernel)
  have h := advance (base := 2631) (i := 617) hp h 0xc36a7db0ccb0a2ab0e31956c185a7fb06984a35 (by decide +kernel)
  have h := advance (base := 2631) (i := 618) hp h 0xb2cc36b1ab0ab0cb0b7eea26745a849cc324572c96137cb1a399f9a40945b26982b159623229649e1a359711ad1bd593010a4d4ee2336762164385200f8a5f44314353d2a2283 (by decide +kernel)
  have h := advance (base := 2631) (i := 619) hp h 0x44c457459458c36acd16db0a45a175171177caca65cad9f7a26cb217d56209231758a58c2feb0e31a3209e1308310b239f99f1a2a (by decide +kernel)
  have h := advance (base := 2631) (i := 620) hp h 0xb0eaa140f9dcae37109eaa9cafeaff8cc2f879a6a451377c62b (by decide +kernel)
  have h := advance (base := 2631) (i := 621) hp h 0xa7eb239209f13087dc51ecb475ea8631a9d265569e71a7ec77727c2107622aa1f723a0a0518adc7975a72a346481f4710b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 622) hp h 0xaff27688f69faf77627124c27100a045ca8c049b0e9d6a2a71ca399f9a4027eb262e72b08ca8a954880314411843a52165520d1db4bc6ec7c30ac5a9 (by decide +kernel)
  have h := advance (base := 2631) (i := 623) hp h 0x9f9a40c36310b26b0b3209e6761403422 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section624 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 624, Sat v (unpack (saved i))) :
    ∀ i < 648, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 624) hp h 0xb2c17da65c8cc3645b877b0ab0ba269e1af7b0111815443a44553acb512ecb669e6a0cb7a28a12a2a9e4330b0e34f30a6d23c5af29f4b28b168058ab76283f0a01120b1681a6b2031d046a5a0466 (by decide +kernel)
  have h := advance (base := 2631) (i := 625) hp h 0x17dc8cc36cb3a6544dc8ab0ab0b45b55f560cb89f7a38a3e30e7e4af9b02b24118154b148c89e081b9e343a445a243ff51e53aa42422a287619e4a8c3207639d669e6550a071c77720d0b521127e1db2ae5a846447223e (by decide +kernel)
  have h := advance (base := 2631) (i := 626) hp h 0xa3640f9ea370ae37236782342a379a8d33442855291ca5136a56a320251e62c34630066d1d7a2d33c6b5a38229a26a0623c36531a9f46ae69eb281d3777b162339623a5 (by decide +kernel)
  have h := advance (base := 2631) (i := 627) hp h 0xb2ea65c8cc36b1d45bb0b715a28a619e4af8b05963118185b14b1658db1843a44eb01b24a9cb28a9f55e093154a3e9f442230b7e0a54a55445b2c3c551e5cc5f553ab1a30a766729cbaa2a3416a465e77c28721221a2ac1db23c5a7471464 (by decide +kernel)
  have h := advance (base := 2631) (i := 628) hp h 0xc36cb3b0acb9cbba40a42b26a24b159e0962 (by decide +kernel)
  have h := advance (base := 2631) (i := 629) hp h 0xc8cc36b2bb0ab19a2458f9e0aceb04762b15b16b26b28a409f4b2e9a8a2a9293c5b1db0e75f1ba19a45356986db18a9f42276116544a53a12643f55e30b7e034432051e6a44c671065e77c058212a4e5011441db5465132ab631293 (by decide +kernel)
  have h := advance (base := 2631) (i := 630) hp h 0x5460892ab2cf151 (by decide +kernel)
  have h := advance (base := 2631) (i := 631) hp h 0xb1658d765c8ca39b0fa9cb2845ea9f9f44223c500e4983da40f9a81bf1a88d6822144109cbe44244469a6a2ae730b8ed34432077e0d562a09143507a45352910423b227 (by decide +kernel)
  have h := advance (base := 2631) (i := 632) hp h 0x69fc8cab0b2688c53a69969a12caf644444a939cbcae77ada6663c1ca43551e0fd6596f6a1233034f30a3c59f4b28805 (by decide +kernel)
  have h := advance (base := 2631) (i := 633) hp h 0x8ab34f3306a0aff71056345319a50f1c559c075013 (by decide +kernel)
  have h := advance (base := 2631) (i := 634) hp h 0x1a8b2ea753aa3b78d6b05a941445467a32ab2bfa0815a2be94426d53a26e30b3466a577c2ac2872d2a169779df31b801affaf665c62b51f513 (by decide +kernel)
  have h := advance (base := 2631) (i := 635) hp h 0x9a8a12a2ab2ec36ab0b0eb0ab0ba24a289e04289e4b01b04a3ea06929cbdcbf9628efcc044213855254c6d2cc1b289f43c5cc219a453563710c8aaff30a6a0330 (by decide +kernel)
  have h := advance (base := 2631) (i := 636) hp h 0xa066d2444ab02c183d960a0a761ae2affa7dc8cc36a65439a7eafe53ab0a3171385133fa62b77177277c7847812fe16f6a46a59e15802f8344b2334c35c30b6aea399f4290cc336e9dc40e347a04b11a3ca09 (by decide +kernel)
  have h := advance (base := 2631) (i := 637) hp h 0x23c3be2aa1aa1eacc4b0e2bb85763b11b51343a (by decide +kernel)
  have h := advance (base := 2631) (i := 638) hp h 0xb0e31ac36ab0442a2a98669eb0a5809f9a4018c276a24b2644e8a99e08ca56372b71216ba8ccbc9d614471c54827e2b0 (by decide +kernel)
  have h := advance (base := 2631) (i := 639) hp h 0xae3138442c36b158ca9e681c9e48a9553b0ab0b144403109982a24146422a7f9e0b249628ef34ea3e54c10a5495482b06ea29e7a8272310a8b9d66e0cc59f4b282df60408d59c1c3cc6a066d23442c16a483d96077cae2aff62b439513 (by decide +kernel)
  have h := advance (base := 2631) (i := 640) hp h 0x6fec8cc36cb3580cbcb0ab0ba249e0cc3a399f9a40945b2690cb158ca81c962144109ae63aa9e6587403422cc769f69c53a310444ae78eda8c3209d67764d362a4d54351ca51e65589921152b23f (by decide +kernel)
  have h := advance (base := 2631) (i := 641) hp h 0xaf631a3206598e72b9305a7a9f09d2aad410901 (by decide +kernel)
  have h := advance (base := 2631) (i := 642) hp h 0x51ea42b2ecc988d88c655b11a869129d289721023a5291098221a8159 (by decide +kernel)
  have h := advance (base := 2631) (i := 643) hp h 0x43543762a6567761cc31a7ad (by decide +kernel)
  have h := advance (base := 2631) (i := 644) hp h 0xc8cc36442444445b23b0d69a69fae79f17dc308ccbcca8ed88e40631aa358e7a9c40f (by decide +kernel)
  have h := advance (base := 2631) (i := 645) hp h 0xb24b23b04937ac7445c8cc36a42442444a3e9f16a26bfb0b69aae7b2c7dca28b1a9e4ccc890963965131b169eaa5ca9cb281a679a67540f9f42348e78a03c530b218b0f85811b43a51e51352965f0ed23b3461ef912 (by decide +kernel)
  have h := advance (base := 2631) (i := 646) hp h 0x445c8cc36a42442444b0ab0b69bae7a289e4ccdb149e181b9e3963a261093ff69f9f74223cc30e8ed32088d776b1162a9124350ed52a1ef23d (by decide +kernel)
  have h := advance (base := 2631) (i := 647) hp h 0x9f7c8cc36a38a3e53aab0877b0ab02b2469e16f5528c8277cc814454c3cc5472ad2ae9e327e3ff422960a8c2c19d66d371cb1156398944e286133 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section648 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 648, Sat v (unpack (saved i))) :
    ∀ i < 672, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 648) hp h 0x18d45bab044e563c8a11c43acb5 (by decide +kernel)
  have h := advance (base := 2631) (i := 649) hp h 0x4b76d36d254bb01b23b2eab04b9b11a86b0f9f114ca2d9d2a38cbc987859989cd01a88d61445462aa28513344e563c8a71a30827c31a69e (by decide +kernel)
  have h := advance (base := 2631) (i := 650) hp h 0x40e16db23b2c858987a069f1920a862bb9d22aa5461448d27973001a67d7adc31a11b18c43a44e51851e5631f765521071a (by decide +kernel)
  have h := advance (base := 2631) (i := 651) hp h 0x2bb249af22aa1f723a518adc7975a72a346681f4710b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 652) hp h 0xc8cc366fecc8cb3580cbcb0ab0cb0ba42ccea2853a9e469e27788f54c840ccfb2ca269e1b239f1cd1af2920cd2b117ea6146560d643752d682cd3959318aa140f9eaa9c8cc9e779a40851341063f974a729d2 (by decide +kernel)
  have h := advance (base := 2631) (i := 653) hp h 0x6fecc8cb3580cbcc8cc36a42cceb0bb2ea2853a9e4cd4963b14b16b24a9cb28a3e40f9f4b2c959b1ab0f9657ee9879eaa671a618c44eb1d715093a54a555cc5f51092342a379a28585811b43a51e51352962c23c7721d730b6b537022966d (by decide +kernel)
  have h := advance (base := 2631) (i := 654) hp h 0x723837a0475eaa3959b239377fe344ae2a6ba658afaff30b20316f34d9f444c6aeb284398cc51e1db65f51362b78ba3c36ea09347 (by decide +kernel)
  have h := advance (base := 2631) (i := 655) hp h 0xc36a7caffa7db0ab0ca7ea265699e1b239f170530844c31aa0640eb116a0a7a9d2cd6aa19dc40f9ea2f8a9c6a48cc9e777c79a40862b410513439ae224784d (by decide +kernel)
  have h := advance (base := 2631) (i := 656) hp h 0x6fe580c8cc36cb3b0db0bcbccc8a42a289e4b05cd5affaec44dc8a55fcce53a1301382805526a1cd79f7a3e3cc30eb2430d3203348c831e6d4144a085473467a66a577c62b513439ae283d4069f43c5850cc2116 (by decide +kernel)
  have h := advance (base := 2631) (i := 657) hp h 0xaec31744d2fe55d (by decide +kernel)
  have h := advance (base := 2631) (i := 658) hp h 0x20f27b1f12a2516799adc (by decide +kernel)
  have h := advance (base := 2631) (i := 659) hp h 0x55d55f69e9417d593930e58291736a1a56b011a43a51e655cda718093a54a555cd5f62332a27981d328351362c (by decide +kernel)
  have h := advance (base := 2631) (i := 660) hp h 0x442b02552cdb44e1881331a52835822a23b5545a8dae532196038b41d97734631b (by decide +kernel)
  have h := advance (base := 2631) (i := 661) hp h 0x9f7a38aebcb3c8cc36cd8a3eb0ab0cb0bcd998090a854930a28a849cfcdc69953a9414455821571a5 (by decide +kernel)
  have h := advance (base := 2631) (i := 662) hp h 0xc8cc36a7769953a69ab0c93793b444445930a2ea35ae7a8494b90e9cc1578f6cae69f7765a062a5aa4351e723352810c829 (by decide +kernel)
  have h := advance (base := 2631) (i := 663) hp h 0xc8cc36a2eb0b3bda8a31c31b94b8823caa323f9959b0f95f38c418421978 (by decide +kernel)
  have h := advance (base := 2631) (i := 664) hp h 0xa9c42540f3a8959a88 (by decide +kernel)
  have h := advance (base := 2631) (i := 665) hp h 0xb14425a2ea77c36a42a35b0cb0ba28984930a849cc96b8f632227b2795e57772a28b654573980fae5cdf8dd14818818010244e711655097b1120f0c87272331dd4825a647c4642864702ab0b782a (by decide +kernel)
  have h := advance (base := 2631) (i := 666) hp h 0xc36cd8a42cb3b0ab0ccd9cdda26ce0a35408cde44269ece13a88c9a885453189599dc4106bb974af19d2aef (by decide +kernel)
  have h := advance (base := 2631) (i := 667) hp h 0xc8cc36cd8ce2cb3b0ba8fcd93a88c93a7937962a8887b69931895c7e9442975a676565453e42024376c7528adf38a3893af3b83aba35a39a289177c2516adcaf17a26bb3ca39d (by decide +kernel)
  have h := advance (base := 2631) (i := 668) hp h 0xa2ab0e95c3197e97106a42832a2a7054554ca5f6d20f8af243765e2161f1516adcaf14d66bb06439d0583ca4c67a2188148 (by decide +kernel)
  have h := advance (base := 2631) (i := 669) hp h 0x5f7af6a6751ea550934c204079badc71c4a32111ff (by decide +kernel)
  have h := advance (base := 2631) (i := 670) hp h 0xc8cc36cd8ce2aebcb3a3e53ab0db0ccd969e930a849ccce3425915a35984856406960a8dce49f9a3992c3b887b5847d51a518811a44e43a56051e3106553656aea8c9d6ce52a279827b28351362c1d3233717093a545ce (by decide +kernel)
  have h := advance (base := 2631) (i := 671) hp h 0xc8cc36cd8ce2cb3b0ccd9ce6442444445699ae793ba35984a7f6a290e1571a5584301945a39a2ab0e3412ba88c77e1315a062aa5c5b14351ed528233 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section672 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 672, Sat v (unpack (saved i))) :
    ∀ i < 696, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 672) hp h 0xaebc8cc36b0ab0c930a84cb3cd8cd9ce7b243faa2690a95aa38b0ece2b2ba24a309cb96c412422960a8d3b55828d01a52a215727b44569e53a (by decide +kernel)
  have h := advance (base := 2631) (i := 673) hp h 0xb2bb24c8cc36a77b0ab0ca24a2693091485ba38a849cb96c74e3b59418d3a8d7719607129dfa61180ce815d11eab044643bac7512ae6635796 (by decide +kernel)
  have h := advance (base := 2631) (i := 674) hp h 0xa8d38ba77960712a169dfa61ce82faab044c56f97741d72631b (by decide +kernel)
  have h := advance (base := 2631) (i := 675) hp h 0x971ab0a50a515941bd7f20af8940bf5ef12943eac66772332161d346c5200f8a5f6c12a27982834655a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 676) hp h 0xc8cc36ce8b0ab0bab0acbac9a50581a2698090a44ca38562ce9a42a28cea9cf3af3b5a3587993985e91786e59417e73dceb18011e15d43b446ac6ac76776c12332a21ed27b51577662a (by decide +kernel)
  have h := advance (base := 2631) (i := 677) hp h 0x5e477688c88ba61b2847a5e05e3b0eb0cb16a29984ce8a7f77c2754840cc8f68938fd32d3109f9a2aa2e8ef9370cb74c09a (by decide +kernel)
  have h := advance (base := 2631) (i := 678) hp h 0x27ba8f3afac70d72a2322a356136c24b477769fb0ea883b844212b0493a8a39ce84c285ca2aacb180a2ecdf11e6c643b5126351dd20f5ba0b280f (by decide +kernel)
  have h := advance (base := 2631) (i := 679) hp h 0xa704824b44856c23b8a395f99f1a2ab0e3195fc48eae7034051 (by decide +kernel)
  have h := advance (base := 2631) (i := 680) hp h 0x6ac70840be3e0457562a3ea50a51b2c593b1a17e73a5edcef8c92a2798a2e28353d5e869f1313197eea5cb0e0afa2aa393b86792331d32165a246c465 (by decide +kernel)
  have h := advance (base := 2631) (i := 681) hp h 0xac70840d9c363afa77ac8b0ca35930ce8a849cccee97196bacc6173856cacf0ab202647c48e2832853192a22aab0e9f1a2aa393b85f7 (by decide +kernel)
  have h := advance (base := 2631) (i := 682) hp h 0xa2aa12b0bacaa50b0e389a2858a3ab1b191715d (by decide +kernel)
  have h := advance (base := 2631) (i := 683) hp h 0x96b96cc36acaa50593b0c17f40873a97132a1bd16892ccf2a2e9d23a8974a88410959 (by decide +kernel)
  have h := advance (base := 2631) (i := 684) hp h 0xc8cab0ac9a50a515813af9cca35ced0bf59317e73acf144644bcf31800d715d613915a883a8 (by decide +kernel)
  have h := advance (base := 2631) (i := 685) hp h 0xa8d38a960975414318b0f (by decide +kernel)
  have h := advance (base := 2631) (i := 686) hp h 0xa5809cb0ea86a88a3ecf5ab09cc3a83afa35acb581756cdfa0ba2a76fa390a33b84621a7 (by decide +kernel)
  have h := advance (base := 2631) (i := 687) hp h 0xa318c885c91598fab0aca77997511e15d19144faff38a43b446562512ac7635ae679279479f9d86ca9543ca9f5b0c39d98495ccf4cf6 (by decide +kernel)
  have h := advance (base := 2631) (i := 688) hp h 0xce8c8cc36ab0acaac9a50a51b0db0cb0b44c562ceca3e9cccf53afa35984a7f408cf409ccf658a95931931888c1b14100bf9745e89d228377c6a2a0b2a275595c3893ab3fccf793787b3b8a39a289a89176ec446ac7542ae62937572ab6ca3ca39d79463651243b68e85e (by decide +kernel)
  have h := advance (base := 2631) (i := 689) hp h 0x58a7dac8cc36a3e1b187bafeb0ba0615d7d139c39b9153b83af8843a7a39a357dca288829173ca3ab399a043cd7e2 (by decide +kernel)
  have h := advance (base := 2631) (i := 690) hp h 0xc8cc36ae4afe9cc7d39dfcf9b0ea883a891515d1f11b12457614aea8d1143b8844a39a2ea2a (by decide +kernel)
  have h := advance (base := 2631) (i := 691) hp h 0xc8cc36ce8aebb0ab0bab0a5044ccf8affaf6aec3172fe77187987b4bf699c1f62b53b51f44344603f64f0ee7d39df87ccfab24a26a383b5a8d83d2451f1914a24a42a289173aba8aa0839f7d2 (by decide +kernel)
  have h := advance (base := 2631) (i := 692) hp h 0xc8cc36ce8cfbb24b0ab0bab09e0749b148c8a2644c443a245869f7144a42a94a65a289df7619e496384017d11256232030e773c1fac652c0e8a6b1db (by decide +kernel)
  have h := advance (base := 2631) (i := 693) hp h 0xaff32053b69b30e (by decide +kernel)
  have h := advance (base := 2631) (i := 694) hp h 0xb24c8cc36ce8cfbb149e081bb0ab0bab0a24a2698044ca429f7a38a7fa289e4963763cfcac774909a586a5a0d60d89f0aac625cfd56261448a17d17cb1110972a4388aa3cc0c25e477769f51253d6192872e46497c46eb6182862ad4b605303561b (by decide +kernel)
  have h := advance (base := 2631) (i := 695) hp h 0x9d29f12aa27c285987b0f959974410 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section696 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 696, Sat v (unpack (saved i))) :
    ∀ i < 720, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 696) hp h 0x3db3dc7ad88c613c36cfece8cfbb12413ae72752c1ab0acaa509e158ab231b11486bf4432a854f9f0aadcff3e42cf2abca1b289f43c5b26b1574a96209a0d6 (by decide +kernel)
  have h := advance (base := 2631) (i := 697) hp h 0x636a7e27627788f69f5e5cfece8cfb53d28063c084a3eaca9e1641562b2383f17d638cffd00b0ea2a9f9a40b2674a09a0b92b02c15aa1e2465473 (by decide +kernel)
  have h := advance (base := 2631) (i := 698) hp h 0xadc79879a1dbc8ccfece862a9e1a6b20da3e7767e95bab2c88fb0e8af75083f09a0b947346d8038a9b26a40a2a9ea808 (by decide +kernel)
  have h := advance (base := 2631) (i := 699) hp h 0xcfece8cfb69f5e5276777ac7a3eab053d5420846bfb2c56217d9f0d02aadd0151243810981d81ca9cb26a40b2e8222a42939a840f959b0f9872852a381f (by decide +kernel)
  have h := advance (base := 2631) (i := 700) hp h 0x69fcfece8cfbac753d542a3e6bfb2cd033ad586a9c74a750b262a3a40285b2e3b72a42939a840f959b0f987 (by decide +kernel)
  have h := advance (base := 2631) (i := 701) hp h 0xb2cb1a5fe02c47c6a228556c185c97 (by decide +kernel)
  have h := advance (base := 2631) (i := 702) hp h 0x74cb2cac7b2ea9c7506bf7512a32a44cda4cd056d654f54b2cf2bba1295940f (by decide +kernel)
  have h := advance (base := 2631) (i := 703) hp h 0xcfece8cfbac79e1a3eab0a50a516bfb04b2c44c0bfb1ad04962965b15b16b26b28a409f47ee0af967d063c55838219ea9a8a2ab0e31958a5e85bea656a277c2121095421db4382935122ab636 (by decide +kernel)
  have h := advance (base := 2631) (i := 704) hp h 0xc8cce8cfecfbab0acaa3e9e144cb2cb04562b1ad0788c5e477688db0e47a5e662ab11a8a2754848907148ef0cb09a74ab26a40b2ea2a7519d27503b191286289718111f43bac65156751ef235 (by decide +kernel)
  have h := advance (base := 2631) (i := 705) hp h 0xb0e31aa2a3089f1 (by decide +kernel)
  have h := advance (base := 2631) (i := 706) hp h 0xc8cce8cfeac7cfbab0a509e16bfb23d08aff32053b69c69a30b9f4b28b1674c83f09aa5a0b931081d8ef0cb9f9d0958a4985d45fca65abda6baf21091db43851462a5a146501d (by decide +kernel)
  have h := advance (base := 2631) (i := 707) hp h 0xad35e95e869953a12c69ab26afe2fa3413012f830a9dc9f3b2ea43751d0ace89df62509aa5a (by decide +kernel)
  have h := advance (base := 2631) (i := 708) hp h 0x344c8cb0e30bafe9f42f8b2839a3999df3ab74c8cc16bce8ab0a5009a58aa5aa65625144d0a443 (by decide +kernel)
  have h := advance (base := 2631) (i := 709) hp h 0xaffaeca7dce8c8cc36cfecfbd0ab2e53ba7eab0a50877b0b9e16a269b69a44c58ca28b01566a659e4c8fd0b47ad0c2844870cf09a74ca9c40f751301330a12 (by decide +kernel)
  have h := advance (base := 2631) (i := 710) hp h 0xb129dfaebce8c8ccfecfbab0a50a3e9e158ca65ab9414422aacb204d0a943ada9c39aa9f58674ab26a40b2e3b793240f9a87659628cf1442a444329354269f69c88ed0d (by decide +kernel)
  have h := advance (base := 2631) (i := 711) hp h 0xce8c8ccfecfbd0ad0e9e1960625b04affa5a53b09a6a269a69c74ab26a4074cb289f430b344d0d8a0 (by decide +kernel)
  have h := advance (base := 2631) (i := 712) hp h 0xce8c8cc36cfecfbd0ea3e9e1b23d0fa06d0a960aff31a53b69a30875509c0e2625 (by decide +kernel)
  have h := advance (base := 2631) (i := 713) hp h 0x7e9d0ece8c8cd10cfecfba7dab0a50877443a3ea7e44c44758ab2ca06a651448d28cc7977d7b28adc9f492743416451f65065c30b34456c18e801 (by decide +kernel)
  have h := advance (base := 2631) (i := 714) hp h 0xce8c8cd10cfecfbaf6aecab0877443a3e9e144cb2cb23d11b0e31a34e3003088d28dc9f11446cba2aa659f4cb7b28774b168abc1f83f1d0112a6b52c (by decide +kernel)
  have h := advance (base := 2631) (i := 715) hp h 0xaf6aecce8c8cd10cfecfbab0a50877443a3e44cb2cb1ad0ed12772880c1f51f6507d72038d2a6b14452c83da65112a8d58a8423c6b0e9eaa40a2a (by decide +kernel)
  have h := advance (base := 2631) (i := 716) hp h 0xa35d13ce8d10cfecfb425ab0acaa50443a3e44c4475629272ea1621811649751c05979d2a2aa40b26b158ca96214417d (by decide +kernel)
  have h := advance (base := 2631) (i := 717) hp h 0xb1696217d1448cc (by decide +kernel)
  have h := advance (base := 2631) (i := 718) hp h 0xd13ce8ab0a5044c562d10443a5fcfecfb9e1d15a9cb28d14b0e40f58a7e9a650f81447978caadcb26434a40ac65256759a82272358d6b2e (by decide +kernel)
  have h := advance (base := 2631) (i := 719) hp h 0x9f4a35b2cd16c8c708b1aa6112c88071071269eb0ea8d3af3c6877a40701a2a9ea9652764c22fd4c87318af (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section720 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 720, Sat v (unpack (saved i))) :
    ∀ i < 744, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 720) hp h 0xa657660a045b43452c112842 (by decide +kernel)
  have h := advance (base := 2631) (i := 721) hp h 0xb2cd16c8cc369f4b1aafe12c877b0a7086fc12b16fa267725e18809df6cba659e1761af7a8d1183c6d17aff47b0c05a162b5a7701a404838d21dba6b0c7d189eaa2ab0e681248080534 (by decide +kernel)
  have h := advance (base := 2631) (i := 722) hp h 0xd16c8ca35afe6faa3e425d193af3a839ca88a06 (by decide +kernel)
  have h := advance (base := 2631) (i := 723) hp h 0xd16c8cc36a61ac8afe12cb0a6fc6fb12b9dfd1ab24a269f770b773a359f470887e3a63c16c0a8d39f26a7128a7aff72e62b44f83dae22454395161f19143bda24a8aa42a08 (by decide +kernel)
  have h := advance (base := 2631) (i := 724) hp h 0xd1bd16c8cc36b24ac8afe5e0879b0a6fc6fb084a269dfa383b5a8d39f7611b117488287e3c970d2732e455815d9143bda24a8aa42a08 (by decide +kernel)
  have h := advance (base := 2631) (i := 725) hp h 0xb24d1bd16c8cc36b14b28b0ab0ba26d1c16f6ffa653a63a59e087e9eca24174b021a416b9f7a4270b5e2773a289e472c8ab27f0c31d062ca6b84011252c43445b0a0763 (by decide +kernel)
  have h := advance (base := 2631) (i := 726) hp h 0xd1dd1bd16c8c9e1b28ac812c877b01b23b163ae44f16f96283f76288272ba6511245c7058ab58a27f276b0e69e9f1a2acb77741d062ca6b43452c (by decide +kernel)
  have h := advance (base := 2631) (i := 727) hp h 0xd1dd1bd16c8c9e1b28429877b1616f962a653ae8821741a416bd1e45bcb87620a072b8ab0c35e3 (by decide +kernel)
  have h := advance (base := 2631) (i := 728) hp h 0xb24d1fd1bd16c8cc369373a83a78c9429a61ac8afe771a8870526a7106fa882880aff3ca62b39d7608391b1ae2b28a068ab19144f4395167c239b88470a39c3c63cda043993ab917 (by decide +kernel)
  have h := advance (base := 2631) (i := 729) hp h 0xd20d1fd1dd1bd16c8cc36915a616ffac8afe5e07718827106fa0843caaff62b39d7601b115d446839ae22454391f1516 (by decide +kernel)
  have h := advance (base := 2631) (i := 730) hp h 0xd20d1fd1dd1bd16c8cc36915a616ffafe5e077188287e6fbd21b0e3c93ca75945870da8e3a009b0d0273713aff62b47b4882e7a39a2aa2e3bda8a83cae22454391f1516 (by decide +kernel)
  have h := advance (base := 2631) (i := 731) hp h 0xd1fd1dd16c8cc36ab0ae86ff5e0d229cc17476a1b145b0a10c51721707398b6 (by decide +kernel)
  have h := advance (base := 2631) (i := 732) hp h 0xab0d20d1fd1bd16c8cc36a616ffafe12c5e087b771b0c6fc856d23a2e9dfd221747051b111a8dc43a12b6c0761a8d3b8a39a2ab0e710aff0c05a10805a66811dd245 (by decide +kernel)
  have h := advance (base := 2631) (i := 733) hp h 0xd24d20d1fd1d915d1bd16ae8ac86ff9cc00cc8c5e087b7710840604434466c015d4d6adc4340ee1f1c36b0c24552c114844a2e8493863b885611a534248b0ea2aa39 (by decide +kernel)
  have h := advance (base := 2631) (i := 734) hp h 0xd25b2fa61ae812cac86ff705174afe3dd7109cb44f4fb7713a76f96faaffaf607162b98d9dd0104346a843258a51f8b3a0f1b10fc9d8220832258ae252f (by decide +kernel)
  have h := advance (base := 2631) (i := 735) hp h 0xd259ef91eafe567562301a7bb316997719d59cc53bc1f62b44651f6ec15d0ee64fa311b11f37d0432a15a0f3e39d825783252fae2 (by decide +kernel)
  have h := advance (base := 2631) (i := 736) hp h 0xd25b2faffaf6aecac88b356609233233058aa7a38ad27aa935c3b83fb784702c1f2fe51f317664832220ae225852f (by decide +kernel)
  have h := advance (base := 2631) (i := 737) hp h 0xd25aa9a770d7a8f3fb954b0cb0ba29930982a841889d01b81a57f40d948e48b034a7896496894586059058411e011a5143b0afac65be679216233 (by decide +kernel)
  have h := advance (base := 2631) (i := 738) hp h 0xa7f28321677c2a21dd512635 (by decide +kernel)
  have h := advance (base := 2631) (i := 739) hp h 0xd251a515d11e8b445744643b364ac9a51ac7ac60afae66c8ae15bed2a9cfa41982a3ab0b36f98695488bb0ea259d83fb0bfa151a179222faa93e4ab81d39ef5126352a42cf29354f480ae75fc02ca4c (by decide +kernel)
  have h := advance (base := 2631) (i := 740) hp h 0xd25ae6443ae39ef79254253bafe8bf29429378daff930a3f2a02a4b0c5a61da6353149544645124704385caade8199cc42396e3fe (by decide +kernel)
  have h := advance (base := 2631) (i := 741) hp h 0x9a291e96f5e85edd2b13b188982b0b9549d8d2ca5fac76ba0f8446af1adc4340ee5251f3227 (by decide +kernel)
  have h := advance (base := 2631) (i := 742) hp h 0xad3d2644cd287e9613319a670d756c94ed299efd2d36180e8b430177164f62f523434 (by decide +kernel)
  have h := advance (base := 2631) (i := 743) hp h 0xd259e185c91542498da2ead3a315eaa434329aaa15a2ca3436f3e4b0fd2e8803c682b38aacaadf45710b1a5 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section744 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 744, Sat v (unpack (saved i))) :
    ∀ i < 768, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 744) hp h 0x9d43ddad3adfaef9ddafe0e82f84435e85416a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 745) hp h 0x5e8ad33738bfafea836a277c542631443434ac652c51f0e8a6b65c1db7ff9dd4157d1aaa64f8d7301 (by decide +kernel)
  have h := advance (base := 2631) (i := 746) hp h 0xd25ad3a3f364afe3733618b4a838bfd30270331318b31af69cb84576b3e00ba0a1a115d458aae2a64460d312f89dd6240e29fb76e97e5995e79dbb7c6f944344c14a56b18c (by decide +kernel)
  have h := advance (base := 2631) (i := 747) hp h 0xd25358a3fb24364ad39ec9148b4afed32b0e3f89809fb2f6a849cb8458f82795e431a30069977153b62b1d444643424515d52c114 (by decide +kernel)
  have h := advance (base := 2631) (i := 748) hp h 0xd25b2fb208b436180e5f2ad3b24afe9e09143606b378d54162f1d4443446434a5fae46c015d5239cb0f88453e07efa11a7e65c11452c2459fb97e7fb9db4077d0aaa64f8d7301 (by decide +kernel)
  have h := advance (base := 2631) (i := 749) hp h 0xd259cbae8ab3a58adeb31a84aebab4ae143893062152e081b0ca9a3f825388bb0e2300bf95ad2f9dda3f (by decide +kernel)
  have h := advance (base := 2631) (i := 750) hp h 0xd2543b11e13b180087562c1f32077c78da0a5e9372348 (by decide +kernel)
  have h := advance (base := 2631) (i := 751) hp h 0xd25b2f7871d3777ad3a7e2335e477177c8249373052fe5e831734433ba2c9fba31 (by decide +kernel)
  have h := advance (base := 2631) (i := 752) hp h 0xd25af632051fa0a65c66c5c0372348 (by decide +kernel)
  have h := advance (base := 2631) (i := 753) hp h 0xb24914d358f896c2c33220d7a74a7ed37d36512d3852c6416126151e220ab0aa8d2759803c1d2a8dc (by decide +kernel)
  have h := advance (base := 2631) (i := 754) hp h 0x3220d7ae2b240b280ea7e9e08b70c4d37a799cb845243b0a980d385ba615657a8d5203c11ced2a8dc (by decide +kernel)
  have h := advance (base := 2631) (i := 755) hp h 0xd25b2fb1485ba2ea2f98dad35ea9e0a43afe8b3d2fa3fd335f2d348b736681073b3634509a60b25c7d39a5bae1438d3a56596caec9cb5e4ab3ae4a84ac9ab4ae644393022facd4576217924071d31a11073f8aaa5120f11dab0eb1e7c995a2e99dd2a429d9ef2cb96854e277ae763c7ad (by decide +kernel)
  have h := advance (base := 2631) (i := 756) hp h 0xd25a0ab0ab0cb24a58a8f980a2998d9cba7f8f876b63d1b77af45c2b858c28a2a21b162d6351911a515d44f457446ac809cac7755758ae64b43c07967a63a36cd3c33cea337093d130f3a4348961780aff6a24b3 (by decide +kernel)
  have h := advance (base := 2631) (i := 757) hp h 0xb24a580c598d9cb8b496c73b322450a7e5701844603645f2366d37d365120a276e9fbd3ca8d3203c156275518009c1a5457 (by decide +kernel)
  have h := advance (base := 2631) (i := 758) hp h 0xd25b2fa8db120d00ddad33c698c608880a82d2644cd2862231956c5e828777c2a851263518e15f1a9446457ac709c6c875579f (by decide +kernel)
  have h := advance (base := 2631) (i := 759) hp h 0xd251911a515dad35ea0c5a3a3dd44f4574468b4d28acaa50a51ac77eb3219d438a58a0af3444329aa3c617b5be5e836f6c8d2a982b0b954314a9a3fb85baa9d2d (by decide +kernel)
  have h := advance (base := 2631) (i := 760) hp h 0xac6ad35ea0c58b4d3e3ddd3f10b82b880d2644cd287107e932118034456c188982b0b9543fbaa9d2d (by decide +kernel)
  have h := advance (base := 2631) (i := 761) hp h 0xd25b2fb2091498d9e0a2fb14a2ead35eaa43424a3485bd3ba589cbd3da314329aaa15a2ca0f36f3e4b0f0c50bb0d0608d4000343643b438434add11eadf676adc13b38a470af10b7827479120ae09d53c67dd7a07052aa6c744c443d2855954253d2942852c92a056c14e18845c98258ab0b1b39543de9d8a0a673819 (by decide +kernel)
  have h := advance (base := 2631) (i := 762) hp h 0xd25b2f43b43868ea3143442711eadfade676431a2c9cc82443040e8f696b433b11150180a3d6d27119d3af2aff3e364062b27d771334305 (by decide +kernel)
  have h := advance (base := 2631) (i := 763) hp h 0xd25b2fb20514512ad3ac6af25a0771ae15fc2b98e70bd90040f9dc0bea9ca932305cb777b1693f1d7328962a364803a5a4101636a4705ef2331d3 (by decide +kernel)
  have h := advance (base := 2631) (i := 764) hp h 0xaff43851271063c1807adae796b9cc8f7ae454e443 (by decide +kernel)
  have h := advance (base := 2631) (i := 765) hp h 0xd25b2fb20d43ac6ad3b230f1afe62ab14a314323e37c82ec2c963cd445e41cd77ab3151f3349cca0f76a8441b745c58a1b12439faae29d82f67d077d64fb7c305bbb8d9 (by decide +kernel)
  have h := advance (base := 2631) (i := 766) hp h 0xd25b2fb2063c63d0ecb232c98f6a5fa319cc9aaafba58b3129462a77627732836578873913b09754213c443453 (by decide +kernel)
  have h := advance (base := 2631) (i := 767) hp h 0xd25ac6ad3b23427ae1afea3192bd459d3a72aef0e844354fae71507ad8e78f69dc2f82305e825352eae2d4651b5121fc77c24ba82b1298c (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section768 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 768, Sat v (unpack (saved i))) :
    ∀ i < 792, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 768) hp h 0xd25b2f9e1a31d41ad3431432a15a2cb0f91585c42743040eb11d42433a3dd471a515d752457446acaac9ac79ccae6a0f8f69d32c3d4363c7aeae754f2d02a86357927949d89dc9fa959317aff2fe53b699 (by decide +kernel)
  have h := advance (base := 2631) (i := 769) hp h 0xd255e453b3206ad6a2a0a3685e9348 (by decide +kernel)
  have h := advance (base := 2631) (i := 770) hp h 0xd25a0a2c02758a431f9792d36150d608f6eb1f12e5649 (by decide +kernel)
  have h := advance (base := 2631) (i := 771) hp h 0xd25b2fb20ae2a6bb14ad362a7b35311d09641d4a741e98a764135261d1e2d49aff20ad4a2c1b122e098c6eb21a08f2630d668d48a047035 (by decide +kernel)
  have h := advance (base := 2631) (i := 772) hp h 0x28721ab148412e020a5209646565ba46d4730b96eb08f (by decide +kernel)
  have h := advance (base := 2631) (i := 773) hp h 0xd25affb14ac7a9baa5956964b0a5e569f27644253d8a7d4121da24d4c98cb127af7eb20d65652622b9ac9f6a3641e95ea8a2bf3b12ad6c16371db (by decide +kernel)
  have h := advance (base := 2631) (i := 774) hp h 0xd25b14ad384162a1dd49f1d4d4b52c11168d263d4d5e453b6ad6a23688105e934821ca0a352320 (by decide +kernel)
  have h := advance (base := 2631) (i := 775) hp h 0xd25b2f5e453b47bb24ad36ad6a26996b10063685e85e99a6d4135d34833b5eca0a9fa8a73203173522fe9e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 776) hp h 0xd25b2f5e447b53bad3b14a9b00669b841834d41b0aa24d4f5f03518b30c30b95d6b1131ea2d30d9f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 777) hp h 0xd25ac7b06b14b0a9806c6964764d4e21624552052c65611068d263d50aff27669f7eb8a753db1280698cd4c (by decide +kernel)
  have h := advance (base := 2631) (i := 778) hp h 0xd259e18c89e23a6b143a5b0ab0c434a279eea29ac69e7d518414431440e81121db52ca6b (by decide +kernel)
  have h := advance (base := 2631) (i := 779) hp h 0xd25443446005447b141b8afe6c015d47a45c9167c1919d48a2793b3af6f3879a8d2dda0a58c91da65aa53b60ef3a34346357d3af064f38b51fa16af6a3641e3b195ea8a (by decide +kernel)
  have h := advance (base := 2631) (i := 780) hp h 0xd25a2d95ea36a8a3b1 (by decide +kernel)
  have h := advance (base := 2631) (i := 781) hp h 0xd256995e0ac7084b2453d44253bae6ac8283aff16d2a2d54457635b11a5179631c7ea0af5bfd2a6c66ca3c13c0a8d7a6a0a9616cd3a33a43c33d1a33 (by decide +kernel)
  have h := advance (base := 2631) (i := 782) hp h 0xd25b0a980ad3ac7a7f62ad553053042fe30393f317953a36d546ce9acb113467ea77f0af2835bf2a265c6355261e022b (by decide +kernel)
  have h := advance (base := 2631) (i := 783) hp h 0xd25b2fb0ab0c434ad3d48d41a24a29afe62a930a849d07b5d521a5752457a51d53ac7084ac8d567006c12fe2a23172b877654b27b6da96c (by decide +kernel)
  have h := advance (base := 2631) (i := 784) hp h 0xd25b0ab0cb14ad3d48a2962a980d57a6663c6358f19e71a52a2457283a515a20a9 (by decide +kernel)
  have h := advance (base := 2631) (i := 785) hp h 0xd25b2fb20a66af20a963c63549f8e28e42b75a15a34645b02c9a9a4070bf002641d41aa5d48b02b1ba3f9ec8f22a328d99da369ac2965a4 (by decide +kernel)
  have h := advance (base := 2631) (i := 786) hp h 0xd25a9b9db983407434457b2391977daa5ac6ac9a5115dae19d044622fac7b7cae6af60af20f7920a7972635d48409a3f96cd597b52cb2a329d9ee9dd41a95ab10 (by decide +kernel)
  have h := advance (base := 2631) (i := 787) hp h 0xd25b2f94764f6995e0879877afe7e07d37dc7d053b0e63a79db446447d58d48a013d815d6f3a3f3cba0a2dd3a391c3b63b491d7e43d1886 (by decide +kernel)
  have h := advance (base := 2631) (i := 788) hp h 0xd25b2f1a5a9a434ad3d48752457afe62aa3fac99d03d7a0ad5a956834affaf6a7da6b77a51fa7e1d065c8b38a77fb19171e33c44f56f56cac83482f8391704d5b30593b9393003349199eca1615d358a344465f29fe53b33d6b36a93553729eb (by decide +kernel)
  have h := advance (base := 2631) (i := 789) hp h 0xd25b2f70058275244cac6305a513b267733f32d9f82385659ec224aecb075237e865c0af5bd (by decide +kernel)
  have h := advance (base := 2631) (i := 790) hp h 0xd25b2fb200f8657656a67af6ab0ac9a51a5f32c89151e3169544430afae69d0a6ea255bd9283633e065c666a81a8220e98c52eb12ae224b1f951962a5c336aa41a36986b0e95a9dd29d2cb28d54e5a3ae70a97ac (by decide +kernel)
  have h := advance (base := 2631) (i := 791) hp h 0xd2530530430393fab09534436ced5e0e55235412242901e02a8635 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section792 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 792, Sat v (unpack (saved i))) :
    ∀ i < 816, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 792) hp h 0xd25a67af6ae6ab0958443d5f69964f5415232902242a86357921e03976ce3d2 (by decide +kernel)
  have h := advance (base := 2631) (i := 793) hp h 0xd25b2f1a5434d48ad3d41d58752457a3f9fbac9d5c9289a69f5a11a292eb882386174d5d3b591c2dd15d446ac7d60b7c5e753d33f699305 (by decide +kernel)
  have h := advance (base := 2631) (i := 794) hp h 0xd25b7caeeaa45e753d33f3596a90c31d0a6b83340033da4169b30d9f6b2bb198430b95d3 (by decide +kernel)
  have h := advance (base := 2631) (i := 795) hp h 0xd25b2fb209a6a29ad3b07aa462ad62af63169556125e74006a2a41b265413a92909ef2c9aa863c95e7ac2bfae708c0af5bd65c2125231db2246372662ad9f6b2bb196919660820d6 (by decide +kernel)
  have h := advance (base := 2631) (i := 796) hp h 0xd25b2f434b14d48ad3a3f62a1b845cd61a928c83a59ecd589fb589a65144443d639e79db956834affaf6a6b53bb7c1d05e88b333b3516ad78c (by decide +kernel)
  have h := advance (base := 2631) (i := 797) hp h 0xd25b2f53ba833688b3a3f6ad6a29ec5ef5e73585f26a935935a36a9eea27b0a9fe33d3559eb3726b3 (by decide +kernel)
  have h := advance (base := 2631) (i := 798) hp h 0xd25b2f75c8349563d89fb434ad3b24a65ae2a6baffaf6a7da0aafe87962a16f2031d077a51fa7e93044c65c6519d87fb71e56f348d65bbb8d98c88d0305939b2b334a169f6a3430d9fe33d (by decide +kernel)
  have h := advance (base := 2631) (i := 799) hp h 0xd25434a93a3fac69dd9ecae1d66a9b9834079db4049e75e7aa522fb12b1b8d49ee8f36c063c4437afb7cae7af620f54e95a8fcb1097241a409 (by decide +kernel)
  have h := advance (base := 2631) (i := 800) hp h 0xb1b8d49ee942b0ab2c966a27a319e29802fe2a287831728362a53d77669f (by decide +kernel)
  have h := advance (base := 2631) (i := 801) hp h 0x2fc2fe2a28c9188084b0a5ea31728344e56d31c5625e453dd41d48b1118013b131a2490ad5432ca5c78c43867762d2335151ed (by decide +kernel)
  have h := advance (base := 2631) (i := 802) hp h 0xd25ac7084b0ab14ad3a3f1476c1ac89808799ec8de7042f7a849d0d68b2da33d699e78f163cd51 (by decide +kernel)
  have h := advance (base := 2631) (i := 803) hp h 0x1441db6c0a6b9e752c841112 (by decide +kernel)
  have h := advance (base := 2631) (i := 804) hp h 0xd25b2f434d64b14ad3d48ac6afe879677d67b0ab0c980930a849d0d6a443a5f0e8d6b8d98c87032fe23344c3172165625201800f87f4 (by decide +kernel)
  have h := advance (base := 2631) (i := 805) hp h 0xd25b11a2da36a8a3b1 (by decide +kernel)
  have h := advance (base := 2631) (i := 806) hp h 0xd25b2fb0ab0c1b1ac6a3fb248543faa24a293a511a75fd6d43a535a8658b381a5001045c767acd457a49864745107538a842346949d02492365d683b8312604952552380de0ba0dd (by decide +kernel)
  have h := advance (base := 2631) (i := 807) hp h 0xd2575a58975ca5fac7ae44079db404983a9a01000f45ca9b4464410059d0aa5a926ba8c6a4fa4da4b9946a86a3b1b6c0af1ad4ac4abcab847d8a47678d4adca556f92311a1d41d484340ee44ca3f56f09291c17a1801f27e832c0af0f85c552622122b99d9aca3693f16d457a50 (by decide +kernel)
  have h := advance (base := 2631) (i := 808) hp h 0xd2584511384aa3f1bcae240915e91c91daa341a838b10 (by decide +kernel)
  have h := advance (base := 2631) (i := 809) hp h 0xd25b0cac6a11a3fae14048c6231d70243ae2530259a16a3693f64f51faf620f96c9721bc25340915e23091d9dd41a95ab10 (by decide +kernel)
  have h := advance (base := 2631) (i := 810) hp h 0xd254079dbac6ae40e8a3faa5792ae19d022f7d0d71a0b1bc15e91c91daa394164f51faf67f095a972b1040941a (by decide +kernel)
  have h := advance (base := 2631) (i := 811) hp h 0xd25443446ac6afed6ea3fae49fb9d03d7a0ad6face59510ba64460d72956a01af6a7d51fa7e65c82887e5997fb33c30064f7d33a33b61c115e91c91d3b37e48863d13cb7e0 (by decide +kernel)
  have h := advance (base := 2631) (i := 812) hp h 0xaffaf6ad353bb7c6995e730033c (by decide +kernel)
  have h := advance (base := 2631) (i := 813) hp h 0xd25b2fb206a213bad3a7fb04a81b06a83a7eb08b075ef99436d891328b1a36a5ea78c12f131965a419825a062d0a6ae7a5ca369efb0b5c58e4ae19862239dbb0e2355ca8e8470528016435480d481d7a3f2309dd (by decide +kernel)
  have h := advance (base := 2631) (i := 814) hp h 0xd25ad3d41d48d6443462aac6ae1d6cd73ac7ae6d6e9fad749563163144049db77d96cb127925ca6352a38d12cb54eae77afd7554128d81099d102a365269ac22b24bae208152e0a9253464234470 (by decide +kernel)
  have h := advance (base := 2631) (i := 815) hp h 0xd252a31a6a63ae6434af663545738129d955958316792a519dd3979d90af95a3d2a415bdb0e6ce1e022452365c656a81965986a36 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section816 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 816, Sat v (unpack (saved i))) :
    ∀ i < 840, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 816) hp h 0xd25b2fb20ac707662a77dae6ac6b7caf69552c963c7acae708a58929d9dd95a1b261208c0af5bdd779ec6c1677b07aa421265c4001db523a413696372232359efaa895e2bf2ad9f6b2bb199660d6082691266224 (by decide +kernel)
  have h := advance (base := 2631) (i := 817) hp h 0xbbb144ae2118244533 (by decide +kernel)
  have h := advance (base := 2631) (i := 818) hp h 0xd25b2f8799ec00544343462aaf9b07aa4a5fae4ac69d0677a29d798d94828d03057032385cfa55b2b33f32d778aff7e89550af0f84005bd523a4136921a2239f623d47210d0194594900d809ad5d (by decide +kernel)
  have h := advance (base := 2631) (i := 819) hp h 0xd25b2f62e28d290434afe4fed78446443d7a0eea5fae42a33868d93b591c15e1f225322152e523ae20f87e8aff77807132d01030558964f1b27d18389dd (by decide +kernel)
  have h := advance (base := 2631) (i := 820) hp h 0xd25b2fb20446443d7a436afe62a0eea5fae4ac60f83860e87ef7e83b579aa7eaff91c8d94fc77815e1f207132d25301030552e58964fae21b27d18389dd (by decide +kernel)
  have h := advance (base := 2631) (i := 821) hp h 0xd25b2fb205e7ad343462ad7b1d25235a3d7c5416a2a82a83a7eb0798c3738919ecb1278e12f13dae71a67af4570a9a51 (by decide +kernel)
  have h := advance (base := 2631) (i := 822) hp h 0xaffa7daeeb0c53ba7e6a26995e733c3009ecd62 (by decide +kernel)
  have h := advance (base := 2631) (i := 823) hp h 0xd25434ad3d48d41afe62aa3fd640f1d769a69f5a11a293633e0b0c9fa3bfd7d31633c2f6b31affaf63863909ddd7e446d7a3b530091c0ee1f22534fb07101058915e1b2838ae252e (by decide +kernel)
  have h := advance (base := 2631) (i := 824) hp h 0xd25b2f31663eaff62b27a4d377132d064305010824589109a65 (by decide +kernel)
  have h := advance (base := 2631) (i := 825) hp h 0xd25b2fb2077ca7e7ef1cb (by decide +kernel)
  have h := advance (base := 2631) (i := 826) hp h 0xa7eb07b1a965a36986a81 (by decide +kernel)
  have h := advance (base := 2631) (i := 827) hp h 0xd25b0c005443007ad3adca3fa5eae40e803caf16d1ac60016ba6bc6bbaf243b4659db9dda113860aad805e7d8162baff95a95570fb0e9d9093a4156bd829de18595e144799d6d3b598686418c11f (by decide +kernel)
  have h := advance (base := 2631) (i := 828) hp h 0xd25a651b2d7fd48446443d83ad30ef144adca3f0e8a297c1799ac66ef43b86011f11e8641b1941956771aff62b (by decide +kernel)
  have h := advance (base := 2631) (i := 829) hp h 0xd25b2fb20a707994d6d6d58b01045c0641bbaf22bd5fd6d3b1254c91355615b (by decide +kernel)
  have h := advance (base := 2631) (i := 830) hp h 0xd25b2fb20b14d7fd41d48005446443adca5e0e86d9ac6a5b48543e688d84d83a2975cb0aa24d856c09e73a676479e45c58bb11a2d86c9f61276ef7c11e363b2bf2ab2ad9f3b261c44d806559d012 (by decide +kernel)
  have h := advance (base := 2631) (i := 831) hp h 0xd25443ad3d7fd41d48adca3faf16bb9ddd8675f95aa65affa7d14462ba7e79979777c7713002fe5e733c3179fa (by decide +kernel)
  have h := advance (base := 2631) (i := 832) hp h 0xad377c7713063485e9 (by decide +kernel)
  have h := advance (base := 2631) (i := 833) hp h 0xd2551262b62fab0ac9a51adcb2343b438aff0bfaf1d4895aaa39dd4133fa864674b0a11f819abc3142a0a4d96c2900101bc9a65959d0 (by decide +kernel)
  have h := advance (base := 2631) (i := 834) hp h 0xd25b2fb206bf6c1143545b23ad3a8f0efd487c7559a706c514245714e45caca9d4ac9d897719418643dba0a3063735f21d7d88a7ea7d89132295a96c9dd230ae1ac6a5c43b13111f5411bc78b5959a69d0 (by decide +kernel)
  have h := advance (base := 2631) (i := 835) hp h 0xd251d7b0ead50bdad3a93b236d20beafe771941b147772f83225e877ca8298cb122c22949aaa3186496c230abcae1ad1a4dac6a5cadea5413108b44254143b01029011f9a61bc9d0595 (by decide +kernel)
  have h := advance (base := 2631) (i := 836) hp h 0xd25b04a83a7eb07a96a31373a7d9653229ec5f295995a96c2a39dd2cb54eae75fd2c2d8b62f63328d29699d9aca36 (by decide +kernel)
  have h := advance (base := 2631) (i := 837) hp h 0xd25b2f51262b62f633438aff10995a824aa32a89ec2968d12a39aca3628d99d (by decide +kernel)
  have h := advance (base := 2631) (i := 838) hp h 0xd25b14d48d87d41d7fb12ad3a3fac7079afe0a5d8ad8cd8d77c7715e85e72f89dd95a8e8624af2a5a5140c343878310981b2fe3179fa33c7f73005c082034835a (by decide +kernel)
  have h := advance (base := 2631) (i := 839) hp h 0xd25a0a4133dc (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section840 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 840, Sat v (unpack (saved i))) :
    ∀ i < 864, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 840) hp h 0xd25b2fb20d48d87d7fa3f084d8fb12d8ea6558c75f0100929dd3faa4daec17db0aabc3279566745ec4381375125411d378b22f9a69db (by decide +kernel)
  have h := advance (base := 2631) (i := 841) hp h 0xd25b2fb20084a6558c01008a092a4dae7aec17dabc2c23275ec13754153d2902879a656f185a7fb04d82d48d7f9ac980296b0a6339561d39db22f (by decide +kernel)
  have h := advance (base := 2631) (i := 842) hp h 0xd25283a7f2a277c51262bc1faff17d316964b0c9e7a29 (by decide +kernel)
  have h := advance (base := 2631) (i := 843) hp h 0xd25b2fb20a65d41d87d90d7fad3b14ac7079084b0ed91b1298c1430a5a8218556bd9253d62c7731375ec80d32720b17d5ba09258958bb0ab1131ea24a2d30d9f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 844) hp h 0xd25b2f5ec0c30c1b0280da5a27f5e71cf0a6acf5ea2fc0ab5dd606994a29b0c4976059e4a419fe33d30d9f6b2b691b197676270a0038589047a654a50fd (by decide +kernel)
  have h := advance (base := 2631) (i := 845) hp h 0xd25ad30840ef562affad731a62b0bd7737713009ecd94783359320a0a5fd348af235a514820438109 (by decide +kernel)
  have h := advance (base := 2631) (i := 846) hp h 0xd25b2fb200e713169fad3aff0a6a5c32896432296253a6779e732c2335c51d35ef22336a235a419efb086a247c5e7006316438d48b0a51590a1ed (by decide +kernel)
  have h := advance (base := 2631) (i := 847) hp h 0xd25ad3ac7afe08456b56f56d2f6a84d95aec5e431c316b0ab0ca24a29d6d9d06c1d9653d2832872a22e09e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 848) hp h 0xd25b2fd48d7fd87d9353ba3fadc54153daff9ec799b0777c51243810982481b8202a82a2aa52902839a6980407b0a956 (by decide +kernel)
  have h := advance (base := 2631) (i := 849) hp h 0xd25a29b14d41d48d98d7fd90d87d9353ba3f3a553d0efaff7c1956d97b0a980a24a7f188d5477c51263343b11e86085d7642e03afa2745c296a8d58c9ac1b241e11faa5865 (by decide +kernel)
  have h := advance (base := 2631) (i := 850) hp h 0x43b4364384074049dba9bb0c658ade673aa5b12860af69d0abcad168e88b972a4da544090100bf41a58cd908651b211f (by decide +kernel)
  have h := advance (base := 2631) (i := 851) hp h 0x9dbd9aac6512ae11d322f (by decide +kernel)
  have h := advance (base := 2631) (i := 852) hp h 0xd25d48d87d7fd90a3f53ba86b10aff9d4d98d99b0c314541d9b9a6a1129078b2d151243b438ade3863b586411f1b215258908a (by decide +kernel)
  have h := advance (base := 2631) (i := 853) hp h 0xd25b2fb20b0c5e495595413169fa9a71ea5c328d7fae10e75e76a2d82a419d936a22f1d35ef (by decide +kernel)
  have h := advance (base := 2631) (i := 854) hp h 0xd25a775e40e7ad313112f69f5a0a5cae732296443896c5156dad9d8e4a29930b0a9e7a84980a2490a9d0a7f1ed60277c23347c4ac67701602cd6d470046a53ae25d6 (by decide +kernel)
  have h := advance (base := 2631) (i := 855) hp h 0xd25b2fad3d7fb14adcd87d41d48a3fd90b0ed930ef7c1d9c086699d970e7d9eaecad7a7d31a5650bda7e30018377c9ec7997365ec78335932032d5fda11af251443b43810981b8208cdaa586040711e89e188 (by decide +kernel)
  have h := advance (base := 2631) (i := 856) hp h 0xd2543551b51d514d9faf6aeca7fac856856798caf251faeba7bb122c065c66390521b3351fc1fe35a92b92da319d5a363fa3558e831e31a2bc8eb9049de42087541a5e09ee300 (by decide +kernel)
  have h := advance (base := 2631) (i := 857) hp h 0xd25a7f56a188b10b0fd9f17a18318598cac8a2c1b272aaeba3171e9fb90aa24b0c1eda2921dda043b43811f11e10986085d81b93ba277005e08658763b63a3 (by decide +kernel)
  have h := advance (base := 2631) (i := 858) hp h 0x41eaa58203005e08759de (by decide +kernel)
  have h := advance (base := 2631) (i := 859) hp h 0xd2543643843b431b00add10911f183af5864aa4400a4143eda28a318d12786cb2b73035932da119db407873aa55e0820300 (by decide +kernel)
  have h := advance (base := 2631) (i := 860) hp h 0xd25d9f17ab10b0f31ab31af6aeca7da651b2a7e5e6569ac8565aeb8a6da189eb0c41689cda351f51951465caf221b2b61f99289d09db4078fe873aa54095e041a3009ee (by decide +kernel)
  have h := advance (base := 2631) (i := 861) hp h 0x359355864a3611f43b51f37166c (by decide +kernel)
  have h := advance (base := 2631) (i := 862) hp h 0xd25b2f9d5af6a8d320a6544fac83de31eda58096633b551f700438305109824 (by decide +kernel)
  have h := advance (base := 2631) (i := 863) hp h 0xd25b2f809663affaf6a8d320aa43b5add51f0e562b4007d678330528c8aa8242c19e46768e36ff438cd9 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section864 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 864, Sat v (unpack (saved i))) :
    ∀ i < 888, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 864) hp h 0xd25b2f91398ca0a17ab0f441b31af6aeca7d31a1f056ea8d3201b2a2ca7eac857056777caeb736a7b8a122064607918b18a74234ea313c170430b22ada6a2da41726da73599ec8643001a611f69945743b87351f5149d965c64faf28e35bf209b0c46d70ca290163d29d07584843cb09c8fe0cc (by decide +kernel)
  have h := advance (base := 2631) (i := 865) hp h 0xd25b31affa7db0eb0f62ba7ea2c77c183569a3172aac8aeb17a1330edda8b12728da49e09cb3f8a2f8f83e09fba111b13171a52fe4576998763a33ce7098852713c02bb7585fd09c0cc (by decide +kernel)
  have h := advance (base := 2631) (i := 866) hp h 0xd253ce16d16cd9f70945772a5e0885271a51afba04b0f2bba2c8e21e1a31b0c0a990a3c0a291ed94f75821d87f09c42ea249cb8278f810c0cc43848451f01664f46dacf (by decide +kernel)
  have h := advance (base := 2631) (i := 867) hp h 0x700b0a1b1daaa2fa24d6d8eb2b8af226f51470443b3c311e85d (by decide +kernel)
  have h := advance (base := 2631) (i := 868) hp h 0xd258636feaeb55da0a7eb11f3a13a3affaec43b70c62b09251951b51d51f51451577158c64faf28748732091fc1fe1f992b92d9289dda369db8e88e4b0ea8840d3a8dab (by decide +kernel)
  have h := advance (base := 2631) (i := 869) hp h 0xd25b2faeba0a947a2d2f63a170cdab9fe33d355a36a03b0fa2cdac3ce7098852713b42bb8648e411f9db43b92851951f1f964f209 (by decide +kernel)
  have h := advance (base := 2631) (i := 870) hp h 0x771b0e44f1b2ac84bf7003b6734dad0ed4a051514c03f43b2bbadd11f2717e18653ce86335533d9feb0a1b1a2711e85d (by decide +kernel)
  have h := advance (base := 2631) (i := 871) hp h 0xd25b2f10982482087db2d5e210e30f82f (by decide +kernel)
  have h := advance (base := 2631) (i := 872) hp h 0xd25a41d9f44faf6aecb0f31a092a2c58ca651b2988dae300daf9ec438b0251f514515af21eb8eb20331e65130d9f6b2b73035933f8e4b0a317a242fe9e0 (by decide +kernel)
  have h := advance (base := 2631) (i := 873) hp h 0xd25d9faf6b0f31aa2c300a31daf43851f514515af28e3b0a31790a2fe1ed9e221da276639ee35a (by decide +kernel)
  have h := advance (base := 2631) (i := 874) hp h 0xd2551d51f51431d64faf2a7b2098eb1fe92d9d52bc90498a (by decide +kernel)
  have h := advance (base := 2631) (i := 875) hp h 0xd25b12348d9f72a44fb0faf6aecac8087567a2c092aeb441a3158cac7a651b22f62fa3a33a170ca7bdb09d9428db1699700d6ddb243b43611fadd8643b538ba169f38817db8de3c314785d11e (by decide +kernel)
  have h := advance (base := 2631) (i := 876) hp h 0xd25ab0b24d9f538438436adeadd7db11f1b258b589b11d6db0aa2da249ef9cb7558278f809c10c1500c48b73613015e0ae326f4412b854b (by decide +kernel)
  have h := advance (base := 2631) (i := 877) hp h 0xd25b2f16c55d16d702700aeba3fb243c17364573b83b5d9f0875e0441afb873079704864883db443b51f51451564faf21f0acf20922046d70c0163d24843973cb8e6b0ca299d07588fe09c0cc (by decide +kernel)
  have h := advance (base := 2631) (i := 878) hp h 0x51551f1f0220663 (by decide +kernel)
  have h := advance (base := 2631) (i := 879) hp h 0xd25b2f73644f72ab0f31aaf6aecac856f09256da2ca3156bdb3913a0aa8d320352db53003059ec824359db64386761099e7a65a29589b0c (by decide +kernel)
  have h := advance (base := 2631) (i := 880) hp h 0xd25a29a659e775c8f1764b0a14f45ca2454b58ba75b1131e26da2d5e29f630d (by decide +kernel)
  have h := advance (base := 2631) (i := 881) hp h 0xd25b2fa8d320b02b14d9f4384363b5add7d6305824109676a651549e0db8b0c58908aae72b7554 (by decide +kernel)
  have h := advance (base := 2631) (i := 882) hp h 0xd25a65154a0a58c44555555755645c08a7beae72bd2ba1e27afb11b0e683a2da5bd824381855150eca6244c56f0923488008a4aec52053d88e7eb321a6e65769a62a32f77d5a233f2f70a9a29a84a519d09d145732cb2a78cb1713b7641a59e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 883) hp h 0xd25b2fb02733436addaf5db9a0adba0fd80d80b57444c16f6fc7d63a33b6 (by decide +kernel)
  have h := advance (base := 2631) (i := 884) hp h 0xd25436b0fb31af631aadda2ca31dbb9ec99930019234a28b4df1b21912bb06a54b01015058b8f8d6d9cba24b0a589 (by decide +kernel)
  have h := advance (base := 2631) (i := 885) hp h 0xd25b2fb2021e80ab0eb0f731192a152491ee9ec1b29106e9d6da3658b92d1fe22024b8b3327b1228b2769132bb88d15b1e131a1bb30045c16c435a620ec (by decide +kernel)
  have h := advance (base := 2631) (i := 886) hp h 0xd25ace010092b2ba4f44f44cac47310f46faaf32039dc75eb0fa2c99945c76738150a (by decide +kernel)
  have h := advance (base := 2631) (i := 887) hp h 0xd25af564f0f444c56d56c2f83988e7b0f31aa2c3009ec65130d31e8eb41e41c346aa5b12359b1b5fd7348f30960cb (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section888 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 888, Sat v (unpack (saved i))) :
    ∀ i < 912, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 888) hp h 0xd259f67cc9a7dbfaf420316cac89d545210319b2281531ef9042da913b1258c1b38eb41eaa599a41a420 (by decide +kernel)
  have h := advance (base := 2631) (i := 889) hp h 0xd2592da2da41a43b1440f1feb114008e77ae2bd6d38e3b0fa5eb0ab0ca2c443a29a3155690a1571918029949648f162626320b1e568d51f082a5a0cb4995fd038a8d0473af4a5936203 (by decide +kernel)
  have h := advance (base := 2631) (i := 890) hp h 0xa36aecb021ebdc0dbe (by decide +kernel)
  have h := advance (base := 2631) (i := 891) hp h 0xd25096082aaaaf2ac6b19b07aa3b2c73356944c07b6910e89668f38e88ad16f26644363ca88b1027693e54b51951d5158d33b51f91fe1f06bfa8d92892d5573a888e407dc2a318e4b0aa2490a98d157191 (by decide +kernel)
  have h := advance (base := 2631) (i := 892) hp h 0xd25adcb0ea86b10b0fd9faffaf6441a2c62b9d4da9db7134dbcac651f51451d5150fcaf254bdbd999b02aa41ebdc1dc2b2bb198f314f354998627a2b99bdc3a5a0cb4845fd47aa8db123b591393e1f08782032669e04a5691a24047b0a038497 (by decide +kernel)
  have h := advance (base := 2631) (i := 893) hp h 0xd25ac856cb0faeb2f88e739e9dd3419dc3d292ba3fa4370c1fc9e120964f2fe3013179ef8e2aa93fb (by decide +kernel)
  have h := advance (base := 2631) (i := 894) hp h 0xd25b2fb20ad3d9f4f35d82520014d3af7b2383fabd0205124b0a8fa4e49f53553450179a260248a2db0fa3aa2cb2b9ecb19843 (by decide +kernel)
  have h := advance (base := 2631) (i := 895) hp h 0xd25b2fb2052cac54af252dc647aa6eaee88e49db125159131f0 (by decide +kernel)
  have h := advance (base := 2631) (i := 896) hp h 0xd25b2fb20abdac5dc7438434436a5b6556826814e2b11b0e891a2da6ed824d34fc62c (by decide +kernel)
  have h := advance (base := 2631) (i := 897) hp h 0xd25b2fb2052c51f03a04e7ef4af4a5ab92527d1dc647a5e5aeeae349d51551b1f04da1fc913b0192bb129dd88e75fdc4 (by decide +kernel)
  have h := advance (base := 2631) (i := 898) hp h 0xd25438434436abda5b63badd6556811cc4e031ab0f4d3308a2cae39f2dc4b24 (by decide +kernel)
  have h := advance (base := 2631) (i := 899) hp h 0xd25b2fb20abd03a00104edc8ac10577164e2dca52c4af5d8020a4fac4dc9 (by decide +kernel)
  have h := advance (base := 2631) (i := 900) hp h 0xd25b2f51451f49d4a54a8aee47ad9faf7b23a9a8034b068a5345355364f7a299944f8a0aa8d3af8777da7d72033b9a6b88852c2482094afb0f260a2ca2d9eca3a843b2bb19 (by decide +kernel)
  have h := advance (base := 2631) (i := 901) hp h 0xdcb0630701cddcc43443663b62badda754d34df26d (by decide +kernel)
  have h := advance (base := 2631) (i := 902) hp h 0xd25b2fb2052052caf74a54af4b0a675d883f43a7ef00188f020071 (by decide +kernel)
  have h := advance (base := 2631) (i := 903) hp h 0xd25ac002447a4d3d9fb24b044e3dce438434436a5badc62c65e6814d7285b0f2aaa2c9f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 904) hp h 0xd25b2fb2051553553452c49f49d2484afaeea88b0f25247a06fa2c260d9f06ea2db233a8a3a501b2b79ab199ec843 (by decide +kernel)
  have h := advance (base := 2631) (i := 905) hp h 0xd25b2fb20abddcfdcb0637b3a744dadcd070abf4b0dd043443663b62badda754d34df26d (by decide +kernel)
  have h := advance (base := 2631) (i := 906) hp h 0xac652051552c4394ac4a549d03da6b001aee01420347a877d9f233a9a24575a (by decide +kernel)
  have h := advance (base := 2631) (i := 907) hp h 0xd25b2fb204f3ab94af0687efa7e4e30620637b3a744dadd243443663badd655a754dfaff26d62b4d3 (by decide +kernel)
  have h := advance (base := 2631) (i := 908) hp h 0xdd3dd1 (by decide +kernel)
  have h := advance (base := 2631) (i := 909) hp h 0xd25b2fb2052007b52c56f4af21a252 (by decide +kernel)
  have h := advance (base := 2631) (i := 910) hp h 0xd25dd5438434a5badc62c6814d7b0eb0f723a2c2859f22aa (by decide +kernel)
  have h := advance (base := 2631) (i := 911) hp h 0xd25b2fb20ac652051f07bb040404adaf65624c44c356d328962346219b15a2d23bb269f3 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section912 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 912, Sat v (unpack (saved i))) :
    ∀ i < 936, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 912) hp h 0xd25b2fb20716328964a61b1544cb2656d2863462aba2d9f3 (by decide +kernel)
  have h := advance (base := 2631) (i := 913) hp h 0xd25dd4aba05d04146a0a7d9fb01b24b04a9a4da4c4623b0ca29dd61e2dd743843b43468eadc62c62b8600614d74d6aff8c94eddd810917d710b0f2bba2c2aa9f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 914) hp h 0xd25b2fb200a74d4d9faffb24b04a9a9544c4b0ca2906005f04a04905e04104003d62c51243b68e86000cc1f56c4c30582853289640643447b0a2c6d99f2a5e2aa4b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 915) hp h 0xd25b2fad35ecb06b24b234b277277178177c53d6a56a493735272e44379734634444f0e86c4144a2da2c824a65a3a9f267875fb2b3089ecb1931a96656217d (by decide +kernel)
  have h := advance (base := 2631) (i := 916) hp h 0xd25b2fb20ad9a9a68e03975a06504706bb0c4a180da29adc860ddb35147a47e6b2a6e441891ac74b48c97d426da7554b4b85ff8f102c7ec06a (by decide +kernel)
  have h := advance (base := 2631) (i := 917) hp h 0xd25a7c87826dae387487a9e1a75048a3f54b0419ec9dd4b80e5b028e88f34b97ed445655dc4 (by decide +kernel)
  have h := advance (base := 2631) (i := 918) hp h 0xd25b2fb20a319dd3a5acf4410484b289162b75f878afba7e4c3dc420177c56227588b88d80244f54bb0ad6d191150a248f89cb (by decide +kernel)
  have h := advance (base := 2631) (i := 919) hp h 0xd25b2fb20041af5dda04003dddcd9f47aa6eae38748914414c3ddd7d6ddea2cb0f58a710010af606a (by decide +kernel)
  have h := advance (base := 2631) (i := 920) hp h 0xd25b2fb20ad3ddbb24b044d34b28b335d32777c53d1380c330c443a650d60bd7a46c79f2a2cb0f58a5fc010af2064 (by decide +kernel)
  have h := advance (base := 2631) (i := 921) hp h 0xd25b01b24ad9a9a68e4b903975a047b0c03da29adc860de047aae387f26f4419f22b8555a2c2bab0f (by decide +kernel)
  have h := advance (base := 2631) (i := 922) hp h 0xd25b2fb2043843b434436add46addf0674df4e0066ddaabc674de1d9f47aa6eae326d878891a759e14e2a3f6559dddc48e8 (by decide +kernel)
  have h := advance (base := 2631) (i := 923) hp h 0xd25b2fb2004106aac607baf60e85624434c3891a6e4b247a53dd9f77cb04 (by decide +kernel)
  have h := advance (base := 2631) (i := 924) hp h 0xd25b2fb01b23b0403eac6641ac41eb4e34ac4adadc51451d51b5201daaf24a58c97d12039474bf2383ac1fe1fc70892d92b94aa3a9dd23a8e81eeb0e910 (by decide +kernel)
  have h := advance (base := 2631) (i := 925) hp h 0xd25b2fb2003dadcde2ac651251b5155144ac0e8af21da44354b5177c72a58e14b85ff02ca4fac450cde3de4d9f47a085a6e8748914e251f4a52091f01fc91392bb129dd88e8e8dc4 (by decide +kernel)
  have h := advance (base := 2631) (i := 926) hp h 0xab9de5dd9 (by decide +kernel)
  have h := advance (base := 2631) (i := 927) hp h 0xd25b2fb20434c1f716adc62b62c44fa7e4d7aff183710b0eb0f723a2c2859f22aa (by decide +kernel)
  have h := advance (base := 2631) (i := 928) hp h 0x5d041aee04000101447ad9fb24de751f07baf6562 (by decide +kernel)
  have h := advance (base := 2631) (i := 929) hp h 0xd25b2fb20aee688afe47aa6ad9f4b0b24b23de7ac652053552c4ac4a54a8a6b2037d18031d09478778a92383a83ab260a88399a2da03a3a (by decide +kernel)
  have h := advance (base := 2631) (i := 930) hp h 0xd25b2fb20716a7e4da063de84e3de94d349d51563b436a75add26d4df (by decide +kernel)
  have h := advance (base := 2631) (i := 931) hp h 0xd25a9a68eaf5623b0ca29860ddb47aafc87426d7d43af3a838aa88a156249dd (by decide +kernel)
  have h := advance (base := 2631) (i := 932) hp h 0xd25b2fb20044056716a7e4c404f04e6d9a74dea03dadc4b9de5a6517b14caffa75af262b51463f43b436add0fdaf580ddebd9f47a47dae387428cdc42d0624a159dd (by decide +kernel)
  have h := advance (base := 2631) (i := 933) hp h 0xdecde6 (by decide +kernel)
  have h := advance (base := 2631) (i := 934) hp h 0xd25b2fb20438434c1fb04adc62c0614d74d68c94ed10918517d56d328962346286b15a2d2abb269f3 (by decide +kernel)
  have h := advance (base := 2631) (i := 935) hp h 0xd25b2fabab23b0405ddeeac652051251f5265254ac4ad21249faf62021db9378d96bf8ce3ac2386cba9e22b2298dc9ac9aa23aa3a41521895a986b0e (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section936 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 936, Sat v (unpack (saved i))) :
    ∀ i < 960, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 936) hp h 0xd25b2fb20a7832861600bb23b04937034a4d4ed67810918556d4c6346344a2da2ca3a9ecb2b966b19 (by decide +kernel)
  have h := advance (base := 2631) (i := 937) hp h 0xd25b2f51262c62badc00bb24b2343843cc1faffdf048b17d613614109b0ea88b0fb118243a8a2ca2d797868a3a2a812398628718c56f (by decide +kernel)
  have h := advance (base := 2631) (i := 938) hp h 0xd25ded03f03e00b048ae3087d9fa9a623b0ca29def03dadcdf1772771de09379e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 939) hp h 0x51200343662b438adda5c46a1310a7049d9fdf1 (by decide +kernel)
  have h := advance (base := 2631) (i := 940) hp h 0xd25ad35ec5e8a5c131b24a9a69a6996a75e4623937b0ca299e7352344a2c6249f231a308 (by decide +kernel)
  have h := advance (base := 2631) (i := 941) hp h 0xd25b2fb202777b35ffa9a02caf206a8e2af67ecb0c5e48f1a2947d9948a8 (by decide +kernel)
  have h := advance (base := 2631) (i := 942) hp h 0xd25ae714f0f468ea9a8e216fadfb0c7d4a293a8860a883af8e838a9dda15 (by decide +kernel)
  have h := advance (base := 2631) (i := 943) hp h 0xd25b2fb2043843b80d003007049abab23a9aa5c68e46daf5623131b0c891a29df58603515c580edf447a47d8748a828c47e28e4c857444cdf654b54f2bb2d0624a159dd (by decide +kernel)
  have h := advance (base := 2631) (i := 944) hp h 0xd2504103bdf3b24b0477c4c406bdf7ac652007b4ad56c7fe218a2c23a9f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 945) hp h 0xd25b2fb2043843643bb01b24446a5cadd68e1314df8608919374e26554e00670664ed109a65154555b29dba32030b82c67d9f2a2cb0f58a2ba08aae7 (by decide +kernel)
  have h := advance (base := 2631) (i := 946) hp h 0xd25b2fb01b23b04ad9a9a03b049486039623053b0cb0ba29603df84e3df9ac652051d51551b4ac4ad4a51eb1ed2032339476fe93c3ac238a9e7081fc1fe94a92b92d23a415a3a1ee624910b0e (by decide +kernel)
  have h := advance (base := 2631) (i := 947) hp h 0xd25b2f87d8788249e71098f114f (by decide +kernel)
  have h := advance (base := 2631) (i := 948) hp h 0xd25b2fb20a5e008b14d9fabaa5cade44347a0851319d0dfb8918952014bf48b802ac844f19115060202c06aaf67f06138f8b0fa31a2c (by decide +kernel)
  have h := advance (base := 2631) (i := 949) hp h 0xd25b2fb20ac6a5c007049d9faba43413147d47aaf5891874a7e5e6dfc54b54fa7527526ddc420162480d9dd28ca152d0 (by decide +kernel)
  have h := advance (base := 2631) (i := 950) hp h 0xd25b2fb20623a84d9f6169d85e588bdc46249dd432a3fa0f9cc (by decide +kernel)
  have h := advance (base := 2631) (i := 951) hp h 0xd25b2fb206160494c3d9f47aabaaf5873874dfeb0ca29041dfd43851f07baf6562 (by decide +kernel)
  have h := advance (base := 2631) (i := 952) hp h 0xadd65565eaf54dfdc42f8873878624dfe9e13fab0a (by decide +kernel)
  have h := advance (base := 2631) (i := 953) hp h 0x7d52039e71eba74b018f1b14 (by decide +kernel)
  have h := advance (base := 2631) (i := 954) hp h 0xd25b2fa66af2add1ca436a6eafb51951de019479362382331fc1f01fe1e792b91392da31b128f85fd88e9cb485dc4a968f2a3693e9212341f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 955) hp h 0xd25b2fb2004903bdfad9f47aa6e891a7e48bdff4e24e3e004364a5ac651451951551b4ace029281f92522384af94752c203a6b (by decide +kernel)
  have h := advance (base := 2631) (i := 956) hp h 0xd2577253a47aac6a5c131b24b04a9a0065ec5e46a262343b7815e8b0c68ea29860352344a2c6249f231a308 (by decide +kernel)
  have h := advance (base := 2631) (i := 957) hp h 0xd25b2f26d87da758244b710914f (by decide +kernel)
  have h := advance (base := 2631) (i := 958) hp h 0xd25b2fb2043b436438007aeb736b04a9a68eadda5cadf77c62353db0c131a29891860df5e04874e057d43af3a838aa88a156249dd (by decide +kernel)
  have h := advance (base := 2631) (i := 959) hp h 0xd2521823a9f2a2c7fe (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section960 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 960, Sat v (unpack (saved i))) :
    ∀ i < 984, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 960) hp h 0xb24b04ad903f77c03905a44fac803ee06ac651f5204adaf6e075e88a147ab0fa6e88c (by decide +kernel)
  have h := advance (base := 2631) (i := 961) hp h 0xe058788f19e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 962) hp h 0xd2543843443bb0c007b14d9fa5cadea2902508547d47a1319d000b895ac8e0916c72a8ac86011e1801b156209258adc4 (by decide +kernel)
  have h := advance (base := 2631) (i := 963) hp h 0xd25b2fb20df2e0303faddaf503bdf300be08d9f08747d47aa6eafb87487389148bdfeb0ca299d0895e0aac651f4ac20b20f8022338ac9e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 964) hp h 0xd25b2fb207ef328049b24b04a670f865c46aa5f5be4434b534453da2c2859f22aa (by decide +kernel)
  have h := advance (base := 2631) (i := 965) hp h 0xaff88fab620a56283f43852c44c11216f (by decide +kernel)
  have h := advance (base := 2631) (i := 966) hp h 0xd25b2f80372e352affaf6aecad7a7db24b2320c32034449aa2c6240339f2a8831a3a83084892fb30060e9ec8d975216bc8aab009a44c567334a16a3ab2bb198f30cb5fda752bb26d2aa69a7724b3c1f5124b551f6361444a81db112a6b4ae (by decide +kernel)
  have h := advance (base := 2631) (i := 967) hp h 0xd25b2f46aaecab6040b24b040f465c65044c5be092e0e6615c18b3138a6558ab0f31aa2c3089f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 968) hp h 0xd25b2f937ab6040af7b23b04a9a67543865c623b0ca299e7e0c2364c3831888e0d5a169e53b465443e0f7d77da2092038d9a6b144d6b52c118684534535248260b0fa2da2ca3a9ecb2b843b19 (by decide +kernel)
  have h := advance (base := 2631) (i := 969) hp h 0xd25afe4b203ca9a62a623b0ca29040e1087764f3a8acfaf37d1a8846d6248039dd994a153af38a (by decide +kernel)
  have h := advance (base := 2631) (i := 970) hp h 0xd25b2fb2054b5aab01b23616a660ec63c641635a622775b15b28c96fe1302ba2bd4b2b0fb1187aa2ca2d9eca3a8f3b2bb19 (by decide +kernel)
  have h := advance (base := 2631) (i := 971) hp h 0xd25b2fb20a6eaeeae3b23a9a89146344162348bac7ae64b55a56358c9e12ae7a752b854f26d26f94793c94a2a8a9e2aa2d02bba15624415 (by decide +kernel)
  have h := advance (base := 2631) (i := 972) hp h 0xd254a721a4aa0da22c61e (by decide +kernel)
  have h := advance (base := 2631) (i := 973) hp h 0xd25b2fb207ef328616962b04a67034b15b1748d46a046b26b2a6849d15d8252475256e1465c0f85bfa5f3464434b5a2d53d9f32862ab (by decide +kernel)
  have h := advance (base := 2631) (i := 974) hp h 0xd25b2fb20add4a74a6002616b24b23b04a9a43b202212af67ec954937613614b0cb0eb0fb11a29a2ca2d9e79f2a3a8f1b2b986691218e072344719ec8d00b52661db0cb21a98cb125fdaf22bb5142aa636 (by decide +kernel)
  have h := advance (base := 2631) (i := 975) hp h 0xd25b2faffa6e88f6135bab0f46aa2c1ca7da9f28d979fd6b4b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 976) hp h 0x5c1b0466165ce0e5be (by decide +kernel)
  have h := advance (base := 2631) (i := 977) hp h 0xd25b2fb20937ab643bb24a9a675623b0ca299e7e16656e175e45a153b4654430710205d8e1846a7da2038d9a6bd6b52c684 (by decide +kernel)
  have h := advance (base := 2631) (i := 978) hp h 0xd25b2fab6047a9a438694623b0ca2903ce13afe62a47ae114b204b05a736e1548be198773a78c93a8635a88aef79f6136244b5af6ac751f44664f6ec7d19199dd3afa1538a (by decide +kernel)
  have h := advance (base := 2631) (i := 979) hp h 0xd25b2fb20a78891328616962008ad3b23b0493713112f48cb15b176a2a5c6d6b2a5e84386757b39d134432fa2cd0b3734c456d346a2da3ab2b910b199669ec2341ee51562a78e5a213d0a91a6a51457 (by decide +kernel)
  have h := advance (base := 2631) (i := 980) hp h 0xd25514435af6af251f5fc0e6b0f31adc4a2c308b249f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 981) hp h 0xd25b2f04969a12cab6b24b040864386a25e805504ae1b48b69f0bd5e4e0e6a75ec06e35d30c503e1c62a5a146579f9f2a2cb0fc8e5fc020ae7051 (by decide +kernel)
  have h := advance (base := 2631) (i := 982) hp h 0x69f6a7a7e5e46a2e0e5e8 (by decide +kernel)
  have h := advance (base := 2631) (i := 983) hp h 0xd2548b026b24b23e1e4b3aff77761461349eb11b0ea88b0fa2d3a8a2ca3a9f2b2b9868ad007ac753d6bf2852a32aa9ec63680a1db46d20d5ba (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section984 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 984, Sat v (unpack (saved i))) :
    ∀ i < 1008, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 984) hp h 0xd25b2fb207ef616962b25b04a67034b179ce48d46a051046b2a6d66849d15d825248c32f7b3a664654751e62562cce1465c5be5c02853485a291362a1f04a0 (by decide +kernel)
  have h := advance (base := 2631) (i := 985) hp h 0xd25e20053047b24a9a48b44643b6230bdb0ca299e7e1f27653b5e469aaece1d059020c8eb0f31aa2c3089f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 986) hp h 0x47ae1ae2048b053446e219373a8699a8853b613aff (by decide +kernel)
  have h := advance (base := 2631) (i := 987) hp h 0xd25af546a650201b24a9a8740b187f88187826da5a9f2a75623a2cb0cb0fa295fc8e79e70cb9dc8f1a43b159f3b26 (by decide +kernel)
  have h := advance (base := 2631) (i := 988) hp h 0xd2587a26d203b01b23a751eb5aa5b25b11e52bd2bab11b0fa2da2ca3a9ecb2b8f3b19 (by decide +kernel)
  have h := advance (base := 2631) (i := 989) hp h 0xd25b2f9366756fe60a93c947b01b23238a57a9e3ac4866415af1f07080c901691394ab126d408b5cf47123a1ee00643851d51b1fe1fc92d92ba3a415910624b0e (by decide +kernel)
  have h := advance (base := 2631) (i := 990) hp h 0xd2549e4a0771b01a9aab65afad301647d0028a8438514af28e2b0ca29994e25a8f3af8f1a8d4855fd (by decide +kernel)
  have h := advance (base := 2631) (i := 991) hp h 0xd25b2fb23a9a621e0b623a84b0ca29ad9039e22aeeae3ad346344102747dac70428a8ae66619945a5e23e24947e266356368cd2a893c6fe3aca9ea627080ec94a5aa2aaae72bb54f6242d0415a15 (by decide +kernel)
  have h := advance (base := 2631) (i := 992) hp h 0xd25b2f9647648f1263af21e563c20346a61d21c5c25c535180d0b120b0cb0a05ba4845fc5fdb0fb12a2c9139a01f0b240ed14c45bd9fdc447aae3 (by decide +kernel)
  have h := advance (base := 2631) (i := 993) hp h 0xd25a7c87887a26db14aeeae38738749e1a75463a3f5aa9ec8b0b02adb49103904768de289e7a29b0cdfe2b76415b0 (by decide +kernel)
  have h := advance (base := 2631) (i := 994) hp h 0x8f13afa8d4855fd (by decide +kernel)
  have h := advance (base := 2631) (i := 995) hp h 0xd254a0b14ab6acfadd438ae146d0e651451baf2e2a99421d1ede02470a535ca5cbdfeb0a24590a5d4a31b0fa2c (by decide +kernel)
  have h := advance (base := 2631) (i := 996) hp h 0xd25b2fb20af20ec63ca11a625ffaeb7004bf0eb130699afb8739db8e4b0a63d02c059aec88d88cd6db0fa24a2c9cba318f8 (by decide +kernel)
  have h := advance (base := 2631) (i := 997) hp h 0xd25b2fa78947936d9f5e502747a042aeeafbae364f4639d0441ac7ae65a5e2b6356372a22a8e2c5aaa732b82c1641623a0a5b05b32d52db2712a32af942951b2d (by decide +kernel)
  have h := advance (base := 2631) (i := 998) hp h 0xd25b2fadc4a2ad7d9fab69475e00e81f9438ae1ae3443238514dc4079af25fc01602a470ab55ca5cbe2ddfea29b0c (by decide +kernel)
  have h := advance (base := 2631) (i := 999) hp h 0xd25b2fb20e0bab6438e27d9f47d47a027a6eaeeae304289146344148bac7ae65a5e29947e2d64f928a11a29acfb0c46d88baece2e6352a82ce5adaf20ec8e32b7a625b0aeb70070216c4bf8738d18d80599d9730735020a4121e21fa361e81ee900910257b0e52f5d4ae2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1000) hp h 0xd25b2fb20adc49e026002ab6b01b040e877c48643844351453daf27b00c95ffe220bd03548b61a3276a75ec (by decide +kernel)
  have h := advance (base := 2631) (i := 1001) hp h 0xd25b2fb205d8020059250051e11 (by decide +kernel)
  have h := advance (base := 2631) (i := 1002) hp h 0xd25b2fb2048b88f7ec0260bd7764a65ffb31aec6d6e2203561a661e316844aea6b1d02038b346a5c1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1003) hp h 0xd25b2fb2047aab5ab4ab6b24b23b04a9a623621438b0ca84a29e220220350385dc860626a8fb17877a9e61ae3062ae327ef327616a6703446aa4e5010466842525c16614a75255262121ce22922b1db9aa9ac6364159f2a3a6242aab0e285986 (by decide +kernel)
  have h := advance (base := 2631) (i := 1004) hp h 0xd25af546a64f650803ab5b24a9a8740b126d88187f623a759f2b0ca2ca29b0f9945fc8e70cb9dc8f1a43b159f3b26 (by decide +kernel)
  have h := advance (base := 2631) (i := 1005) hp h 0xd2593787a26d203b01b239e7a75a6b1eb5aa4ae5b25b11e52bd2ba8f1b11b0f684a2da2ca3a9ecb2b843b19 (by decide +kernel)
  have h := advance (base := 2631) (i := 1006) hp h 0xd25b2fab5b23a9a623b0ca29e33aeeae3ad346344147d027ac78a8042ae65a5661e34e35947e266356362a88c96fe93c3aca62a9e7080ec94a5aa2aaae72bb54f6242d0415a15 (by decide +kernel)
  have h := advance (base := 2631) (i := 1007) hp h 0xaf24b7de0 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1008 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1008, Sat v (unpack (saved i))) :
    ∀ i < 1032, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1008) hp h 0xd25b2f77c77277747aadcb245e85e44d3e0e7815ec80d0fda6514fe3706401058ab0f31aa2c3089f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1009) hp h 0xd25b2fb20a7e48b47a019adcb24b234650bd5ffe385a25a1aff65561320bb0ea88b0f3a8a2c7979f2df3614b11a2da3ab2b9868072852aa2a34b59ec14473317d44f562 (by decide +kernel)
  have h := advance (base := 2631) (i := 1010) hp h 0xd2577c47a1cab244a55ec7813525e8344a2c6249f230831a2755e4de04b7a5e44353d131a5c4384ad520e07 (by decide +kernel)
  have h := advance (base := 2631) (i := 1011) hp h 0xd25b2fb20adcb23b041ca46a4a5e39a78716327328616937a6144ca56034a4d4ed489e3a51243810967818556d346a2da3ab2bb199669eca2c34456c (by decide +kernel)
  have h := advance (base := 2631) (i := 1012) hp h 0xd25b2f4a55355345157da2037d749d3b9a6baee88852c24847a2094afb0fd9f260a2cb23a2d9eca3a843b2bb19 (by decide +kernel)
  have h := advance (base := 2631) (i := 1013) hp h 0xd25b2f937a11b01b24b23b049e7e3b64143449fac64ad4ace3c525526520212e071db8d98ce238a9e22922b9aa9ac415a3a624986b0e (by decide +kernel)
  have h := advance (base := 2631) (i := 1014) hp h 0xa9a623e3da7887777148ba8f3a883fa884af613681aff24562b2334344acac6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1015) hp h 0x4364a55145152037d51eb1e59e7b018f1b14 (by decide +kernel)
  have h := advance (base := 2631) (i := 1016) hp h 0xac651f5204adaf6e0788c8a1b0f (by decide +kernel)
  have h := advance (base := 2631) (i := 1017) hp h 0xd25b2f26d87a87da6eaeeae3b24b23a7582449d44163b54be3fe40438dfb1097b01545552bab0fa2c9ec8f3b19b2ba3aa2db112bd556 (by decide +kernel)
  have h := advance (base := 2631) (i := 1018) hp h 0xd25b2fac651451b515947af7b24b23adc4b04ad4acaf25351da2382608c91fca2d93c92ba3aa9e9f241523a8e81eeb0e910 (by decide +kernel)
  have h := advance (base := 2631) (i := 1019) hp h 0xd25af7b01b23b04a9aab4ab5621a84e364b0623b0ca299d0e3eaeead377c49d47d8a8994e41e42436addaf52017d48748758043a83af3aba8839f399a03a2da3a (by decide +kernel)
  have h := advance (base := 2631) (i := 1020) hp h 0x4a0dc41eb5ba20346a (by decide +kernel)
  have h := advance (base := 2631) (i := 1021) hp h 0xd25a7c26d878aeeae3b14874a759e14635aaa3f9dd8e8e4464163c8f19e7a29b0c2b75b0 (by decide +kernel)
  have h := advance (base := 2631) (i := 1022) hp h 0xd25b2fb20d9f61647a0275e5aeeae3042463441656ac7ae65a5afce4594764facf46de2d928a11a29b0c88baece2e6416355b25b12a82ce5adaf20ec2bd2baa62b0f16c7004bf702a2c8d1d6d0598d89d473002073521e5db21f1e8257900 (by decide +kernel)
  have h := advance (base := 2631) (i := 1023) hp h 0xd25a7c26d878001aeeae3b14873874a7546349d441dfe5aa54bb0ca299e78f18ac14f1e58020fd2034a5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1024) hp h 0xd254364a503f001d9fac67da0084bf47a4ac043936ae8aee23823301b49dab4adc51451951551b51de2f1daaf21e71f91ed1fc1fe02e92850692b92db0aa318e48f84079cbaa59422348d11f6a36921 (by decide +kernel)
  have h := advance (base := 2631) (i := 1025) hp h 0xd25b2fb20ab5ab4e43d9f47a47da6eaeeafbae389144148be2f02eac2e4649de47947e48addaf546a2022018738744ac802ac628a8ac43bdfeb0ab0c2b8a2954b9d086089511e1505061575552bab0fdc4a2c5baa317f08f8 (by decide +kernel)
  have h := advance (base := 2631) (i := 1026) hp h 0xd25b2fb2049e5ffab67777717725a00a6a740be47b016486002438d9f514a9a937af28e25fc0c9b0cb0fa29a2c9e79f230831a5ba48a656e39 (by decide +kernel)
  have h := advance (base := 2631) (i := 1027) hp h 0x46a65030831a5ba (by decide +kernel)
  have h := advance (base := 2631) (i := 1028) hp h 0x2037d7a6b9ec4ae5dd110691 (by decide +kernel)
  have h := advance (base := 2631) (i := 1029) hp h 0x656e4b (by decide +kernel)
  have h := advance (base := 2631) (i := 1030) hp h 0xd25b2fb2049849c00d03202aab647a937b24b23a86b0f0ca4d0616438675a2ce4a9d49f263ce22499b11a2da3ab2b031510022e4ce4d51f1cd20d21027c2342aa8d06361db (by decide +kernel)
  have h := advance (base := 2631) (i := 1031) hp h 0xd25b2fb2093747a03202aab6af7b24b23b04616438477e4a62ae4e0d5affaf65a151f46565c0b8a6b2031db46a6508d96bf8ca5bf5be3053ac6cbb263468dca2de4da3a9f3a0330a341 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1032 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1032, Sat v (unpack (saved i))) :
    ∀ i < 1056, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1032) hp h 0xd25b2fb20ab603202a47aafeb24b23438616e4ae4f8778c93a73a863526aa88af0613af651f64facf7d17dc46d8828039f58a99943ab3af39938ba03a16a3a (by decide +kernel)
  have h := advance (base := 2631) (i := 1033) hp h 0xd25b2fb204364a54a847aafe01cac6acf7d1d9f4f34ac0a6af7b238034af5124b052c49f535a6b1db2031d08d98778a92383a83ab260a88399a2da03a3a (by decide +kernel)
  have h := advance (base := 2631) (i := 1034) hp h 0xd25497af7b0c4b0a298fce3e (by decide +kernel)
  have h := advance (base := 2631) (i := 1035) hp h 0xd25b2f00d03202ab25b23b0400f9ce600e50e51e5209da650d5affaf651f65a65943843443b10962b68e82423277177277c30582793733233430881c81ea15a1631ab26a9e415a3a9f3a038a130a341 (by decide +kernel)
  have h := advance (base := 2631) (i := 1036) hp h 0xd25b2fb2026daee5ffa754635aa5fc1e5b0f203a2ce4d9f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1037) hp h 0xd25b2fb20002aeeae3ad3463b01b24b23441ac7ae65a55ff027042e54947e2664163c6366355b15aa8c92a8ae73ac6fe938550708b262d294aa162aaa3a9f32bb2aba032d8 (by decide +kernel)
  have h := advance (base := 2631) (i := 1038) hp h 0xd25b2faeead3e55436b0102549d4a5ac65155144860434ac1ebaf20c901b203e4994749a238b121f0913 (by decide +kernel)
  have h := advance (base := 2631) (i := 1039) hp h 0xd25b2f26d87da7582454b10914f (by decide +kernel)
  have h := advance (base := 2631) (i := 1040) hp h 0xd25b2fb20b24b23b04a9ae4949c03202a6160caab4621a84e53a6eaeeae3ad3e55e5677c44147dadde408a8af5438874e577d42013a880d804a8828c3ab5fc399ae7a03550a3a2d2a16 (by decide +kernel)
  have h := advance (base := 2631) (i := 1041) hp h 0xd25b2fab6d9f48643847aaeeae3463441ac7ae65a5e460c9ae7a75af254e54f26d5149479366416376356392a82a25b32c12ce2d02b829ea0aa11a159342dba318732af9fb9db7ba2d52712a3951942b2d (by decide +kernel)
  have h := advance (base := 2631) (i := 1042) hp h 0xd25a7c87826da6eaeeae3b148749e1a7549d441a3f63b54b9dd8e8dc488bb0ca299e78f18ac1e514f8022030fd4a5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1043) hp h 0xd25b2fb2043603fd9f4a5001ac600847aa67043aeeae37ef01b49da7ee4951465c01c02aaf24f35fc4afdc452c20a (by decide +kernel)
  have h := advance (base := 2631) (i := 1044) hp h 0xd25b0c2b8b14d9fac6adea2947d47a51e43b4349d0a6eae389544154b00fdfb2018028ac86011e1501b158ab0fdc4a2c655a317f08f8 (by decide +kernel)
  have h := advance (base := 2631) (i := 1045) hp h 0xd25b2fb20e4949c00d03202a6160caa7ea74e58d9fe5947d47a5e65e5e5aaeeae349d441e5baddaf57d620120287387680d8024ac28c8aa28ae5c88bdc45fcae72c154e54f550a0a2ce2d02d23a3a11a15a163b69dba31a3480b89e9fb9fe28b97e33d2cba0b355a36 (by decide +kernel)
  have h := advance (base := 2631) (i := 1046) hp h 0xd25b2fb20b23e5d02801ba4849c02a0caab3032616e53ae3441ac7e56addaf5874ad347d8a8e5504304de057d42013a880d804a8828c3ab5fc399ae7a03550a3a2d2a16 (by decide +kernel)
  have h := advance (base := 2631) (i := 1047) hp h 0xd25b2fb20e5d030a57e5ed9f47a0bfaeeae3891441a7e48bac76a2ae602801ba4849c00d02a0ca02947d4635a55f4500a74e5949fe5a043ac6436add7d620180d80228c28a8aae5c88bdc45fcae72c154e54f550a0a2ce2d02d23a3a11a15a163b69dba31a3480b89e9fb9fe28b97e33d2cba0b355a36 (by decide +kernel)
  have h := advance (base := 2631) (i := 1048) hp h 0xd25b2fb206570f8a92a67af6656b23b04a5fa8451e89132896265c6bfa6eb1720ab2a52c9d168432f2525c03489131f051562a5bf346a2da3ab2bb199665be344a2c9ec2a379a2854655a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1049) hp h 0x21a0db2630bc478 (by decide +kernel)
  have h := advance (base := 2631) (i := 1050) hp h 0xd250ac078ae7a73ad5af2b24a9a641648ac744454f4665b32e0ae62c12d0a0a49aa152db02b9f22e1e5f033025ad70be954b0d2b85a56356362a22aa9e92bb27c40c95a976417 (by decide +kernel)
  have h := advance (base := 2631) (i := 1051) hp h 0xd25b2f017025002018ab5033ab6b24b23a9adf5438ad70be0d66759547770820b5b0c49e694471a2963c9e70aee6020d4a7525526e0748ee6198cb127afe624651db8d98ce238a9e22922b9aa9ac415a3a624986b0e (by decide +kernel)
  have h := advance (base := 2631) (i := 1052) hp h 0xd25b2fb20adc49e4a0b14b15a8f65cab60e877cb01b24b234a66755afaf67ec016328002438443e5f53d0234fd21ad0b252959684b0f52ca2c8a1249e072344719ec0b59660d8b1948fb2b346a3aa2d (by decide +kernel)
  have h := advance (base := 2631) (i := 1053) hp h 0xd25b2f28721a2388d93b99471db2035136367e627462a1d08b333965c5e6437d9fb230db48ee072858272aa (by decide +kernel)
  have h := advance (base := 2631) (i := 1054) hp h 0xd25b2f8d91da6bf5f58c82383ac7a3a5fa55b232298dc9aa23a4158685012392067d4624b0e249683080a4e0205d6b11a2da3ab2b9868d021830052031a0f87eb (by decide +kernel)
  have h := advance (base := 2631) (i := 1055) hp h 0xd25b2fb20025018023ab6002b01b24b04ac0675438e637ef962e60b174a7525a9e212ab5e6464162a1ce49b0e4e6598cb124900d80b5471e661db4655b30ac2db6482e1 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1056 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1056, Sat v (unpack (saved i))) :
    ∀ i < 1080, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1056) hp h 0xd25018023033ab6002a9aacfac0ad7ae1438954b0ca29e678c99373a820264f771a8847052549e95d95aad05cb63539e9dd3d29aacf52293af1e09196ce6ecac7446 (by decide +kernel)
  have h := advance (base := 2631) (i := 1057) hp h 0xd25b0fa2c9f2e4d (by decide +kernel)
  have h := advance (base := 2631) (i := 1058) hp h 0xd25b2fb20acfb24b23b0465051e64f65c9374e64e5e607efe695d45fc7e9a6baf2aff51462a5a14651db8d98ca305b26346a2da3a9f3a0330a341 (by decide +kernel)
  have h := advance (base := 2631) (i := 1059) hp h 0x5b30ac6480ad2dc2e19e964c2ee (by decide +kernel)
  have h := advance (base := 2631) (i := 1060) hp h 0xd25b2fb2048ab0c9e149c01cab60020ca0be0d6a29b236754387770820b59e749e47164163ce0748e694e6198cb1296131f4f2ae252f49a9795310e21e92d3e6b4650151db4828d98ce0c8238a9e8dc25823aa1524941595a (by decide +kernel)
  have h := advance (base := 2631) (i := 1061) hp h 0xd25b2f498497245b0f249233a2c2349e19239f29ecb01b23b041f723a6415e665c5184ad1e24a6526ad52bbaf62aae6c6369661dbb198d9b2b238a3a22b9ac (by decide +kernel)
  have h := advance (base := 2631) (i := 1062) hp h 0xd25b2fb20937017018023ab6002025b25b01b24b23b04a9aa92675ac0438a849cee6801c4f349c02a01e0ca600e6a4a74a6212af6954e6c962b176842c4a9e52f52c0e37b051462a6481cee6da5a0b50ac4714651db8d94822380c82588dca1523a41524995a (by decide +kernel)
  have h := advance (base := 2631) (i := 1063) hp h 0xd25ab6002a9a023009018ae1438ac0ac8acfe6e6fe20264f7718c93a84704a652549ea88ad05cbaf663595a95d9549dd39eb0c9aacf53d2a292293af1e09196ce6ecac7446 (by decide +kernel)
  have h := advance (base := 2631) (i := 1064) hp h 0xd25b2f17d777aff563adcb24b2362c51263163379743c43810982481e2a8a9e2942872969aa56f9ac868415a3a12395a18cb0e986 (by decide +kernel)
  have h := advance (base := 2631) (i := 1065) hp h 0xd25b2fb2000803f328b2348e344a2c48f346a2da3ab2bb199669ec678234438218520 (by decide +kernel)
  have h := advance (base := 2631) (i := 1066) hp h 0xd25b2fb2089196200800903fb24b04b15e710951850f91094384ad512e0777c4fd6a48a121ab0f2529594afd0b0810bf (by decide +kernel)
  have h := advance (base := 2631) (i := 1067) hp h 0xd25b2fadce5f797023025009d9fb24b23b04e6fad75620bee70962b17a9ee728244ac2a8ac6a5c43c1316c444353d54277c28729463356f9aa2968684159ac12395aa3a18cb0e986 (by decide +kernel)
  have h := advance (base := 2631) (i := 1068) hp h 0xd25b2fe5f025018d9facfaf7b24b23b04e6f4a54b0033e7349f434ac652553551f6754adaf6520212e071db8d98ce238a9e260229a2d9aaa3a41598695ab0e (by decide +kernel)
  have h := advance (base := 2631) (i := 1069) hp h 0xd25e5f023025009018ac0d9facfa9ae6fe749373a8202771a884acac6adfc1f43baec68e95431895ab0db0ca298603afcf538a415976a9e41786140c (by decide +kernel)
  have h := advance (base := 2631) (i := 1070) hp h 0xd257725a0b24016e73e5f48a009aec09258ab0f31aa2c3089f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1071) hp h 0xd25b2fe5f023025008ac0d9f877b04e6f03fe7348aaffaf662b51f77c77243b43868e4fde76a6510982423281e305b2a32082da0a30c348 (by decide +kernel)
  have h := advance (base := 2631) (i := 1072) hp h 0xd25b2fb20e5f025008d9fb23e6f03fe7501c4f34afe7749f434ac652f52c6754ada6b1db8d98ce6bf2383aca9e6cb2588dca1523a41524995aaf651f (by decide +kernel)
  have h := advance (base := 2631) (i := 1073) hp h 0xd25e5f009018acfe78023025d9fa9a3a8937a88202470ad0ac0771e6f4acac643bc1f68eaec95431895ab0db0ca298603afcf538a415976a9e41786140c (by decide +kernel)
  have h := advance (base := 2631) (i := 1074) hp h 0xd25b2fb207d44a546a484b24a9aab6002e608e20f47efb0cb0b44ce69a297e92b98e88e79e7aeca9c56640fa439003303019ef65030a9f3b26b159e58f14020cb4150b1a1566433235c (by decide +kernel)
  have h := advance (base := 2631) (i := 1075) hp h 0xd25ad5a7e48b002add4a74a6b24a9ae79202af67ec8e2026937613b0c5e6b0fa298a19e7e078f14710cb0b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1076) hp h 0xd25b2fb20a788917ef716962ab6002b24b04937a67a61b17438e7946a44ca9e026e600875e60bf4a70e5a5408151b471684e072528a11fc41592b (by decide +kernel)
  have h := advance (base := 2631) (i := 1077) hp h 0xe7a (by decide +kernel)
  have h := advance (base := 2631) (i := 1078) hp h 0xd25b2f4a44a0ab6002b01b24b231eb67543851451baf2484e7be7d20394793c6fe238a9eac81fe1fc45092d92b0ffa3a9a04152228e81eeb0e910 (by decide +kernel)
  have h := advance (base := 2631) (i := 1079) hp h 0xd2593787a26daee511b01b23a9aa756411e28e25aa52cb0c63ca299e78f16845b12bab0fa2c9ec843b19b2ba3aa2db112bd5b2 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1080 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1080, Sat v (unpack (saved i))) :
    ∀ i < 1104, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1080) hp h 0xd25b2f026b01b23ab2014015002ad45f54d5005e7c5e54d4e7e63663962a6415b329ee7f9479386fe3ac2a8b26a627080ec94a5aa4d92aaae72c12d22bb54fa0aa162d0934a3a9f3a15874a032ab9dd2d87bd (by decide +kernel)
  have h := advance (base := 2631) (i := 1081) hp h 0xe7d (by decide +kernel)
  have h := advance (base := 2631) (i := 1082) hp h 0xd65e50b588c471b0fe078a1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1083) hp h 0xd25b2fb2049e002018b24b04ab677c438acf67547c514af2e814a74a6525af648ae828919620bfb17a54081a9e471684e072528a12294159aa (by decide +kernel)
  have h := advance (base := 2631) (i := 1084) hp h 0xd25078acfb24b04ac74a565cae64e5002e790144d5636e60e81a7526d62a0a74d447caff2857e92aab0f9f2a2c (by decide +kernel)
  have h := advance (base := 2631) (i := 1085) hp h 0xd2501501447bab2e83b24a9a078aff277ad448a95463c4d50d6b0db0c5aa6360aca29ae76489e754f2e02d0a159f22aa27c2bb97695a415417a9e40c9e9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1086) hp h 0xd25b2fb2002bb14b15a8fb17ad5b01b23b04b26a9e64165c1e2ab25f51db51363652c52552668425222b2299ac9aaa3a9f34159f22ab7bd2aa2d8285986 (by decide +kernel)
  have h := advance (base := 2631) (i := 1087) hp h 0xd25b2fb20a92e79ab6b01b24b04a9aa84005015438e80009ac86fe675e83641017018e840e54a74a608553d212af6954b0ca299d0e85962e8601c4f368452c1e2ae76dde6da5a0ac2c4648 (by decide +kernel)
  have h := advance (base := 2631) (i := 1088) hp h 0xd25ab6e79a9aae1438005014ac7ae64d5e87a8f8c93a89379621da635a8847049e514ad05cb777af288c8e28e8af6b0c9dd4a6a29a1564f38aacf3af46d994803 (by decide +kernel)
  have h := advance (base := 2631) (i := 1089) hp h 0xd25b2f43603f4a5b01b23ac651451d51b5154ac4adaf21eb2039474bf93c3ac238708a9e1fe1fc94a92d92b23aa3a4151ee8e8910b0e (by decide +kernel)
  have h := advance (base := 2631) (i := 1090) hp h 0xd252ba54bb0fa2c9ec2bdb11a2da3ab2bb198f314f (by decide +kernel)
  have h := advance (base := 2631) (i := 1091) hp h 0xd25678109a651545554bbe8aae7a7527508a26d58a5e1b0f31aa2c3089f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1092) hp h 0xd25b2fb20616568aec48a613b0eb0fa2ca318689d4b231231811b27f58985bb5e5019026e7944e45345518c74234298698ca3ab129ac1b619e (by decide +kernel)
  have h := advance (base := 2631) (i := 1093) hp h 0xd25b2f0010269e0005004add0145e5ac77d44d4e406bf43843b43cadf68e48be8b82481e2322a870387db2aa9e82782d44c77230830c60e81cb2682a30a030e8c3359054940df0ce484ae727555054f31a2d22d0a16a15a3a415a038a1341 (by decide +kernel)
  have h := advance (base := 2631) (i := 1094) hp h 0xd25b2fb20001005af7b01b24b23b04014ac74b0ae64d549fe890265e6085e8d8919620bf131a54a5c47143851d515534081ae2684248252b0eb0f1fea2c92d9f2a3a23a9101ee (by decide +kernel)
  have h := advance (base := 2631) (i := 1095) hp h 0x51277c777e40 (by decide +kernel)
  have h := advance (base := 2631) (i := 1096) hp h 0xd25678ac8109a6515444543b10817d09256258aaff31ab0f53ba2c9f29ec30869ac8a26d09aa754840cb8f3b19b2ba3aa2db1158b (by decide +kernel)
  have h := advance (base := 2631) (i := 1097) hp h 0xd2547b47caff28798cb12712a614802949aaa31868415b01b23b0412395a77cb0ea881b23a845b00544cac756f6bf18c7fd98665c212a3a1db9aca162962d2633550513641ae75261e222b24b (by decide +kernel)
  have h := advance (base := 2631) (i := 1098) hp h 0xd25a2c9d48988a186812318118c562320a0a34856f (by decide +kernel)
  have h := advance (base := 2631) (i := 1099) hp h 0xd25b2f0019e0005add014ac77d4ae66bf4d549fe8f43b43843c68eadf009e908242a83054ed81eb2aa9e23287da4d010e915e65e55e182d30ce92b0f41588ca15af6332659 (by decide +kernel)
  have h := advance (base := 2631) (i := 1100) hp h 0xd25b2fb20438001005534014ac7ae64d549f51551d4ad51277c47c0bf081ae24af248252b0eb0f1fea2c92da319f2b2323aa3a1ee910 (by decide +kernel)
  have h := advance (base := 2631) (i := 1101) hp h 0xd25b2fb20678109008328b23b041854c64c7344346a2ca2d9eca3a966b2bb19 (by decide +kernel)
  have h := advance (base := 2631) (i := 1102) hp h 0xd25b2fb20005001af7b01b24b23b04ac7014ae66bf4d549fe8e4b0e89e93891962b17a9ee94ac6a5c13108553d54277c63343ce958242a82969aca3ab2bb19966e91ace2949aa4159ec75f2a3b0e285986 (by decide +kernel)
  have h := advance (base := 2631) (i := 1103) hp h 0xd2595a954318b0db0ca298603afcf538a415976a9e41740c861 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1104 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1104, Sat v (unpack (saved i))) :
    ∀ i < 1128, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1104) hp h 0xd25b23a9ae79014e88005ac7ae64d5e968c93a73a89371daa884acac6adf43b436addaf568ee97aff47b5e087487f8767dd8757df9f58603afa8d39fa0aa2d3a3a3a3c8a033993ab85f (by decide +kernel)
  have h := advance (base := 2631) (i := 1105) hp h 0xd25b2fb204a0e98ab67ef4a69e13a5438a7e65c0e6a3fa935149ddaf28e8dc47eb7e820ab12b0c52c913a291f09e725226311168d (by decide +kernel)
  have h := advance (base := 2631) (i := 1106) hp h 0xd25b2fb207efe79e98d9f5e5014015b149369e13a54d4a3f9ecb02e9962a64126d4dba752b75aab0c63ca298f19e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1107) hp h 0xd25b2fb2065c6565bd32896433f9e7a29 (by decide +kernel)
  have h := advance (base := 2631) (i := 1108) hp h 0xd25a7e5e57edaf65e688d88b8f3b11b0a0cb8a3a2da240b52199f647223d (by decide +kernel)
  have h := advance (base := 2631) (i := 1109) hp h 0xd25b2fb20ab6e79e98d9f438004b149e09e181b3a5a3f9ecb075e6e9aa67af646a2754844b7a5e44353de9b0e54a74a2e9c8919649660bf9e70819286861f9252 (by decide +kernel)
  have h := advance (base := 2631) (i := 1110) hp h 0x4364a55152031eb (by decide +kernel)
  have h := advance (base := 2631) (i := 1111) hp h 0xd2551443551507b5e5aa3b2cb23af2087a314848e8dc465588b88e7edb0ab0cb128f390aa299130cb1ed1f008223368d9e7263 (by decide +kernel)
  have h := advance (base := 2631) (i := 1112) hp h 0xd25a7ea92e98d9fe790045e6a849369e09e181b3a55e5014a3fa934b34d49ec9ddb02e9d49de9ee9f438109a6575fdc427565588b4847ed20bb0c8f3802a290cb9d09e70b589572e47144f10c562180 (by decide +kernel)
  have h := advance (base := 2631) (i := 1113) hp h 0xd25b2fb20e98d9fb149e13a5a3f9ecb075e6ea08917ef3289649639660bfa679e79e43a9b19a5446aa29a419efb2b47233f9f6aa85bd23d8a3219 (by decide +kernel)
  have h := advance (base := 2631) (i := 1114) hp h 0xd25b2fa3192ba2c1fcb0f23888c947b312fe7d59cc31746a8fa8e25bd981 (by decide +kernel)
  have h := advance (base := 2631) (i := 1115) hp h 0xd25adc4a24a44a0ab64a6ea1e982331da1ed4380e651b514af21e7ea2a3f8f890ab0a88bb31dc49cb8e8aa39ec2348d11f62532eb921928a369d092d2551fe (by decide +kernel)
  have h := advance (base := 2631) (i := 1116) hp h 0xd25a15a2cea1e792582d0b0f01401552f88c4d4078ae2aec62a54f878ae75aa0eca624bf0590205d4 (by decide +kernel)
  have h := advance (base := 2631) (i := 1117) hp h 0xd25a66af20eca15635a62a5faeb6fe4bf16c55d7008c944d8d3d9f4439995e00858740e59dd64f8e8acf46d21e2491e80597028d873521f0205db257900d6d5d6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1118) hp h 0xd25b2f947078b24ac7936ae65ad5aaae7a732b84446419fbd9fe795e00144d51da8cd2a82ce2c1a11a0a9946374db2d52712a3700942ac8b2d44f9511912af1572db557 (by decide +kernel)
  have h := advance (base := 2631) (i := 1119) hp h 0xd25b2fea1e98e790044a72330140154b34364d4441ac7ae64d51da2a2ea362a8789472022382a8af3ea4a319d4afbea61e70ecea58f8a62aec9cb7007e87eab0ad6da24 (by decide +kernel)
  have h := advance (base := 2631) (i := 1120) hp h 0xd25b2fb20a31891a8443292ba2c6569cca0fb0f98f9d87e97ad8e23171cc2fe64facf46d21d24568107f58a07e1b11917362201fc51b62d0ec28ca62cd9ea4 (by decide +kernel)
  have h := advance (base := 2631) (i := 1121) hp h 0xd250e6ea1e98e79436ab6a7e65669f514ae165caf2ea7484470677a535caea8a84a3f5cb9dd8e8dc47eb7e87eaa8db0ad6d3c1a2467c9cb0b78f80cc (by decide +kernel)
  have h := advance (base := 2631) (i := 1122) hp h 0xd25a31015a152d0ea8ae7af254f63f078 (by decide +kernel)
  have h := advance (base := 2631) (i := 1123) hp h 0xd254d92d2a16a36a0ba242cbb0a63e7ac078ae754e (by decide +kernel)
  have h := advance (base := 2631) (i := 1124) hp h 0xd25b2fa7e656ea1e98d9fe79ab665c5e50044b3441ac7ae6ea9014015ae1ea78244706774d56352a88d12a38d34d462a87a67b679a53ad05ca63664f2a98d8eaaa3f9999d4acf2ef8de5db46d21e5b567c0f31920b67355de21f267257eab1e8900d6d7eaaecea5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1125) hp h 0xd25b2fb20436ea1e98d9feaca788913273287d56ff8780bf46a44ca54a51081087470457ae212f2331a5ae71020a762a4a24a01ed5c55c236590ab0a8e433f5bd65c339a8398c36db1292824b1f9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1126) hp h 0xd25a7e5e5656a67af65e688d88b88eaf588cb0ca8db0f930a2989ea2ca849d0216a318952333c17f01075288f8437457677d6da0b75509c0cc (by decide +kernel)
  have h := advance (base := 2631) (i := 1127) hp h 0xd25b2fb209aaa2ca3f66e229b0f25224b681837687b120f752d423af643707b41188ce98d9f08769f0bf328968a5436547099fa2ea4336f9ef227235 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1128 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1128, Sat v (unpack (saved i))) :
    ∀ i < 1152, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1128) hp h 0xd25b2fb20ab6ea1e98d9fe79438ead52507b5230870e551551449e4a2af24a64a7484eae8910bfa54081470ae22331ed1d3eafa318b790a221b0a2348e49ec966b1b686aa52524071f9928 (by decide +kernel)
  have h := advance (base := 2631) (i := 1129) hp h 0xd25b2fb20ea1e98eb0d9f4a803f436ac64ac233e790040494a5a677d57ef9475e05e5238aee49d5155141f0af21e7913b1288eb31dc48e8aa34bfac844f51d1fe92d51b1fc92ba319998f821e7319cba369211f6519 (by decide +kernel)
  have h := advance (base := 2631) (i := 1130) hp h 0xd25438ea1eb1e98eb0d9fa7e5e507b523add5e60870e562b4ac2332021d32fc66220c4af52c24588bdc4e40a3f8b7221234a939dd8e8af2514 (by decide +kernel)
  have h := advance (base := 2631) (i := 1131) hp h 0xd25b2fea1eb1e98d9feb25e5676adda31ac6ade824af5432a15a2c43b9ccb0fa0f88c85daf611e6593323055e04dfae38734419d8ac714706a01058a1b18e29fd9faae7a2e54f3e42d02747e63d23c487f2cf2ab7dd (by decide +kernel)
  have h := advance (base := 2631) (i := 1132) hp h 0xd2565d65f0fd109b0a33c34681b300a2d878939820a345e29fe33d30d9f6b2b80735a348660 (by decide +kernel)
  have h := advance (base := 2631) (i := 1133) hp h 0xd25b2fa7eea1eb1e98d9feb2eb3af6aec6ff93b2fe65865a5e6ac6a3f44c31743443b0879fbdc4d8f67682430532d334a11a1686011e13b8b70925951b0a65eb47f789e407aa5aaa82030093f32ba36a0b823301361 (by decide +kernel)
  have h := advance (base := 2631) (i := 1134) hp h 0x2b826f7db3c31b111e85d (by decide +kernel)
  have h := advance (base := 2631) (i := 1135) hp h 0xd25a7eeb3eb2eb1e98a3fac6addd9f43443baf55e6eb55e07d6201ae3874876873441dc49ddd8f75f8e83a13a3ae77e63b655054e80b2742d22cea16a119dbeb69fb3917db89e97e8819f39fe33d355a36a03a0b2cb2713987e1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1136) hp h 0xd25a7eea1eb1e98d9f5e65e5eb3eb2adeeb769e88b65527588e441b0ca8d54ba293af9d08957f08f8150ac686043b11e (by decide +kernel)
  have h := advance (base := 2631) (i := 1137) hp h 0xd25b2fb20ea1a8feb1e98d9feb8a7da788913289636ff0bf44ca54a510874724704570e51312331a5a5c13beb04385265255230815151ed4af25222b2299ac9aaa34a3190c8b7b0b22195623433f9ec65db079665e6b19b1bb2baa59f641e23d8a3219 (by decide +kernel)
  have h := advance (base := 2631) (i := 1138) hp h 0xd257ae1e147a7ad7afb111e231a320a2d473300a3a9ecb2b359b198ad8430c30b9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1139) hp h 0xd25b2f31a2bbaffaf6eb90033003082aa46b9ec69a5b85e1af94b32037dad9f4b5a6b8d93b9b2314452c888118112209535843b19b2ba3aa2d260 (by decide +kernel)
  have h := advance (base := 2631) (i := 1140) hp h 0xd25b2fa939ec8d9947eb9003d9f77a46488cd8f9ddb07b24b23937af683875f4299a046ba6ba659e778807c1db1d014465c5a74437ff2aa53b2856af6a778035234833436ca169e5a3aa03d0b (by decide +kernel)
  have h := advance (base := 2631) (i := 1141) hp h 0xd25b2f8d9947eb9001d9fd8f77aa7cab6b23ebc79a0e844353b6af6a278077e3482f836c9dd9e5838d0ba6ba031d0a3a6a7a16352334 (by decide +kernel)
  have h := advance (base := 2631) (i := 1142) hp h 0xd25a9393e8d09eaeb9d9fb0e7da3059dda4346cb24937d8f5b83657ff75f0a69f2788341a6530a1449f36c8443b262aa53b9e52856af36c780348 (by decide +kernel)
  have h := advance (base := 2631) (i := 1143) hp h 0xd256a2b0e6b19a69e70866afd0bb159e596436c69f34888c780af6aec0a644d46beb9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1144) hp h 0xd25affaf6eb9001b24b23b0447b46bab64299a09f265c0a69e7788aee77a877ebaebbd8febd7da3055b8334a16a3ab2ba03ebeebf53b4430e879a8ca8ceb26a9e9f341530a3417ff (by decide +kernel)
  have h := advance (base := 2631) (i := 1145) hp h 0xd25b2fb207861d00c3aee327736a6b20dafea7e2761834732486818371cc0c062b0b97ad080ae753411813813253a77e4443412f8d7f9dc83fa43b15b269f330a69a (by decide +kernel)
  have h := advance (base := 2631) (i := 1146) hp h 0xd256a73529e79a66b1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1147) hp h 0xd25b2faffaf6eb9003001af746bab60a6779aee877ec0432a15a2cb2d332b0f3058d9ec18b134d788ec253b4430e81441db118a6b534248 (by decide +kernel)
  have h := advance (base := 2631) (i := 1148) hp h 0xd25b2f656eb9003a7eb2446b65c0a6aee8771ccec320a7e97eb77652c473a86b0fb1269f88fa2c98c83f9239d49f21120b916f44c5627f51811aa45816209a447ac753d6bf2872a8752 (by decide +kernel)
  have h := advance (base := 2631) (i := 1149) hp h 0xec0a9a62a51c8a (by decide +kernel)
  have h := advance (base := 2631) (i := 1150) hp h 0xd2520326d87aaeeae3eb9003b01b24b23af3a6b1eba7544147351546754b62dec57ad7aeb0fb11a2ca2d9ec9a09d4a3a8b07b7b2b152b197301968f34506d609683f0b9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1151) hp h 0xd25b2fb0ea8631aaf6aeceb9001b24b239d4ab146b9a09f25cc3085b85e1ae3441ec69476fe238a62ac84501390ff22219628e2bb54b1527b70ec4a04a41ee1fe91092da3a (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1152 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1152, Sat v (unpack (saved i))) :
    ∀ i < 1176, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1152) hp h 0xd25af2eb98e28e82b98e746bb0db0cb0b4159dd40fa29a9e7d16faa439009e79e95b844c40c56641733090330a3329f3352b26992402 (by decide +kernel)
  have h := advance (base := 2631) (i := 1153) hp h 0xd25b2fd8fb24b23b04a9aeb94299a09f25e69e7a9ca7cec84667ada75ad526d5e147a5a070500402b77a78077e78844c4b3498348a5a096736786ec2334a16a3aa0334130a9f3b269e536c5ee (by decide +kernel)
  have h := advance (base := 2631) (i := 1154) hp h 0xd25b2faeceb9b01b23ec7ec994787793893cae3b26a9e441415ac78388e86bfa6bae7af22a81db5504665a72d25afa16a3a9f3a032ab2d87bd (by decide +kernel)
  have h := advance (base := 2631) (i := 1155) hp h 0xd25b2fb201f01ee2522341119ec691266 (by decide +kernel)
  have h := advance (base := 2631) (i := 1156) hp h 0x93720326d87aa67addeb9003ec4b19276ae3a6ba759ececa44152c54b8f37678b06d673083f17c11256216f44c (by decide +kernel)
  have h := advance (base := 2631) (i := 1157) hp h 0xd25eb9003ec4a7e656b24b23ab146b5e565c5e69f25cceca20a7e97ea7eb77669e27552cb0ea86b11a8db1244154b9d4a2d913a3ab2b910ecb51546762a62d87f5b8ecc60aa570a97b76feac844f93e3b5999152192 (by decide +kernel)
  have h := advance (base := 2631) (i := 1158) hp h 0xd25b2fb204a0328b0f07ab01b04a9a5af1eb6567e943565caeceb946c566ab14664695ccaf21fc8e25fc2b98e7238b0c947a292039e75b8a9c26340fa4390033030a9f3b26b1568f8f10820cb (by decide +kernel)
  have h := advance (base := 2631) (i := 1159) hp h 0xd25b2fb2047ab0feb90017ef0047e9ecd4b3aec43212cb2d44c094566332ece62a4640a97adad502b498a5a09673673478634d788ec2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1160) hp h 0x26dae3eb9001b0fb01a754412ba7ad55515416f44c0945660a9332467641ece (by decide +kernel)
  have h := advance (base := 2631) (i := 1161) hp h 0xd25b2f656eb9ab15ccecd92ba15a2cb0f7e9affaecec4ecfae3441ac7ed094760a238a571fc4690a97adae754f2d02a86bf (by decide +kernel)
  have h := advance (base := 2631) (i := 1162) hp h 0xd25afeaddaf49378c93a83a7b24b23699a887dc4294b30e6d8f88063579f4b5ac74466ec9193af38ba16a3aa037d33a33c89183ab3997d1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1163) hp h 0x8e82b9a6ea9aeb900388c4159dd9038e2af6a9e874417b0d46baeb40c07cac899644f8030fc (by decide +kernel)
  have h := advance (base := 2631) (i := 1164) hp h 0xd25af3eb9b24b238c93a83a79d4429a88d8fed2aeeae3441ac7ae6af4ed3af24665a607979f79679462d3a38a89943af38ba16a3aa033993ab9923c86c8 (by decide +kernel)
  have h := advance (base := 2631) (i := 1165) hp h 0xd2577187e87762b8c963579f8829f59196ec446ac76994b34b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1166) hp h 0xd25eb9003addb01a9a5155af466469af21fc8e28ea209b0ca299948030fc44fac8aeb70c8743d239e (by decide +kernel)
  have h := advance (base := 2631) (i := 1167) hp h 0xd25656eb946bed18c93a8937a885b77e9aff3a77dced492ba15af338a3afed5aeeae3441ac7ed663562d79f8a86ca9949f5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1168) hp h 0xd25a314299f2415373ab1affa6e46cb232aa95a2bbb0ea8854b7fd3a82855cc9e71aa18c44e00300107ced79646d653d13d78e5a062a4674a41fe92da3ab2b910b191ee8f32349ec (by decide +kernel)
  have h := advance (base := 2631) (i := 1169) hp h 0xd25b2fb20b24a9aeb9003b0465c46ced7a7d8917ef716328962954a7720aa6e0f8a61b15b16b17b0c93052ca5f44cb26a9cb2aa9ea846844439d125265732f0afa51458146ed892b9aaa2c1fcb0f3444699595a040f77ea4336f6a29f32ab293542 (by decide +kernel)
  have h := advance (base := 2631) (i := 1170) hp h 0xd257ae7acb1131eb0aa2d30da249f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1171) hp h 0xd25b2fa9ab0a936a7f26da9b8346a262aa6b77e1d033b8b36ad35178c (by decide +kernel)
  have h := advance (base := 2631) (i := 1172) hp h 0x352b1484172a8a70961d00b9a6b473 (by decide +kernel)
  have h := advance (base := 2631) (i := 1173) hp h 0xd259e7d9f9e09369e23a5aeca7feb926d5675e65e277fedba24a279eeedc320334346a0aa163489f635a30d5eb31e1d083ba6b (by decide +kernel)
  have h := advance (base := 2631) (i := 1174) hp h 0xd25b2f9e0d9faeceb95e247a0044b3dc462a78046477877d12c44c0940a9edaa75ad502bedda11a2932db0c3595eb786736096497a5a (by decide +kernel)
  have h := advance (base := 2631) (i := 1175) hp h 0xa90eca6244c094 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1176 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1176, Sat v (unpack (saved i))) :
    ∀ i < 1200, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1176) hp h 0xd25aeceb9003936b14b02edeaeeae326ddc4a7562d6414671e2edf47352c7acb0ca299e78418ac11272a16f44c0b9096 (by decide +kernel)
  have h := advance (base := 2631) (i := 1177) hp h 0xd25b2f9369e28c8d9feb9a2cee0d8f8388e875fa6ba75af2a6526d4661445a04431d07780858b35eb35932da119e735178c6ad368348780 (by decide +kernel)
  have h := advance (base := 2631) (i := 1178) hp h 0xd253a5936b00b14eb900346ba939ec07c9dd65cee177620a88b88e52cb0cb12a299139e784176411216f44c56211168d2631f051562d8ac72a17c (by decide +kernel)
  have h := advance (base := 2631) (i := 1179) hp h 0xdc4eb9a31d9f441079466af22b68e88f8aa39dd32b9ec8743005e0 (by decide +kernel)
  have h := advance (base := 2631) (i := 1180) hp h 0xd25b2fafeaecd9fa315e05e22fc6ff93944c5707362fe0875675653179fbee362a77d77e33c3009ec33b78635878e6ad78c5eb35932d334a11a1636da349fe33d30d9f6b2b9eb3725f1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1181) hp h 0xd25a31eb9003001b3146cae3ab14a207c441ad1079466af24a4dc4d8f8e8aa39dd3fa999874b0a934aeb2b6231ac88f844f9cb0fc73121e1f6921a361fe92d (by decide +kernel)
  have h := advance (base := 2631) (i := 1182) hp h 0xd25b2fb20a66af263c0ec8e78f3a62b0faeba2c9ec0a946462aa6eae387387a8910e555da7e65c46c5b76398e170c2094671f0913b1288eaec44ded9a314681f99289db8e4b0a90a642 (by decide +kernel)
  have h := advance (base := 2631) (i := 1183) hp h 0x7ac7ae7afb0ad6da8da243c19cb75584509c0ba4731e21e1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1184) hp h 0xd25b2faeb700b0ea86eb916caee87673662d16d457a5138128cee6ee72bb2c128ba0a7343a33b6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1185) hp h 0xd257ac7afb0ca8da293af9d099419154b7b5150 (by decide +kernel)
  have h := advance (base := 2631) (i := 1186) hp h 0xd252a2ae6aee6356c162d3b528aa8d98fa0a26f94f7a36c63c33a3796 (by decide +kernel)
  have h := advance (base := 2631) (i := 1187) hp h 0x700942ac7a62ae8b2daa56c10ec951407798ee97baae7444eb94665a82af2db8cd994191157557 (by decide +kernel)
  have h := advance (base := 2631) (i := 1188) hp h 0xd259d0ac7878ae6eea2b89fb3d7391a0aeeb8d363579292f9db876a013a33b699a6c67a67a33cb3d16cd (by decide +kernel)
  have h := advance (base := 2631) (i := 1189) hp h 0xd25b2feb9a31aeeae387862d441947ac7a87ee8a62ac80ec44f466ee9ae7a732bb54e5af28b9992713b4eeca112ce3862a83b56c1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1190) hp h 0xaf20ec8e8a629ddaeb874 (by decide +kernel)
  have h := advance (base := 2631) (i := 1191) hp h 0xd25b2faeb700ae7aee87362d16c72a73628a2b89fb8763a33b6b63a119db7ba2d528b734 (by decide +kernel)
  have h := advance (base := 2631) (i := 1192) hp h 0xd25b2f7008792ff942947b12ac7a62ae8aeeb2d6c10ec62d4328c97afa319ec8b0a93eec3b2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1193) hp h 0xd252a2aeeae66355456c162da66aef79479228aa8499472a34a3afa8d38a7afa15ae7a73a319994443b3eb98854665afeec (by decide +kernel)
  have h := advance (base := 2631) (i := 1194) hp h 0xd25999b0aa25a78936ac78fc6aa27634a28b2b688b3d7a7eae61912d52cbae7a0a6a20f14447c9ee47317ba9db407873792aaa9346359462a02a42e9a0ba36a162d2550 (by decide +kernel)
  have h := advance (base := 2631) (i := 1195) hp h 0x9d0a31ae77d5aeeae36ddeef62d441ac8ac744fae6ef12b89fbef008aef28b05958d363579479292f9d86fc3a33b699aa0f1bc1763b3eec (by decide +kernel)
  have h := advance (base := 2631) (i := 1196) hp h 0xd25b2fb31affaf6a7eed965ceb946bd9fa315e6ee2ee4aeeae38784419475b7ac7ee562deedd8feee4667adae7a735af54eef3a113e03862ce2cb2a828b9993b56c1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1197) hp h 0x1f01edeb9001233ab610745723c25575809c0ba (by decide +kernel)
  have h := advance (base := 2631) (i := 1198) hp h 0xd25a7eed965665ca31eb9003d9f5e6ab15e5ef4776a7788b88c7ebb0ab0cb12a8d90aa299309133c1a849d0ee25d020a473ef551562aeed (by decide +kernel)
  have h := advance (base := 2631) (i := 1199) hp h 0xd25b2fb203a5b14a7d8913289ec964a6eb079669e7686928a29252b0c33f1f95e6bd677d62a4a20f0001448 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1200 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1200, Sat v (unpack (saved i))) :
    ∀ i < 1224, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1200) hp h 0xd25b2fb20b1baa54079286862521f9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1201) hp h 0xd25b2fb200eaab6107a7d3281e78f84a24a01ed90ab0a8e433fef89669659ec1a62341951f61ee4512ebeb9003928407aaab1e96857536aa41a369ef9219109cbb0e95a925417b38 (by decide +kernel)
  have h := advance (base := 2631) (i := 1202) hp h 0xd259d036d73faeeae4b31a84a835e1ae67769302f77920bfb0c40440777da5170fb12aa5aaa6a2acd321b1bb1e0851a14435454515635699659669688bb6b062f6ae36a5130f1365a4143d7c9a3fa369ef9ec2a42a32e92858677241229dd1a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1203) hp h 0xd25b2fb20ed9eb9003001b14d9fa31ab6ef6a7d8917ef716328322a77a6e0bf0f8a61a51081a5f44c457ef74431071a508523313b8b712fae7ef962a78c32cefaa2933f77d6a2a83b073739ec1a678e13d (by decide +kernel)
  have h := advance (base := 2631) (i := 1204) hp h 0xd2570c3d239eaeb874 (by decide +kernel)
  have h := advance (base := 2631) (i := 1205) hp h 0xd25eb9ed90e6efbab1d9f44143292ba2ca3fad1079b0f9e19cc466469a0faf21fc98f2ba23155519115757044c6ff5e072c0fc21d1e78fa8f6a2ea43a3490cb0b8e23fe9d8423873934 (by decide +kernel)
  have h := advance (base := 2631) (i := 1206) hp h 0xd25b2fa7e656efbeb9ed90e665c46b92ba15a2ca3fd9f44169fb0f07988c466469b31aecaf21fc9cc8e78ea2b9efd21b2ca44f736220dc5566332ac866435c728423411922a2ea433e49ef3303015e05b7209efc (by decide +kernel)
  have h := advance (base := 2631) (i := 1207) hp h 0xd25b2fb200e6eb9ed9003efb441b14d9f92ba2ca3fb0f9e1079466469af21fc8e72ba555efe8913289630bf365a51081457ae21a524b13b157b1242341199fa2ea43a3490cb0b8e23fe8b9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1208) hp h 0xd25b2fa7e656efbeffeb9ed943292ba15a2ca3f64d62ad9f9e1b0f4695e05e17e96ffb31affaec9cc779edfa0f3327ad9163058d92a26c02b84430856a277d2f79d88329faa6ba2ea431d044c3e4d28 (by decide +kernel)
  have h := advance (base := 2631) (i := 1209) hp h 0xd25b2f656efbeffeb9ed900343292ba15a2ca3f64d9e1b0f7e9b31aec9cca0f98ff00878aeeae394762d28a469edf7adae72b8441ac754f2d02a8635ae62a07929d88329fdae252f2581e06ce3d23a13c4a0a3d79d09f579f6ca (by decide +kernel)
  have h := advance (base := 2631) (i := 1210) hp h 0xd25b2fb20efba3ff018917ef328a6e0f8365a5f443eff62aed9d9f9e10bfa514571a578808513b (by decide +kernel)
  have h := advance (base := 2631) (i := 1211) hp h 0xb233a8a3a5ccb2b2349ec691266 (by decide +kernel)
  have h := advance (base := 2631) (i := 1212) hp h 0xd25777f02eb9003addab107caf546baf688c88e88b88d69ea86a88b0fb12a8db0cb110e5a2c913a29930a2d5159d41f0a849d089520f89821007b0197f056248a0d60821800d7f03a313c168d2639e71a52334575cdd6da0b09c755 (by decide +kernel)
  have h := advance (base := 2631) (i := 1213) hp h 0xd25b2fb20b01b23f02eb9003001ab152607c52551549e46b46c5aff04af6a78891962937b15b175ccb05a9e77c01647c0bf08168425222b2299ac9aaa3a415b2b95ab19b0e9669869ec218234 (by decide +kernel)
  have h := advance (base := 2631) (i := 1214) hp h 0xd259e1a3fef7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1215) hp h 0xd25b2fb20f02eb9003f0500107cd9fa3149eab646c0a4466af2523515f048910bfa51081457f064591072331d31ed8b790a221b0a2348e39ecb07aa496677c400b19b1ba41b2baa59f641e8a321923d10d (by decide +kernel)
  have h := advance (base := 2631) (i := 1216) hp h 0xd25b2fb20adcf02eb9001ab6f079aaa2ca3fb0f00307c52546b229af625288c959a6ef050e844349e7775a0328466365af22bad9f5550bfa51081ae245768796824bb1242391341115b99f1a9a2e824a4336f9ef227235 (by decide +kernel)
  have h := advance (base := 2631) (i := 1217) hp h 0xd25b2fa7ef08f02eb94340e5ab107cae346c46b62a212af67764641ce2770a463cd7f7ad7af7aeb24b233a8b0eb12b119f25cc98ca2d21aa3a2389868d92851db2aa5a7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1218) hp h 0xd25b2fb0ea88a7ef08f02eb94340e5ab152607cae35cc46c62a2124640a4d7fb24b239f2f092bb2aa5a71db8d923822b9aca3ab2b9868d0218234 (by decide +kernel)
  have h := advance (base := 2631) (i := 1219) hp h 0xa7ef08f02eb94340e507cae346c46b62a212af67764642770a463cd7fa9a954b0df0a7ad95a318ae74159dda9e8ce9e91db40caf14176bb9769d4a7244354f (by decide +kernel)
  have h := advance (base := 2631) (i := 1220) hp h 0xd25b2fa7ef08f02eb94340e5ab107c525ae35cc46c46b62a212af64640a4d7fa9a954b0ca299e7a9cf0b92b9aaa2c64d229b0f1d62389598d940f1dba4336f5a72932ab9f3b266132630d668f082 (by decide +kernel)
  have h := advance (base := 2631) (i := 1221) hp h 0xf08f02eb9434add07caf546baf60e5ae362a4640a4d7f3a8a9a8c9a8895463595a318b0db0caef9dd4159309d4794a9e97641740c91a6ec446ac76b9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1222) hp h 0xd25f08f02eb9434ab107c525ad146baf6f0d9aaa2c229b0f95d88ca6e62a4640a4d7fa9a8c9954635b0caefa29cf53af9192311e06ec446ac76bd79439e3d26ce (by decide +kernel)
  have h := advance (base := 2631) (i := 1223) hp h 0xd25b2fb208e7f0ef08f02eb9f0c434b0f89152607ca2ca6e46c62a4640a4d7fb01b24b239629f21ce5af1e252c68425222b21a9ac98ca3ab129867af285a662aa5a7 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1224 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1224, Sat v (unpack (saved i))) :
    ∀ i < 1248, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1224) hp h 0xd25b2fb20f0ef08f02eb9f0c434ab1a7d8915cca6e62a46452607c46c0a4d7fb24b239629f2b15b17b05a9e21241595ab0ef0f2bb2aa5a71db8d923822b9aca3ab2b9868d0218234 (by decide +kernel)
  have h := advance (base := 2631) (i := 1225) hp h 0xd25b2fb20f1092b9aaa2ca3fb0ff0e9e1f08f02eb9f0ca7d891328962959a6e344b15b1662a65eb05b26a9c46440fa4336f9f343464dab15cc2125252292388d91db5a72ab2931d6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1226) hp h 0xd25f116450edb24b2344542908b54c9e7a578f160a58d3009ec767b19b2ba3aa16a2d2d2b112be (by decide +kernel)
  have h := advance (base := 2631) (i := 1227) hp h 0xd25f11a86435af7b01b249d451e5325229a02221e82496df10f45b2d1f121f01eb913203b1260a683a57080 (by decide +kernel)
  have h := advance (base := 2631) (i := 1228) hp h 0xd25f11ab07d4580af2a6216bb01b23a9a16f8e20eca65154b0c43545b445a2951e9e765572eaff62b77278187a5b80b008b6d36d2b11b0fa2da2ca3a9ecb2b8b0b198077670b10a0 (by decide +kernel)
  have h := advance (base := 2631) (i := 1229) hp h 0xd25b2fb20f11ab0a66797af6aec31ab0ea86435b24b239d49a09f2308c8af14add5222221e82496dff1325220952d1e36827c7b112a5a2d8e1a3a610910a571ee08b0ed445 (by decide +kernel)
  have h := advance (base := 2631) (i := 1230) hp h 0xd25b2ff11aff31aadc435797b2462b9a09f2308772f1563b0eaa7526d9477d42a8add2c1522683222249 (by decide +kernel)
  have h := advance (base := 2631) (i := 1231) hp h 0xd25f116560e6435a157e97eb7ea69f52251ea88b12b117768102227dc913a2da311e87721f0a3a3a86df0edb2b445b1954c08b8f3a579ec60a87a (by decide +kernel)
  have h := advance (base := 2631) (i := 1232) hp h 0xd25b2ff11ab091398c439b249377ecaf69234299f29e77645bb1f021a0f944e17b56345b71b0a021023a1f7518adc0ed79744546c4710b58242a8703287c8a62c87f77753a69e (by decide +kernel)
  have h := advance (base := 2631) (i := 1233) hp h 0xf11a86f1643563bb24b239d49a04299f29e7f17655add7ec7d483f8f152df18b1288e6d469f54c442 (by decide +kernel)
  have h := advance (base := 2631) (i := 1234) hp h 0xd25f1151e522656a66a1595a8107ea513b0ea31b11b23a2da3a9102092221ee0ed445610a5708b1e86df (by decide +kernel)
  have h := advance (base := 2631) (i := 1235) hp h 0x53e53a8b087a9ec (by decide +kernel)
  have h := advance (base := 2631) (i := 1236) hp h 0xd25f1144514cb2363c54c45b6d46d26d358db12b0eb1183f98ca2d1e3a3ab2b9868077c5f1b69e77762c2852872a32e49ec (by decide +kernel)
  have h := advance (base := 2631) (i := 1237) hp h 0xd25b2ff1115455295a076a2c442b0e0ed69f88e88db12a8db119133c1a2d15ba311a9b23824a3a1099105291ee23a (by decide +kernel)
  have h := advance (base := 2631) (i := 1238) hp h 0xd25b2fb20f11ab063b580adc435a86b0ff16b01b247979d49a04299f29e7f192521e37c7f1d2a58e1f1a655add20b7d47ec7648f1f1c (by decide +kernel)
  have h := advance (base := 2631) (i := 1239) hp h 0xd25b2ff11a86a7eadcb249d47974299f29e7f16f1eae7af22752bb44477c6a22aa7760e65465a788f655144466764a6518545b44e0a056371271b2c12102a823a8244710b5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1240) hp h 0xd25f118e88e28e72b92ba6d24359e77e9aa33fa415b0d644a9caff9eca31a9e40f62bb01b1793c9e9a439001eb8f120387a40c54c51e7724174456599031543303320fd30a3528049f3b26 (by decide +kernel)
  have h := advance (base := 2631) (i := 1241) hp h 0xd25b2fb20f110e6adc4353a653a79751eb24b23a9aa6ea6720342989194793cf1f2a8a9ef20415af275f640a652d2144a16546a3aa03938b269f36e92d82ab (by decide +kernel)
  have h := advance (base := 2631) (i := 1242) hp h 0xd25f11affaf69e7d8f62b77cf20ae7a75af24446400ea552681a6b27df21addaf57d426d77253a6ae6a46a62f83489dd75fa65138781352334a16a3aa0334130a9f3b267899e536c (by decide +kernel)
  have h := advance (base := 2631) (i := 1243) hp h 0xf11b01b24b23a9aa7e4299f2f1fd8fb129a0f2288c95495a31869f277b0d415442a9e54c9e96d440caf241763f976a729d4 (by decide +kernel)
  have h := advance (base := 2631) (i := 1244) hp h 0xd25f11913a0aaec15b32044d359571194 (by decide +kernel)
  have h := advance (base := 2631) (i := 1245) hp h 0x9e7a9b8e4b0aa279ee72e35a571 (by decide +kernel)
  have h := advance (base := 2631) (i := 1246) hp h 0xd25b2ff110764454489363a59e2a92af6aecb02b070ed15444d1eb16f56920355f51e0fd80265b80df24b122c0905335f259289a6a29163576b0c1c818f1908e38004619d965d59ea4133db2b30d9f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1247) hp h 0xd251ebaf26431e58f19e7a29b0c2b7 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1248 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1248, Sat v (unpack (saved i))) :
    ∀ i < 1272, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1248) hp h 0xd258e37e88e48e26d1af5affa9ba9a13054c08bb1653a8f00b08735b95b79d987a878a419e13a9a3f9ef9ecaa88f38ebb1931eb2b30d9f6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1249) hp h 0xd25f1163bb02af69369e0b14435f27203f2655214c45bf28b0ab0ca24a299e78f176454c0a06d36d4b1131e320a2d3529f680230d0b15b9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1250) hp h 0xf11320b147643527818021380b1a650a045b (by decide +kernel)
  have h := advance (base := 2631) (i := 1251) hp h 0xd25b2ff119e79e2b14764f2aa0a3483687876b23518b36a8138802a650b145b0a0 (by decide +kernel)
  have h := advance (base := 2631) (i := 1252) hp h 0xd25f11affa9293662b77cf29ae7a75af244426d63e53a5a027a0e66a66a3466add46a773f2ba11a2932db0c3597836a8138802a650b145b75b0a09d933d767a4130db199f6b2b (by decide +kernel)
  have h := advance (base := 2631) (i := 1253) hp h 0xd25f11ab0076442445a7eb2369f6a20ed154b1488c88d88b88e1eb109b0fb11b0ab0cb1252aa2ca2da24a29a319f6d5490a23d5821571a59369e720362651e8a32190f917b45b09e59b1c691315b (by decide +kernel)
  have h := advance (base := 2631) (i := 1254) hp h 0xd25f1163bb02435a92936b149e0a8481bf2720351e655f2d55214c45b20b8027ed7678f30a054c6d46d1b12b0c98ca299e79d08ac6dd53e5ac69e0ac7777c162c2e0287 (by decide +kernel)
  have h := advance (base := 2631) (i := 1255) hp h 0xd25f11914a7f283adcb14a9b7642a29563a59e1b0aa3fa249ecf2e7c10efa6518545b44e0a0563711b112bfa2d9f62ad0ac5a8 (by decide +kernel)
  have h := advance (base := 2631) (i := 1256) hp h 0xd25f119e7a7e3a58c89e09e19e2a9ba3f9569ecb0af2e980a27a24af29ee640aa5f2f2e02c12d2712a1656341e9f644e1851445472ad2bf95e (by decide +kernel)
  have h := advance (base := 2631) (i := 1257) hp h 0xd25b2ff11a7ef233a59ecf2cf2eae727544477c62ff309a6a29290b0c2e470f55856345144e19818515f0ef7c7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1258) hp h 0xf11ab08e8d8fb24a9aa6e9dd415b129f28e288ca9e87fb0daecb17c8a83f6fa52daf5683add24552121d99640c4172b9903 (by decide +kernel)
  have h := advance (base := 2631) (i := 1259) hp h 0xd25f11ae3adc435b24b238c93a8af19f24291daa8887f528d8f94fadf9d4f32ae744453e5456be6bc6bb6cb3a38a89943af39fa2da3aa033993ab7a03c8992 (by decide +kernel)
  have h := advance (base := 2631) (i := 1260) hp h 0xf118c99373a8adca78a88af1f3377162baff69f95a4429dd5456bb (by decide +kernel)
  have h := advance (base := 2631) (i := 1261) hp h 0xf116ffb31aeccd99d07198e4407aa52b68fe8f840932b3009ec9eeaa341a8e895b (by decide +kernel)
  have h := advance (base := 2631) (i := 1262) hp h 0xf11ab05829421a5aa515740790a8e4b0a (by decide +kernel)
  have h := advance (base := 2631) (i := 1263) hp h 0xd25f11ab0af5a6e7db3c1a8da0a88eaecc8a6fc3a33c3a337e53d13a48ee (by decide +kernel)
  have h := advance (base := 2631) (i := 1264) hp h 0xd2590a1571ed174ae994f3c0885f37add52121d98d98f34a994a24a273afd6d99a8ebaa541ea1638b (by decide +kernel)
  have h := advance (base := 2631) (i := 1265) hp h 0xf11a31b31aec51163bf359d044d77155df36f38b0a8e4a9b9db407994873aa5af5ad6adda5752108021d6891e78f825321e99a999aa38e8b1041a4098fe (by decide +kernel)
  have h := advance (base := 2631) (i := 1266) hp h 0xd25b2ff11ab02fc8786ff7d5300b31affaf6aec9d0cd951e5829ec44d9a61a9aa41c855f5768d919079846151359e62bb2b66265832d35980b783aa56a853a444ae78e3400a419f641e30d8eb31e (by decide +kernel)
  have h := advance (base := 2631) (i := 1267) hp h 0xd25b2ff11ab0acd445448b31affaecf344350ed0f062b44da31f39928a11a292eb163386b0c1f61611a29dd8e68e831af3a94755d1a91795823b599921e521addaf57e66f93d2397 (by decide +kernel)
  have h := advance (base := 2631) (i := 1268) hp h 0xf115b77d6202ae80b008b6d16d46d3b0aa8dd6d90a3c1a245539cb82714c76b45b0a10b747046b (by decide +kernel)
  have h := advance (base := 2631) (i := 1269) hp h 0xd25b2ff11ab0acd8e2a5e54c54d90ab0c5458f18f87458d199432ba8421d3009cb1ed947a242a8d6da36a162d26452be (by decide +kernel)
  have h := advance (base := 2631) (i := 1270) hp h 0x6d46dda8d3af99421d1e7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1271) hp h 0xf11f34435a31b31affaf6aec63ba8f9d062b44d719f3577155df3cadd521f3e08b089a57acead660b8739db75cb0af3d (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1272 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1272, Sat v (unpack (saved i))) :
    ∀ i < 1296, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1272) hp h 0xd25f11f34435a31b31affaf6aec44df3bf3fa11a29386b0c9fb6d1a5e13008908b54553aacea570b087875bad65b755d60b873add6fa2a33b58d19d95219dd2d5999a4121e75f643a36b0e1ee910 (by decide +kernel)
  have h := advance (base := 2631) (i := 1273) hp h 0xd25f117d56ff9398782fc51eb31af6aeccd953a9d044d9fb3d76a36a855fa0a78365a6a633c3009ec359334a16a349fe33d30d9f6b2b3576b53489eb78d372 (by decide +kernel)
  have h := advance (base := 2631) (i := 1274) hp h 0xd25f11af5ae7a73ae37d6ae86f96fc4449d09db53e5526e520180228a2b89fb3d7a0a3a33b680b28b2d5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1275) hp h 0xd25b2ff11ab05822ff942adcae7a7394774db2daa57994442a89949514076c05525472c121d2af6e5a0a1ed2db647 (by decide +kernel)
  have h := advance (base := 2631) (i := 1276) hp h 0xf11b30 (by decide +kernel)
  have h := advance (base := 2631) (i := 1277) hp h 0xd25431 (by decide +kernel)
  have h := advance (base := 2631) (i := 1278) hp h 0xd25432 (by decide +kernel)
  have h := advance (base := 2631) (i := 1279) hp h 0xd25a2c (by decide +kernel)
  have h := advance (base := 2631) (i := 1280) hp h 0xd25a3f (by decide +kernel)
  have h := advance (base := 2631) (i := 1281) hp h 0xd25a15 (by decide +kernel)
  have h := advance (base := 2631) (i := 1282) hp h 0xd259f8 (by decide +kernel)
  have h := advance (base := 2631) (i := 1283) hp h 0xd259aa (by decide +kernel)
  have h := advance (base := 2631) (i := 1284) hp h 0xd2592b (by decide +kernel)
  have h := advance (base := 2631) (i := 1285) hp h 0xd2586f (by decide +kernel)
  have h := advance (base := 2631) (i := 1286) hp h 0xf11ab0580 (by decide +kernel)
  have h := advance (base := 2631) (i := 1287) hp h 0xf11442 (by decide +kernel)
  have h := advance (base := 2631) (i := 1288) hp h 0xf11ab0c8a (by decide +kernel)
  have h := advance (base := 2631) (i := 1289) hp h 0xd25b2fb20716 (by decide +kernel)
  have h := advance (base := 2631) (i := 1290) hp h 0xf1144d (by decide +kernel)
  have h := advance (base := 2631) (i := 1291) hp h 0xf1144e (by decide +kernel)
  have h := advance (base := 2631) (i := 1292) hp h 0xf1143a (by decide +kernel)
  have h := advance (base := 2631) (i := 1293) hp h 0xd259f5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1294) hp h 0xf11444 (by decide +kernel)
  have h := advance (base := 2631) (i := 1295) hp h 0xd25a2d (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1296 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1296, Sat v (unpack (saved i))) :
    ∀ i < 1320, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1296) hp h 0xd25a16 (by decide +kernel)
  have h := advance (base := 2631) (i := 1297) hp h 0xd25a41 (by decide +kernel)
  have h := advance (base := 2631) (i := 1298) hp h 0xd25a43 (by decide +kernel)
  have h := advance (base := 2631) (i := 1299) hp h 0xd259ac (by decide +kernel)
  have h := advance (base := 2631) (i := 1300) hp h 0xd25870 (by decide +kernel)
  have h := advance (base := 2631) (i := 1301) hp h 0xd25b2fb20891 (by decide +kernel)
  have h := advance (base := 2631) (i := 1302) hp h 0xf11437 (by decide +kernel)
  have h := advance (base := 2631) (i := 1303) hp h 0xd25b2fb20688 (by decide +kernel)
  have h := advance (base := 2631) (i := 1304) hp h 0xf11439 (by decide +kernel)
  have h := advance (base := 2631) (i := 1305) hp h 0xd25b2fb20616 (by decide +kernel)
  have h := advance (base := 2631) (i := 1306) hp h 0xd25b2fb207ef (by decide +kernel)
  have h := advance (base := 2631) (i := 1307) hp h 0xf11ab0acd745 (by decide +kernel)
  have h := advance (base := 2631) (i := 1308) hp h 0xf11435 (by decide +kernel)
  have h := advance (base := 2631) (i := 1309) hp h 0xf11b41 (by decide +kernel)
  have h := advance (base := 2631) (i := 1310) hp h 0xf1145b (by decide +kernel)
  have h := advance (base := 2631) (i := 1311) hp h 0xf1145e (by decide +kernel)
  have h := advance (base := 2631) (i := 1312) hp h 0xd25a0a (by decide +kernel)
  have h := advance (base := 2631) (i := 1313) hp h 0xd25423 (by decide +kernel)
  have h := advance (base := 2631) (i := 1314) hp h 0xd2598c (by decide +kernel)
  have h := advance (base := 2631) (i := 1315) hp h 0xd2585a (by decide +kernel)
  have h := advance (base := 2631) (i := 1316) hp h 0xd25b2fb20326 (by decide +kernel)
  have h := advance (base := 2631) (i := 1317) hp h 0xf11445 (by decide +kernel)
  have h := advance (base := 2631) (i := 1318) hp h 0xd25b2f947 (by decide +kernel)
  have h := advance (base := 2631) (i := 1319) hp h 0xd25b2f3b9 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1320 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1320, Sat v (unpack (saved i))) :
    ∀ i < 1344, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1320) hp h 0xd25b2f824 (by decide +kernel)
  have h := advance (base := 2631) (i := 1321) hp h 0xd25b2f8d9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1322) hp h 0xf11461 (by decide +kernel)
  have h := advance (base := 2631) (i := 1323) hp h 0xf1144a (by decide +kernel)
  have h := advance (base := 2631) (i := 1324) hp h 0xd25b2fb20327 (by decide +kernel)
  have h := advance (base := 2631) (i := 1325) hp h 0xd25b2fb20328 (by decide +kernel)
  have h := advance (base := 2631) (i := 1326) hp h 0xd25b2fb2096a (by decide +kernel)
  have h := advance (base := 2631) (i := 1327) hp h 0xd25b2fb20252 (by decide +kernel)
  have h := advance (base := 2631) (i := 1328) hp h 0xd25b2fb201bb (by decide +kernel)
  have h := advance (base := 2631) (i := 1329) hp h 0xd25a11 (by decide +kernel)
  have h := advance (base := 2631) (i := 1330) hp h 0xd259a6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1331) hp h 0xf11ab0acd1a1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1332) hp h 0xf1143f (by decide +kernel)
  have h := advance (base := 2631) (i := 1333) hp h 0xf11440 (by decide +kernel)
  have h := advance (base := 2631) (i := 1334) hp h 0xd253d2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1335) hp h 0xd2586b (by decide +kernel)
  have h := advance (base := 2631) (i := 1336) hp h 0xd25928 (by decide +kernel)
  have h := advance (base := 2631) (i := 1337) hp h 0xf11ab0584 (by decide +kernel)
  have h := advance (base := 2631) (i := 1338) hp h 0xf11ab0582 (by decide +kernel)
  have h := advance (base := 2631) (i := 1339) hp h 0xf1143d (by decide +kernel)
  have h := advance (base := 2631) (i := 1340) hp h 0xd25a29 (by decide +kernel)
  have h := advance (base := 2631) (i := 1341) hp h 0xd25953 (by decide +kernel)
  have h := advance (base := 2631) (i := 1342) hp h 0xf11451 (by decide +kernel)
  have h := advance (base := 2631) (i := 1343) hp h 0xf11453 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1344 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1344, Sat v (unpack (saved i))) :
    ∀ i < 1368, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1344) hp h 0xf1100a (by decide +kernel)
  have h := advance (base := 2631) (i := 1345) hp h 0xf11455 (by decide +kernel)
  have h := advance (base := 2631) (i := 1346) hp h 0xf11ab0acd1a2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1347) hp h 0xf11448 (by decide +kernel)
  have h := advance (base := 2631) (i := 1348) hp h 0xf1145d (by decide +kernel)
  have h := advance (base := 2631) (i := 1349) hp h 0xf11011 (by decide +kernel)
  have h := advance (base := 2631) (i := 1350) hp h 0xf11ab0acd1a3 (by decide +kernel)
  have h := advance (base := 2631) (i := 1351) hp h 0xd25b2f7c7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1352) hp h 0xd25b2f8b3 (by decide +kernel)
  have h := advance (base := 2631) (i := 1353) hp h 0xf11cd9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1354) hp h 0x2a2ae3af179954553e6be6ba28a9db98f34a9943afa8df683a33c33b679e99a6cba27a0fb0aa0175c3cbace3d1f8c7a71bc14a (by decide +kernel)
  have h := advance (base := 2631) (i := 1355) hp h 0x956f8475c68ba01f5487aaddb31ace25d07a9d0089f8c55d6ddf639d821e92f6fc6fa3a33913b679e99aa0f2cb1bc2a354514a7a73d13cb6cb (by decide +kernel)
  have h := advance (base := 2631) (i := 1356) hp h 0xaf2ae7adcf64b31aec62cf3463e0eaf56af19d0f52a31f5fa6a532a73552640f4177155df922b89fb3d7f68f42add521f43f9390d9db4076f96baaaa9345452a02a32cb1559462a48d12d2f58a36a0b2e96f3 (by decide +kernel)
  have h := advance (base := 2631) (i := 1357) hp h 0x2fc87830053a9ec6a8359783 (by decide +kernel)
  have h := advance (base := 2631) (i := 1358) hp h 0xb31afff34adc62ba3177cf40af2ae763ef5627af94f793863e032d2cb32b2cef95f6e7712a8ae379953e3b528b999 (by decide +kernel)
  have h := advance (base := 2631) (i := 1359) hp h 0xf4ff6da7ef64f3169ff96f34a310ed88bb0a90a1571ed1a5233f8252888ea8d3c188dd6da2482710c (by decide +kernel)
  have h := advance (base := 2631) (i := 1360) hp h 0x2fc878a7ea7753a6a828055214cf6669e27754c63c6d16d36d4b0ab0ca8d9809303c1a849d06dd5ac77762c4642832a27991dad6d470a249cb82776b0b70a1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1361) hp h 0xf82f6e60ba661a51a9a5779908b8c96d16d26d4b0ab0fb12f47f6ba3111d980f54188f5355dae89d0f3e521add7d6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1362) hp h 0xae7a5e08954d54ca67af665620da7ef79f485458f8277af5f5e1db5921301cd5131be6a253af31bd6873878b0aa84f999cba24d6dd54711563f8919ef5ba3641eaa5b1b8f2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1363) hp h 0xaf551e8e2b2490a655b0c55393014ca84f66202528a5b689f9a6dd20e6d3d6da249149cb76b0a16d4a8d3c18270b74705ac80e8b728953eae3771464 (by decide +kernel)
  have h := advance (base := 2631) (i := 1364) hp h 0xf31b0ab0ca7ef97adcf64f96f34a77a31930a849d063bf98f99f9ba67add7ea521d6da249cb8f854df3e (by decide +kernel)
  have h := advance (base := 2631) (i := 1365) hp h 0xbd66d153c54c130277 (by decide +kernel)
  have h := advance (base := 2631) (i := 1366) hp h 0xa7ef97f31f96f9db0cf84f9c (by decide +kernel)
  have h := advance (base := 2631) (i := 1367) hp h 0xb0a2b8af2af69802a21cd7995451da6c7148188f5317b563f66711719d6d892a2476b0a15a64664708270b7 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1368 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1368, Sat v (unpack (saved i))) :
    ∀ i < 1392, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1368) hp h 0x9563149db40796c6baaa52cb5452a39ec9eeaa395a8fc97240941ab10 (by decide +kernel)
  have h := advance (base := 2631) (i := 1369) hp h 0xaf1a31a77fa0b0ab0c2b83fa9302a295aa84545b0e9d0f9f7996be6bc79e3c1a8d39ff68712d543a35639863c3f5318ca339613a43d114a7a7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1370) hp h 0xadca7eaf1f31f96f97f9eaf263ef34a312756a277c62f0e6655fa1f7af84363b0c28d70f563f53f861851980ef290958f8f15f5582e49ec2a35456ba14b3977a9f7e (by decide +kernel)
  have h := advance (base := 2631) (i := 1371) hp h 0xf4ff56f6df73f4ea92f64fa269fae7a84f46f4cf49f47f489cca0f166b0f9e19d81a988c2bab018e2f6ff6eaf6aec644b0c1ebf842039e751e7e6a9c179f506de1548e740ff5a6593323520fd90033030a9f3b26804 (by decide +kernel)
  have h := advance (base := 2631) (i := 1372) hp h 0x7ad6d22baaffaf6aecb01a9a08b08954c1308e2a57ace53ab0c75e75faeef849e7a9c8f140fb15b1758df5ab26a9ef789f341e415f4d128f7c5116448eb31e30af5060a1eb203f14 (by decide +kernel)
  have h := advance (base := 2631) (i := 1373) hp h 0x6a8138f46b2cf47f48ae3b0f26aafe6aa6acf74a7e27688cb31af69cc0b0a0f98faf7a9a8c9118f54080681a6b1db51362b77c6a4a65f6675ab0cf849e77728092f875e3419dc30af5a9f3b26b157640a00b1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1374) hp h 0xaffa7dadcf49f47f4862ba7eb0f9e177cfa4af2a7563f2d07972a8f6e26d53a5a06a43440ea681a6b20346646afa57813529e7f7a78b6ae34c (by decide +kernel)
  have h := advance (base := 2631) (i := 1375) hp h 0xf4ea7efa2f64f4bf49f47f48b0f9e1a9afa3fa671088c7e9959954563277656b0cf53f8754cf8418519c1046d29e71a9af2a9cf7063f40f1092d0f5a36f52922723b9f3b260ef2e07c3 (by decide +kernel)
  have h := advance (base := 2631) (i := 1376) hp h 0x9378c9adcf6455d1da179528adf38a3af994803521addaf57e66faf7e39e (by decide +kernel)
  have h := advance (base := 2631) (i := 1377) hp h 0x9376ff7d5b31aeca31f91f5051e9cc9d0f463d78e2a0ff689d88002f765d (by decide +kernel)
  have h := advance (base := 2631) (i := 1378) hp h 0xf64a6e521f5dfa7fa2878f47b0f88caecf5255daddaf56fa39ef7e7e6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1379) hp h 0xb31affaeca7df64fa29cc9d062bf52f46a0ffa898ffa977155d179faa21d2458e23d79d8f686f9934 (by decide +kernel)
  have h := advance (base := 2631) (i := 1380) hp h 0xf4ff56f73a7efa7f64fa269fae7f46f4cf49f47f48166b0ff8e88cb31aec9ccf52a0f56918f0f28ea5fc1fcf7752d681fabf79f84b0c6018e29d88fa3fe981f6980093465d6f951e55d7d5 (by decide +kernel)
  have h := advance (base := 2631) (i := 1381) hp h 0x7ad6d2b31affaeca8f9cca5e54d54cf525458c9a31f46f4aa0f98f2baaf608b089ace13053a87855da620ecf648f6a2ef5a8f0a34644a570b0ad66f99d875ab0b60f5b765252190c21d1ed (by decide +kernel)
  have h := advance (base := 2631) (i := 1382) hp h 0xf912b86ff28a77153eae3 (by decide +kernel)
  have h := advance (base := 2631) (i := 1383) hp h 0x9376ff2fc8787d5a3153a51ef46f476a80f965e65db0ff53344560f75305563f71f70710f50798233b31afffad2f75139cc62baf2a0f7841d31cd9d835c6b00f79fa309f5fa2ea6af5a5329f39ef68a9fe23525f (by decide +kernel)
  have h := advance (base := 2631) (i := 1384) hp h 0x994b31aecaf1fae9d0f522a03d7f689343a17a9800faff6e55d2a86f95459db14b75c1c0acef67 (by decide +kernel)
  have h := advance (base := 2631) (i := 1385) hp h 0x9376ff2fc8787d5b0fbd6a3153a51efadb31affaecf466ae6b0af29ccf52f50a0f3651cd3050f7f5fa6a5325606a86a3309f707842f79d868a35c9faa2ef5a9f39ef9fe23525f (by decide +kernel)
  have h := advance (base := 2631) (i := 1386) hp h 0xb31affa7dadcf64b0f9ccfa2af1fadf46af2a0f62b77c63f2d0a7238a3af288fb0f7af84b0cf5578b7a2fb1f6e2a85456ba9d89fd75aacef671c014b7a9f7e3c46c7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1387) hp h 0x14b7a9f7e39e6bbaf1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1388) hp h 0xadca7efacfa2f4bf49f47f48b0ffa7fb295d710563f8719cfb35452a288c27627727b28055254c15c6d22b8954af290963e6438f796e3fef697be (by decide +kernel)
  have h := advance (base := 2631) (i := 1389) hp h 0x70530887ff4ff56a7efb462a6a269fae707677e77d776f6031aae27ad83763c34130a94d981832b0cf91f849e7a9c8f140fb15f5ab269f3 (by decide +kernel)
  have h := advance (base := 2631) (i := 1390) hp h 0x9f2a31fb4076f56af7f54ae7118fb5f50a6216f0ecf6e7af1a9b1211df6b (by decide +kernel)
  have h := advance (base := 2631) (i := 1391) hp h 0xaecf4efb4076f56f52f54f60ae7ae2fb6b24b143a59369e09ecaf9aa411816f55feda63c8f19e7f84b0c833400b26f593a99efaa883b31e30d9f6b2bb198f3 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1392 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1392, Sat v (unpack (saved i))) :
    ∀ i < 1416, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1392) hp h 0xa319f2999a7efb4076f4faf7b23aa3f5ef54f6069f118a3a656ae2b2b838a883a8fb77eb776b1262af6b87f11d1a9f6e16ff50563f53183730 (by decide +kernel)
  have h := advance (base := 2631) (i := 1393) hp h 0xf4ea7efb4076f4ff5ef5469f656fb77eb7ea7e8776b12b11b0c62d62af6bf57f8411d9e71a91c6f6e87a9ec8ac8b0fb8b24b1459b62609ef6617b72a183 (by decide +kernel)
  have h := advance (base := 2631) (i := 1394) hp h 0xfb4076f56f5ef60ae7656ae2fb9f47f48b0f9e17ad7e9837a9a63c0ecaec832a62b0cf50f849e7a9c8f140fb15b17f5ab26a9e9f341e30a83b31e (by decide +kernel)
  have h := advance (base := 2631) (i := 1395) hp h 0x3a88c9a886357ada66 (by decide +kernel)
  have h := advance (base := 2631) (i := 1396) hp h 0xfbafb4f56f44ae77ac (by decide +kernel)
  have h := advance (base := 2631) (i := 1397) hp h 0xa621740ec7af7aea8dd6d3c1a2494a (by decide +kernel)
  have h := advance (base := 2631) (i := 1398) hp h 0xb0af5d90a5531570761a5f5ef82656fbdf917ea776d6d62aa2487855df8662e8b7738 (by decide +kernel)
  have h := advance (base := 2631) (i := 1399) hp h 0xf4ff6dfb4076f5e656f56fbafbc69fae7fbbfbea31f47b0f7e9f91a620ec7ad (by decide +kernel)
  have h := advance (base := 2631) (i := 1400) hp h 0x16f703b19118f71f54511513aee79a5e19ec7338ad0c30a0767 (by decide +kernel)
  have h := advance (base := 2631) (i := 1401) hp h 0xaecf4ea319f2fb4fbfaf7b01b23fa455231a14c308f66f50a6216b0ec7ae7afb11b12f57f6ba3ab2bfc0877f6eaee1a951111df54 (by decide +kernel)
  have h := advance (base := 2631) (i := 1402) hp h 0x2bbaffaeca7da319f2a752aafbfaf7937b2326d078f4e5a731a3085e1f500c070316ff711181dbf54a6b08010f682f66b11f57a3ab2bfc016b (by decide +kernel)
  have h := advance (base := 2631) (i := 1403) hp h 0x83824741584fa9e41740c9e9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1404) hp h 0x30a30b334f58a3aa03341 (by decide +kernel)
  have h := advance (base := 2631) (i := 1405) hp h 0xae2a6ba31f60b235131dbf71305334f588cea9e4158cab269f33ac703f50724fc4 (by decide +kernel)
  have h := advance (base := 2631) (i := 1406) hp h 0xa75429a25a319f2affaeca7d26d9e7af7fbfafe53a62aa9c77a779fc263a1cdfc5832837838681247b0d40f9dd0f784cf5a6fa330f5030a7dc9f351eb26f541181388a9352332fc3 (by decide +kernel)
  have h := advance (base := 2631) (i := 1407) hp h 0xaecf4efb4a7efbfa319f2f52af7b23569fc1fc6877f6eaee1a9511f7df54f6012a118ae2f5ca3ab2b93ca9e415838b0e2bb8572aa11b5461a61448d0 (by decide +kernel)
  have h := advance (base := 2631) (i := 1408) hp h 0xfb4fbf51162af5ef5426d878656118a7587a87f3a6b01b2355214cf6616ff50aec7e97eb7eab0fb12b11f47f6bf579ec11da3af781c8b2b09f59e09e (by decide +kernel)
  have h := advance (base := 2631) (i := 1409) hp h 0xf7df54f60ae2247b0ed6bf718d01a91a612a11bf5c857a36 (by decide +kernel)
  have h := advance (base := 2631) (i := 1410) hp h 0xb2bfb4fbf27688f07889684c27c2aa5468ad5a7fc95181f721065552151e80a9ec2a3f717da (by decide +kernel)
  have h := advance (base := 2631) (i := 1411) hp h 0xfb4fbffbbaf7b239e7fc8776b0155214cf6627763c7af7aeb12b11f6bd8ff57b0ea86a3a9d4b2b986fca71b563f5318c1a69ec8d088f62609e59e1c811df5451307a1db65520d (by decide +kernel)
  have h := advance (base := 2631) (i := 1412) hp h 0x877f6ea78f4eaee1a9511f5ef5465611d7ebf6bb12 (by decide +kernel)
  have h := advance (base := 2631) (i := 1413) hp h 0xb0e2bb2aa546144f711a919ef5ba3ab2b9868d018c1a6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1414) hp h 0x95a7e9318fb4aa34156569eca9ef5e3a5516513a9a7c2aef95491a9d4b0d40c976417 (by decide +kernel)
  have h := advance (base := 2631) (i := 1415) hp h 0xf89f53a7efbf185fcd (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1416 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1416, Sat v (unpack (saved i))) :
    ∀ i < 1440, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1416) hp h 0x4299f2f4e9e1fb4af7b23923fc7fccfc8776fcbfcefcf563711b11f57a3aa869d4fca71b (by decide +kernel)
  have h := advance (base := 2631) (i := 1417) hp h 0xa9baceb1475c7648f1626b0a0a063c09ea247af7ae59bb12320b1131e1c6f6b352f5711d8a79f6f540c330d5115e2aee (by decide +kernel)
  have h := advance (base := 2631) (i := 1418) hp h 0x14c8c89e0f6daecaa4f66f52fd19e7f7ff84b0c7acbbb75ba660ecae2400513a62b26f59f8355f3a91259eff781c8aa883b31e30d9f6b2b59e09e09f (by decide +kernel)
  have h := advance (base := 2631) (i := 1419) hp h 0xae2f6cf82b14afff4f8418f1834fb4a6a52d63cb0af54a271189eef46138aa5a3162d8a785477a35211a3203341a57aff588c89e041e144a2483b5479f62bf2ad (by decide +kernel)
  have h := advance (base := 2631) (i := 1420) hp h 0x9e7fb4fbfaffb148c83a59e0a9b84162a53aa6a9e276477bfd3f60bbb513532b0a1dba24a6b10f682683f66b1131ef579f630d3203528a70a05e20c3 (by decide +kernel)
  have h := advance (base := 2631) (i := 1421) hp h 0xaffaeca92fb4fbffd0f52b248c83a59ec936af9b02552fd2ad5a7526d62a53a778fd4f7ff7af79f8457632db0c305f6f888bbbae28339d9b26f593a99efaa883b24431ebbcf83f541251181791c813855f8a730d1909f6f72b2b59e (by decide +kernel)
  have h := advance (base := 2631) (i := 1422) hp h 0xfd5fb4fbffd0b24b148c8f9db0ab0cf849e790a6268f155314cf6609e63c7afb12f6b59b1c611df545115137761db27620d8a7655806521 (by decide +kernel)
  have h := advance (base := 2631) (i := 1423) hp h 0xf5ef54a6afbf6561187ea144b11f579f62bf2ad547 (by decide +kernel)
  have h := advance (base := 2631) (i := 1424) hp h 0x9e7fd5fb4a9b956b0afd0b24b149e0a24fd6a75fcc26d62a7768c8841276fd75131db20d6558a7521806 (by decide +kernel)
  have h := advance (base := 2631) (i := 1425) hp h 0xfb4fd8f84a9bb0c3adf71fd57e865620df5e1db513 (by decide +kernel)
  have h := advance (base := 2631) (i := 1426) hp h 0xa9cf64f7cf54f60affaecfbffd9f4eae2f4df49f47f48128b0f9e11a9837247fa4af7f6e40ff5a118f6f84ca7526d62a53a888779179332138330f503528a9b269f330a (by decide +kernel)
  have h := advance (base := 2631) (i := 1427) hp h 0x511513f5daee779a66fd9332f45f489e1a9a1cd877305f711dba6b832681b0ca5b0f7080f8452a51e0c09e7a9c83740ff5a42f52d82e5e183fb15b269f33bc7dc (by decide +kernel)
  have h := advance (base := 2631) (i := 1428) hp h 0xb31afffb4fd9f46f49f47f48b0f9cca0fa929d8fdbf60ae2832b0cf849e7fda (by decide +kernel)
  have h := advance (base := 2631) (i := 1429) hp h 0xf4efb4fd9f4bf47b0ffdc7e9710656563f5ef8751319c1a9f7120d1db (by decide +kernel)
  have h := advance (base := 2631) (i := 1430) hp h 0xfddfbffb4a62ae80ec7ac7afb0ab0ca8db12854f843c1f6b11a9d011d1741a51c91be87ef81f82a6efbe14cf665928f854d4b77aed6da248dc4d21480545451602a42e9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1431) hp h 0x7acfddfb4f44 (by decide +kernel)
  have h := advance (base := 2631) (i := 1432) hp h 0xb31afffddfb4fbba31fdfb0ab0cf91f846ff9d0fbefdef54516511513aeea667985e08790c047b08048268914cf667afa8d3af3c13b591991c1f11f224525368276bd6d0a1a240c88dc (by decide +kernel)
  have h := advance (base := 2631) (i := 1433) hp h 0xa9afe0fddfbffb48328c93a8f91b0d635a88aef8389d49dd4156faa9eafeaeefae24799640c41784f (by decide +kernel)
  have h := advance (base := 2631) (i := 1434) hp h 0x2fc98f994832a78a273affb4a8df6898da24d6d83b39f34a99aaa53b641e3a3f5cceaf8ef9112a6fbf7dafe511aee (by decide +kernel)
  have h := advance (base := 2631) (i := 1435) hp h 0xb0a2b8fddfbffb48542a2f9111a6351a5af0f823fa838b0e174fe2faeaeeafe87e6fc6fb3c139fa8df683a33c383bd6d85711b17688683ea333d13a4 (by decide +kernel)
  have h := advance (base := 2631) (i := 1436) hp h 0xfddfb4f53721563b0c70f3009ec8d4aa3798513f60ae283895b41a9ee (by decide +kernel)
  have h := advance (base := 2631) (i := 1437) hp h 0xa7efbffb4b31aecfe0f54f609d0f52ae271956954a6ddfe1a31fe32438349db407aa584a4098452cb98332bfe455d6f9afeaee62d28b99999a41aaa383895b (by decide +kernel)
  have h := advance (base := 2631) (i := 1438) hp h 0xa7efddfbffb4affaecfe0f7cf83f60fe56fff52696ae2f7ff7af79f9155f56926812512218ff8a9dd8382bb2fc87862a53a77832d305f716c02a39ecaa4576833400f591904b34b61c8f7259eb2b9f62ad30d33d77d8a428641c727 (by decide +kernel)
  have h := advance (base := 2631) (i := 1439) hp h 0xf64f7cf83f60b31aec696ae2f52fe0fe5f7ff79f84125268386b0c122f8a9ddfe655d179836838f6e1a9f823b52bb99928b62daeeafe8886f9f7e397 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1440 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1440, Sat v (unpack (saved i))) :
    ∀ i < 1464, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1440) hp h 0xb24b239373a87c2afe4299f255da889196fa6fcd8f3af3a36fb70539ff57a3a880a033c83999183ab (by decide +kernel)
  have h := advance (base := 2631) (i := 1441) hp h 0x8d4aa54078d0b2b9f672130d33d (by decide +kernel)
  have h := advance (base := 2631) (i := 1442) hp h 0x93b7d5b31a7d9d0f71f53f48919fb4305fe751651e1f120f6fff919fb9393340f7f5f689a6a53255ff58a349fefe994191c1f225325d68b40733faaa1870fe69593fa368d7a0b2671f391e945 (by decide +kernel)
  have h := advance (base := 2631) (i := 1443) hp h 0x9cb91476b1f124510ff660a1683a8d3c18dc0c8 (by decide +kernel)
  have h := advance (base := 2631) (i := 1444) hp h 0x1f1b14adcaefafe9199166fa6fca9b93b9643af879a8d38af68f493a3a313b6a61712fe75187c92dd91da27a0f391b0a87e75ca01708ace3cbf8c3d11bc886176 (by decide +kernel)
  have h := advance (base := 2631) (i := 1445) hp h 0xb0a245feba24d6d682 (by decide +kernel)
  have h := advance (base := 2631) (i := 1446) hp h 0xb31affafef53798fe8a31fea5e087955d0c06f96fa0809dbf5ffec47b4826fca6a53268bfed3d8f689fb9d875cacef8ca013a339187e25d1f23b691da0f1bc7081763cb8863d1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1447) hp h 0xb31affaeca7efddfb4f52569fe7516511513aee798afef7177877afe8a31feef84b0cf793863e032d30555d5e06fa0c09dd0806808793b591c1f2253113f8cace24975f (by decide +kernel)
  have h := advance (base := 2631) (i := 1448) hp h 0xb24aecfeff64f7cf60fddfbff52f4df49f47ae2128b0f83afad8c9635aef38a3af93755d179a9a832b0cf84994faeaeeafe8886faf7e39e (by decide +kernel)
  have h := advance (base := 2631) (i := 1449) hp h 0xb0afddfbffeff7cf60f46f4df47f48ae2a27128b0ff91179ff0fad83a98ffaeaeeafe8886faf7e39e (by decide +kernel)
  have h := advance (base := 2631) (i := 1450) hp h 0x9348a477d62a873 (by decide +kernel)
  have h := advance (base := 2631) (i := 1451) hp h 0xf64f7cfefb31aecf46f4df481289ccf8ea0ff60a7eff1f5256918fae22438329d88473fef69981ff2 (by decide +kernel)
  have h := advance (base := 2631) (i := 1452) hp h 0xb0c245f841f1919 (by decide +kernel)
  have h := advance (base := 2631) (i := 1453) hp h 0xfddfb4b31affaecff3516511513798aeff71feff46f47f48b0f9cc779c1faeef4af49a0f26aafe88433238a3aff9030587b3b855d5e070a6fd6fa6f99d80c0080681ff475aace9fdf671151c0258238528ab61792204a8888652f7e3a24df3cf3c4f68a059dcf5a91e1f33074e72233d89dbf7a42c369 (by decide +kernel)
  have h := advance (base := 2631) (i := 1454) hp h 0xf5ef54ff5fddfbfa776567eb7e97e8a8db12a88b0fb0ab0c3a8f47930a31a843c17eaf6b85411a1a5f81f82d6da249cb11d8dc8f81c91485452a22a42e954d4d22b81604b7054 (by decide +kernel)
  have h := advance (base := 2631) (i := 1455) hp h 0xff6ff5fddfb4516513aef9d47c23a8a8895a415a9e31891a97640c417 (by decide +kernel)
  have h := advance (base := 2631) (i := 1456) hp h 0xb0ab0db0cff6ff5fddfb4ff7f84516513a3198056a1881a5f825187c9af007a0f92161f19193af914a249162ddcead5441eaa591da27 (by decide +kernel)
  have h := advance (base := 2631) (i := 1457) hp h 0xb0ab0cff6ff5fddfbffb4f84516a77513930798a845459d0a5eff8f53563712b0d5116dd17b719711a8d3af9191f1ff7a31776a6e279f6689220f3c176b65551e87e0a15228107d50d48b4a24d6d60b (by decide +kernel)
  have h := advance (base := 2631) (i := 1458) hp h 0xb0cff6ff5fddfbffb4f84516513798545f71a5fff9f4bf47b0f710563f87aefcf57e90f8104229238528a5b6813af9191f1245 (by decide +kernel)
  have h := advance (base := 2631) (i := 1459) hp h 0xffaff6ff5fddfbffb431451695670f9545134079db563a25798aa5792f8696c545ad4ae4a559d08d49cd0806892531f223452867397291d9a2195f8a81840941a (by decide +kernel)
  have h := advance (base := 2631) (i := 1460) hp h 0xffaff6ff5fddfbffb4314955954513a25798545f71a5fae4ffbf7a32c36351670f7e80f8386563f861001982211a91f2f8191c3b8aa4400f5936991e2231f3 (by decide +kernel)
  have h := advance (base := 2631) (i := 1461) hp h 0xffaffcf46f4bf48ff6ff5954fddfbffb4513798545a5fae43149cc96e3fef69b127eb0f87123213659a29d86baad4a55093f8719c104f8e229819673528238f71 (by decide +kernel)
  have h := advance (base := 2631) (i := 1462) hp h 0xffda7df62f75f89f53b14b17b23a9e41595ab0e7fd18c1a69ec966b19b2ba3af5bf5719e346f784e658d069f8d (by decide +kernel)
  have h := advance (base := 2631) (i := 1463) hp h 0xffda7df61f5ef7df54b0696465cb14b17b23a9e41595ab0effe09158df7812af5ca3ab2bb199669ec1a685711b (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1464 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1464, Sat v (unpack (saved i))) :
    ∀ i < 1488, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1464) hp h 0xffdf76b19b2ba3af5b19ef781a958e82607e109f5f52924d23a (by decide +kernel)
  have h := advance (base := 2631) (i := 1465) hp h 0xffda7df89f53f87fffb06964185b14b17b23a9e41595ab0e742b249f20010009669ec1a61b218c342f6ab121b619ef5ba3a986 (by decide +kernel)
  have h := advance (base := 2631) (i := 1466) hp h 0xffdf62f51f75a6734451ef47a31962a8f5cc3464c765f0582182349ec966e07471529021a5b5d7f5f (by decide +kernel)
  have h := advance (base := 2631) (i := 1467) hp h 0xffda7df62f51a77a67b06a9b930a84964b15b17b26a9ef4eb14b2a41595ab0efff51e002000093564569a54a555ccb259ce96cb239d17235f532f37300300066ff579f3a3ab2bb199669ec6782a379a23452951323b2278be1d762c285 (by decide +kernel)
  have h := advance (base := 2631) (i := 1468) hp h 0xffdf62f5ef8365c125f7858ef8d0694e4 (by decide +kernel)
  have h := advance (base := 2631) (i := 1469) hp h 0xffdf62a67f53f8651e18510010922352a23d (by decide +kernel)
  have h := advance (base := 2631) (i := 1470) hp h 0xffdf76f62f51f75a67004000b169629633a59e49ecf59966b07b19b1bb2baa59f641e9e7f7ff7af84369b0c33f00500051e65d3ad8263a99ef968a98006000093569a547274c521905823d52aa5b4720215d5680 (by decide +kernel)
  have h := advance (base := 2631) (i := 1471) hp h 0xffda7da78f62f6ca77a6793095651e007000f53a84b0af7da8f9d0962322a3196c9809cba7f188a2465c1a5f82941d6db1a965a36f5cf5b12a3331be31d592f8d0694e6 (by decide +kernel)
  have h := advance (base := 2631) (i := 1472) hp h 0xffda7df5df62f75a6ef86f64f5ef7d00700073f62a0f8a8f78ca5f962a3100800033f4079db40477daa5f7bb12b1b1029668109ec28d1952a3f8a5459ddf4f95a6a2b0ed82f5cf5912a36a1b64e8ace069f8d (by decide +kernel)
  have h := advance (base := 2631) (i := 1473) hp h 0xffda7da77f820070009ec1a5a8f966962322b1ba3196caa5407930956a84b0a9ce11a855 (by decide +kernel)
  have h := advance (base := 2631) (i := 1474) hp h 0xffda7da77930956a84b0a9d09cba24a36f5c12a1be (by decide +kernel)
  have h := advance (base := 2631) (i := 1475) hp h 0xffda7da78f5df51f75f61a6e007000f64f5ef83a8f62a962322a3196c009000093091a55acead4f7df5459200a000941b1a96500b00033f4049db40777db12f7b792aaa1b6102b1e9680f16352a312a81028d7c9f5ca369ef2a42862e978c36da83569727867122f8a9dd95ab0e40d (by decide +kernel)
  have h := advance (base := 2631) (i := 1476) hp h 0xffd966b07005000 (by decide +kernel)
  have h := advance (base := 2631) (i := 1477) hp h 0xffda7df5df62f61a6ea67b2bf5a0f851e959b19d82a5ff64f83b0f96662af479ec77d00c0006a2f7ff7a429f4f125363545f782a328d13af86091569ace5901b6968b129ef41c2a4727286 (by decide +kernel)
  have h := advance (base := 2631) (i := 1478) hp h 0xffda7df5df62f74f75a6ef64f5ef7c00700062a0f8a8fa5f962a31f8300c000f7af8436333f66669677df7f26800d000b1a9ec965125122f8a9dd95ab0e00e000a36f5936a4e8069f8dace1b6b12f6a3396a2f4f5452a328d6b0 (by decide +kernel)
  have h := advance (base := 2631) (i := 1479) hp h 0xffdf5df51a6ef8200f0000070001a5188157f53093a54a555f6f6d5cd2337985132a253a2836b21d362c (by decide +kernel)
  have h := advance (base := 2631) (i := 1480) hp h 0xffda7df76a78f5df62f51f6cf74a77303a67f8500f00000700051ea8f962322930956a3196c93ba849cbb0a9199ce9d0980a7f90ba2432c010000941b1a965a36f5bd6d33331d65f216233826528a5ba5cab6131f4f1f14a1adc7a96896a577c6332965d92a854514b19ef8909356aa544700210584c7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1481) hp h 0xffda7df5df62a67f8601100000f00073fb0c40790d954bd6aa5a25f4fb1b131966a5c9ecb362818b7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1482) hp h 0x2a32a428d99d2e9 (by decide +kernel)
  have h := advance (base := 2631) (i := 1483) hp h 0xffda7df62f51a67b2b01100000f000007000b19b0c9dba8f96695432291c9eca2596c6baad4a55093f8673fae49cb99d195b36221f8aab61f24a1adc793 (by decide +kernel)
  have h := advance (base := 2631) (i := 1484) hp h 0xffd6a277cf48f4f00f000007000545a8f79a2a332251396c62f28d99d9cba58ade083528695235267 (by decide +kernel)
  have h := advance (base := 2631) (i := 1485) hp h 0xffda7df62a67b2bf5af8601100000f000007000b19b0c40751ea8f966954aaa1003229eca25b1e96c9689ef014000012000015000d82b0e95a9ddf8a19599d9cba58ade528235267695083 (by decide +kernel)
  have h := advance (base := 2631) (i := 1486) hp h 0xffda7d01100000f000007000b0c4049db407a8f954b12aa5322a25b1b96c9669659ecf89016000a36f5b19ef8e1b6819ace673f8c52823407e113253 (by decide +kernel)
  have h := advance (base := 2631) (i := 1487) hp h 0xffda7df62f51f75a6701700001100000f000b2bf5a093b0c9db33f40751eb19a54a55954187966ad1ad4a259ec6737925285131da2342a3aedaaa0fe73b28d62f77cbd6f8bb1e9689ef2356950f02671f6921 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1488 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1488, Sat v (unpack (saved i))) :
    ∀ i < 1512, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1488) hp h 0xffda7df62f51a67b2bf5a01700001100000f000007000b19093564b0c9db51ea8f966a549549639ecad1a34673528a25018000569a83b089ef23596c36db3666722373e09799d9cba58 (by decide +kernel)
  have h := advance (base := 2631) (i := 1489) hp h 0xffda78f5df62f51f75a6700f00000700051ea8f962017000093a54a55ad1ad4011000019000a2ecae404b129db67379222f5285131da407aa5b1b9669659eca362342a3f5936a668221739097f5b2cbf651d30cdad56332c2296 (by decide +kernel)
  have h := advance (base := 2631) (i := 1490) hp h 0xffda7df76f62f75a67f88f8600f00001a0009ec51ef7af84966b07aa4100198b0c33fb194c5b2b185f821a9826109955400f599f652a36922323d (by decide +kernel)
  have h := advance (base := 2631) (i := 1491) hp h 0xffda7df51f75f6101a000f80f84b0c33f9ec00700001b000093091a55ace75b966b075694c5aa45f6b1958ef78163f8bbd653cb1b049400f596c0b2baa541e7272864b69f62ad (by decide +kernel)
  have h := advance (base := 2631) (i := 1492) hp h 0xffda78f5df62f74303a67f8500f00001a00001c00051e100429f7a941198363221234528a5cab6131f4f91c1f24a1adc13a28d2a35457a914b (by decide +kernel)
  have h := advance (base := 2631) (i := 1493) hp h 0xffda7df51f6101d00000f00001a00001c000f86f80f84093091b0ca54a55ace954ad1ad43f8b0e95a9dd6747945285132341da2a342ad8fb121b6163f8bbd653c73c28d62f77c1d7a836b5373 (by decide +kernel)
  have h := advance (base := 2631) (i := 1494) hp h 0xffda7df5df62f75f61a6701e00001d00000f00001a00001c000f8673951ef80f84569091b0c33face2a379a51365d28d62f77cbd6f4ff8b131163a5cf781b6528590b1223496822166836af599ef41c235727219 (by decide +kernel)
  have h := advance (base := 2631) (i := 1495) hp h 0xffdf5df51f7501d00000f00001a000f86f84093569b0ca5501f00033f4c505848202dad57ac6d1a661da528a5c131f4f545a5e (by decide +kernel)
  have h := advance (base := 2631) (i := 1496) hp h 0xffda7df62f51f74f75f61a6702000001e00001d00000f00001a00001c000339b08b00739f8651ef6a365091093b12acea54a551b6ad1ad4a9696595aa83f801639dd67452823422166836af59a369ef3732ebf8b53c6bb5457945130130006b562f1d7 (by decide +kernel)
  have h := advance (base := 2631) (i := 1497) hp h 0xffdf62f51f75a67020000b05b1532202100001e00001d00073900f00051e01a000f84b0c01c000b0e17ff8cacef86093a54ad175bd82f599d967352836a234668221 (by decide +kernel)
  have h := advance (base := 2631) (i := 1498) hp h 0x22000 (by decide +kernel)
  have h := advance (base := 2631) (i := 1499) hp h 0xffdf62f75023000f4df47344968b08f5ef7c65c1284e5069f8d590f78 (by decide +kernel)
  have h := advance (base := 2631) (i := 1500) hp h 0xffd023000b2cb1a9659eaf5a9ef3b0 (by decide +kernel)
  have h := advance (base := 2631) (i := 1501) hp h 0xffda7df5df62f75a6e023000f4bf47b0f344959f87f64024000f5e19c62a0f877ea5f65c6a2f4f13c54566e4e5069f8dace1b6b12f69411815370293f5a2a49ef (by decide +kernel)
  have h := advance (base := 2631) (i := 1502) hp h 0xffda7da78f62f74f75023000f46f4df483659a2b08b05f7cf5e025000b151289623a5a7f339f6ab121b6acef8cf8d76ccaef5aa34982b0b9549d8069f7b4e7102 (by decide +kernel)
  have h := advance (base := 2631) (i := 1503) hp h 0xffda7df5df62f75f61a6e023000f4df4bf47b0f344959027000024000f7cf5ef6402600057a091569ace1281b6b12f69411741370f5a9ef0f862a41c727a5f77e132f4f5452a4286 (by decide +kernel)
  have h := advance (base := 2631) (i := 1504) hp h 0xffda7df76f62f75a67023000f45f4bf47f48426b0f34436595902800051e65ef88f870250008214c6104b08aa93fb40f95442ff5a36fb0b99f22718510952923b9f3b26982b152169622339e0 (by decide +kernel)
  have h := advance (base := 2631) (i := 1505) hp h 0xffda7df76f62f51f75a67023000f45f47f48426b0f34436595902800051e65e029000093a54025000aa9b083fb40f56942ff5a4c699f058821968aa872721971f216233a989e0962b15b269f323b529a5b6815d5021471 (by decide +kernel)
  have h := advance (base := 2631) (i := 1506) hp h 0xffda7df62f75a67023000b2cf4bf47f48b1a34496502800051e65e02a000678f87a3652910436f22723523b9ef9f3aa9b263fbb15954962b0b3a5982233216 (by decide +kernel)
  have h := advance (base := 2631) (i := 1507) hp h 0xffda7df76f5df62a67023000b2cf4bf47b1ab0f96595d02800051ea3602b000f8752819c36f826104a5cadfab62271a9131cf5f81f4f13c2932a43b854591efb31f3adc4a1 (by decide +kernel)
  have h := advance (base := 2631) (i := 1508) hp h 0x2c000 (by decide +kernel)
  have h := advance (base := 2631) (i := 1509) hp h 0xffda7da78f75023000f4bf47f48b0f36595902a00002d000f5a9dc37040fa9cb169623a5f884cbcaef8aa2e19c1bc99ff8cace1b6b12411f69 (by decide +kernel)
  have h := advance (base := 2631) (i := 1510) hp h 0xffdf62f75a67023000f4734402800051e65eb15b17b26a9e9f341e23b727219 (by decide +kernel)
  have h := advance (base := 2631) (i := 1511) hp h 0xffda7df62f75a67023000f47f4834436502800051e66765e02a00067852902f000963962a343a5233216982b0b9541873fb73eaa99ef223235 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1512 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1512, Sat v (unpack (saved i))) :
    ∀ i < 1515, Sat v (unpack (saved i)) := by
  have h := advance (base := 2631) (i := 1512) hp h 0xffdf62f51f75a67023000f46f47f48b0f3443659a202800051e65e02e000564093a54ad10fa4c60580300005286739d85cc470a5b68aa8f963a3402168124296f5da (by decide +kernel)
  have h := advance (base := 2631) (i := 1513) hp h 0xffda7df51f75f61023000f45f46b2cf4cf4bf48b1a3659659a202800002e00057a091093acea55a54ad4ad1031000a3656e56a56942f741f6ab08b00b05b129efa341b6982166b0bf7395453c9d86ae22f6735287921d35131da6312a4293 (by decide +kernel)
  have h := advance (base := 2631) (i := 1514) hp h 0xffda7da78f62f51f74f75303a67f85023000f4bf47f48b0f36595902800051e02e00057a093a54ad1032000f59f5a9dc37040f6744cb66d741a9c528058229b16a492389639624950de9e4a300dd739097 (by decide +kernel)
  exact h
theorem contradiction {v : Nat → Bool} (hm : Model v inputs) (hg : Model v guard) : False := by
  have hp (i : Nat) : Sat v (readInput i) := mask_sound _ _ (premise_sat hm hg _)
  have h : ∀ i < 0, Sat v (unpack (saved i)) := by intro i hi; omega
  have h := section0 hp h
  have h := section24 hp h
  have h := section48 hp h
  have h := section72 hp h
  have h := section96 hp h
  have h := section120 hp h
  have h := section144 hp h
  have h := section168 hp h
  have h := section192 hp h
  have h := section216 hp h
  have h := section240 hp h
  have h := section264 hp h
  have h := section288 hp h
  have h := section312 hp h
  have h := section336 hp h
  have h := section360 hp h
  have h := section384 hp h
  have h := section408 hp h
  have h := section432 hp h
  have h := section456 hp h
  have h := section480 hp h
  have h := section504 hp h
  have h := section528 hp h
  have h := section552 hp h
  have h := section576 hp h
  have h := section600 hp h
  have h := section624 hp h
  have h := section648 hp h
  have h := section672 hp h
  have h := section696 hp h
  have h := section720 hp h
  have h := section744 hp h
  have h := section768 hp h
  have h := section792 hp h
  have h := section816 hp h
  have h := section840 hp h
  have h := section864 hp h
  have h := section888 hp h
  have h := section912 hp h
  have h := section936 hp h
  have h := section960 hp h
  have h := section984 hp h
  have h := section1008 hp h
  have h := section1032 hp h
  have h := section1056 hp h
  have h := section1080 hp h
  have h := section1104 hp h
  have h := section1128 hp h
  have h := section1152 hp h
  have h := section1176 hp h
  have h := section1200 hp h
  have h := section1224 hp h
  have h := section1248 hp h
  have h := section1272 hp h
  have h := section1296 hp h
  have h := section1320 hp h
  have h := section1344 hp h
  have h := section1368 hp h
  have h := section1392 hp h
  have h := section1416 hp h
  have h := section1440 hp h
  have h := section1464 hp h
  have h := section1488 hp h
  have h := section1512 hp h
  have last := h 1514 (by decide)
  change Sat v [] at last
  simp [Sat] at last

end Hinted

open TwoFour in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H1_R1.H3 := by
  intro g s hp noRun ends h0 h1 h2 h3
  apply Hinted.contradiction (model_of_constraints g s hp noRun ends)
  intro row hrow
  have v0 : value g s 1656 = g 6 7 8 := value_turn g s 6 7 8
  have v1 : value g s 1657 = g 6 7 9 := value_turn g s 6 7 9
  have v2 : value g s 1673 = g 6 8 9 := value_turn g s 6 8 9
  have v3 : value g s 1929 = g 7 8 9 := value_turn g s 7 8 9
  simp [Hinted.guard] at hrow
  rcases hrow with h|h|h|h <;> subst row <;> simp [Sat,Holds,v0,h0,v1,h1,v2,h2,v3,h3]
