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
def guard : DB := [[(1656,true)],[(1657,true)],[(1673,false)],[(1929,false)],[(4186,true)]]
def inputCode (i : Nat) : Nat :=
  let j := i / 48
  let block := (if j < 32 then (if j < 16 then (if j < 8 then (if j < 4 then (if j < 2 then (if j < 1 then 0x954080854080754090754080654080963080863080953090753090753080653080943090843080743080543090543080962080862080a52090952080942080842090742080542020732090632090532020432010651080a4108094109093109083109092109092108082109072109072108062109062103052109052108052103052102042103042102032103032102 else 0xa62180a6212096219096218096212096211086218086210076219095219095218095213095212085219085212085211075218075210065219065218065211094219094218094212084219074218074210064218064217064216054210093219093218083219083216073218073213063218053212053211043210087608096508086508076509086408076409095409) else (if j < 3 then 0x984190a74180974180b64190a64180964180864180764190a54190954190954180854190854180754190754180654190a83190983190973180a63190963190963180863180763190a53190953190953180853190853180753190753170753130653190943180843190843180743190743180643190643180643130a82190a82120982190b72180a72180972180a6219 else 0x763270763260763210b53240a53240953290953280953250953240853290853240853230753280753250653200b43250b43240a43270a43260a43240943290943280943250943200843290843240843210743280743250643270643210543200986190976180876180a95180a85190985190a75180975180a65190a65130965190865180865120765190765130a8419)) else (if j < 6 then (if j < 5 then 0x654210654200db3280cb3290cb3280da3290ca3290ca3280ba3290ba3280d93290d93280c93290c93280b93290b93280a93290a93280c83290b83290b83240a83290a83240a83200983290983200d73280c73280b73290b73280b73270a73280a73260a73250973280873280b63290b63210a63290a63280a6326096329096328096323086328086327086322076329 else 0xa74250a74200974280974250874260874220d64280c64290b64290b64280b64240a64290a64280a64260a64250a64240a64200964290964280964230964200864280864240864220764290764270764260764230c54240b54280b54240b54230a5424095429095428095425095424095423085429085427085426085424085422075428075425075420065426065424) else (if j < 7 then 0xa65280a65230a65220965290965280965230965220865280865240865220865210765290765270765250dc4280db4280cb4280da4290da4280ca4290ca4280ba4290ba4280d94290d94280c94290c94280b94290b94280a94290a94280d84290c84290c84240b84290b84280b84240a84290a84240a84220984290d74280c74280b74280b74270b74250a74280a7426 else 0xa76230976280876280dc5290dc5280db5290db5280cb5290cb5280da5290ca5290ba5290d95280c95280b95290b95280a95290a95280d85290c85290c85240b85290b85280b85250a85290a85280a85260a85210a85200985290985270985260985220c75290c75280b75290b75280a75280975280975220975200875260c65290c65240b65290b65280b65250a6529))) else (if j < 12 then (if j < 10 then (if j < 9 then 0xda7290ca7290ca7280ba7290ba7280d97280c97280b97280a97280d87290d87280c87290c87280b87280dc6280db6290db6280cb6290cb6280da6290ca6290ca6280ba6290ba6280ba6230d96280c96290c96280b96270d86290d86240c86290c86280b86290b86280a86290a86270a86230986290986270986250986230d76280c76280c76250b76280a76280a7625 else 0xd64380c64380b64380b64350a64390a64380964390964380964300864320d54380c54340b54380b54370b54350b54340a54340954390954380954360954330854390854340854330854310754360754350754330654310cba290cb9290da9290da9280ca9290ca9280ba9290ba9280db8290cb8290da8290ca8290ba8290d98290c98290b98290a98290db7280cb728) else (if j < 11 then 0x875360875320d65380c65390b65390b65380a65390a65380a65360a65310965390965380965320965310865360865320765370765350765330dc4390cb4390cb4380da4390da4380ca4390ca4380ba4390ba4380d94380c94380b94390b94380a94390a94380d84390c84390b84390a84390a84360a84300984390984330d74380c74380b74380a7438097438097437 else 0x986370986330c76380c76350b76390b76380b76350b76330b76310a76380a76310976380976360976340976320876380dc5390db5390cb5390cb5380da5390ca5390ba5390c95390c95380b95390b95380a95390a95380a95320d85390c85390b85390a85390a85360a85320a85310985390985360985310d75380c75380c75350b75380a75380a7534097538097532)) else (if j < 14 then (if j < 13 then 0x865460865440865400765470765410765400dcb330dc9330da9390da9380ba9390ba9380ba9330dc8390cb8390da8390da8340ca8390ba8390b98390b98320a98390db7390db7380cb7380da7390ca7390ca7380ba7390ba7380c97380b97380b97310a97380a97330d87380b87380987330db6380cb6380da6390da6380ca6390ba6390c86380b86390a8632098639 else 0xba5490d95490c95490c95480b95490b95480b95400a95490d85490c85490c85480b85490b85480b85470b85450a85490a85460a85430a85420a85400985490985450985440985430985410d75480c75480b75480b75470a75480a75400975480975400875420d65490c65490c65410b65490b65480b65450b65430a65490a65450a65440a6541096542096541096540) else (if j < 15 then 0xcb6490cb6480da6490da6480ca6490ca6480ba6490ba6480ba6420c96480b96480b96430b96420a96430d86490c86490b86490a86470a86450a86440a86430a86400986490986470986430d76480c76490c76480c76470c76430b76480b76470b76430a76480a76450a76430976480976460976440976420876460dc5490dc5480db5490cb5490cb5480da5490ca549 else 0xdb8490db8480cb8490cb8420ca8490ca8420ba8490ba8470d98490c98490b98490b98480a98490a98440a98420a98410ec7480dc7480dc7430db7480cb7480da7480da7430ca7490ca7480ba7490ba7480d97480d97430c97490c97480c97450b97480b97450b97430a97480a97470a97430a97420d87490b87480a87470a87460a87430987430dc6490db6490db648)))) else (if j < 24 then (if j < 20 then (if j < 18 then (if j < 17 then 0xb96520b96500a96590d86590c86590c86540c86500b86540b86520b86500a86590a86540a86500986570d76580d76500c76580b76580b76570b76560b76550b76520b76500a76590a76560976520876560876540dcb430dca430dba490dba420cba490cba480cba430dc9480db9490db9480cb9480ea9450da9490da9480ca9490ca9480ba9490ba9480dc8490eb849 else 0xdb7580db7550cb7580cb7560cb7550cb7530da7580da7560ca7580ca7560ca7540ba7570ba7560ba7530d97580c97580c97550c97530c97510b97580b97570b97550b97530a97590a97560b87540a87590a87570a87560a87500dc6590dc6580eb6580db6590db6580cb6590cb6580cb6520da6590da6580ca6590ca6580ca6520ba6590ba6560ba6550ba6520b9656) else (if j < 19 then 0xca9590ca9570ba9590ba9560ba9550ba9520dc8590dc8540db8590db8500cb8590cb8540cb8500da8590da8570ca8590ca8550ca8540ca8500ba8590ba8570ba8560ba8550ba8530ba8520e98540d98590d98540d98520c98590c98560c98540c98520b98590b98540b98520a98590a98560a98540a98520a98510ed7580ec7580dc7580dc7560dc7510dc7500eb758 else 0xd97680d97600c97680c97600b97680b97640b97600a97640a97620a97600c87640b87640a87640a87620fec580fdb590edb580dcb530dcb520eda590eda580eca590dca590dca520dca500eba590dba520cba590cba520ed9590ed9580ed9570ec9590ec9580dc9590dc9580dc9530eb9590db9590db9580db9540cb9590cb9580cb9550cb9540da9590da9580da954)) else (if j < 22 then (if j < 21 then 0xdc8690fb8650eb8690db8690db8650cb8690cb8650cb8600ea8690da8690da8650ca8690ca8650ca8620ca8600ba8690ba8670ba8640ba8600e98690d98690c98690c98630b98690b98650b98630a98660a98630ed7680ec7680dc7680dc7630eb7680db7680db7660cb7680cb7640cb7610ea7680da7680da7600ca7680ca7640ca7630ca7600ba7680ba7660ba763 else 0xfba680eba690eba680dba690dba680dba650dba620cba690cba680cba670cba650cba630cba620ed9690ed9680ed9670ec9690ec9680dc9690dc9680fb9690eb9690eb9680db9690db9680db9650db9640cb9690cb9680cb9660cb9650cb9640ea9690ea9680ea9650da9690da9680da9650da9640ca9690ca9680ca9670ca9640ba9670ba9640ba9610ed8690ec869) else (if j < 23 then 0xda9710ca9770ca9710ba9770ba9750ba9710db8750db8710da8710ca8750ba8770f98790e98790d98790d98710c98790c98730b98760b98730a98760a98730fed690fed680fec680edc690feb680fdb690edb690edb680ecb690ecb680dcb690dcb680dcb670dcb630dcb620fda690eda690eda680eda640fca690eca690eca680dca690dca680dca660dca630dca62 else 0xeda790eda780eda750fca790fca780eca780eca740dca780dca750dca740dca730dca710dca700fba790fba780eba790eba780eba740dba780dba730cba780cba750cba730cba720cba710fe9790fd9790ed9790ed9770fc9790ec9790dc9790dc9770dc9730dc9710fb9790eb9790db9790db9770db9710cb9770cb9750cb9730cb9710fa9790ea9790da9790da975))) else (if j < 28 then (if j < 26 then (if j < 25 then 0xdba840dba800cba870cba860cba850cba820cba800ed9880fc9880ec9880dc9880dc9840dc9800eb9880db9880db9840db9800cb9870cb9820fa9840ea9880da9880da9860da9820ca9860ca9840ca9820ca9810ca9800ba9870ba9840ba9820ba9800fed780fec780fdc780edc780feb780fdb780edb780edb750ecb780ecb760dcb780dcb760dcb730fda790fda78 else 0xdcb900fda990eda990eda980eda910fca990fca950eca990eca980dca960dca950dca900fba980eba990dba970dba940dba920dba910cba950cba910fed890fed880fec890edc890fdb880edb890edb880ecb890dcb890dcb870dcb840dcb820dcb800fda840eda890eda850eca890eca880dca890dca840dca820dca800fba890fba850eba890eba880dba890dba85) else (if j < 27 then 0xfeda90feda80feda50feda30feca90fdca80fdca70fdca50fdca10edca50edca40feba90feba10fdba80fdba70edba50edba40edba10fcba90fcba80fcba10dcba70dcba50dcba40dcba30dcba10dcba00fed990fed940fec980fec940fdc990fdc980edc980edc940edc910feb990fdb990edb990edb980edb950edb940fcb980ecb990ecb980dcb960dcb950dcb94 else 0xb5210bb5210aa5210ba5210a95210b95210a85210a75210b75210a65210b65210ac4210bb4210bb4210aa4210ba4210a94210b94210a84210a74210b64210b64210a54210b54210ab3210bb3210aa3210ba3210a93210b93210a83210b83210a73210b73210a63210b63210a53210b53210a43210b43210a0fedc50fedc40fedb40fecb40fdcb70edcb50edcb40edcb0)) else (if j < 30 then (if j < 29 then 0x65410bc8310aa8310a98310ac7310bb7310ba7310b86310ac5310ab5310bb5310aa5310a95310b95310a85310a75310b65310a84310a74310b64310b64310a54310b54310ab9210bc8210ab8210bb8210aa8210ba8210a98210b98210ac7210bb7210ba7210ba7210a97210b87210ac6210bc6210ab6210bb6210aa6210ba6210a96210b86210a76210bc5210bc5210a else 0x75430b65430adb620aca620aba620a98620bc7620bb7620ba7620b98520a86520a76520ba9420b98420ba7420a87420ab6420b76420b95420b95420aa8320aa6320a86320a76320ba5320a84320a54320ba7610bc9510bc8510ab8510aa8510ac7510bb7510bb6510b86510a76510bc8410ab8410aa8410a98410aa7410b97410b86410a76410ba5410a85410a75410b) else (if j < 31 then 0x75321b65321b65321ac4321ab4321bb4321aa4321ba4321a94321b94321a84321a74321b64321b64321a54321b54321acb760bc8650aa8650ac7650bb7650ba8640ac7640bb7640ba7640b98540b98540ac7540b87540ab6540b86540a76540bb7630ba7630bb9530bb8530a98530bc7530b86530ab8430aa8430a98430bb6430b86430a76430bb5430b95430b85430a else 0x97421a87421ac6421ab6421bb6421aa6421ba6421a86421a76421bc5421bc5421ab5421bb5421aa5421a95421b95421a85421a75421b75421a65421b65421adb321ada321aba321bba321aa9321ac8321ab8321aa8321a98321bc7321bb7321ba7321b97321b97321a87321ab6321ba6321a96321a86321a76321bc5321ab5321bb5321aa5321a95321b95321a85321a))))) else (if j < 48 then (if j < 40 then (if j < 36 then (if j < 34 then (if j < 33 then 0x97621aca521aba521bba521ae9521ad9521ac9521bc9521ab9521bb9521aa9521ac8521ab8521aa8521ba8521a98521b98521ad7521bc7521bb7521ba7521b97521b87521ac6521bc6521ab6521bb6521aa6521ba6521a86521a76521bdb421bda421bba421ac9421bb9421aa9421ac8421ab8421bb8421aa8421ba8421a98421b98421ac7421bb7421ba7421b97421b else 0xba921bba921aed821aeb821adb821acb821ada821aca821aba821ae9821ad9821ac9821ab9821aa9821adb721bcb721bca721bca721aba721bba721ac9721bb9721ba9721ba8721a98721bdb621bcb621bcb621ada621aca621bca621aba621bba621ad9621bc9621ab9621bb9621aa9621ba9621ad8621ac8621ab8621aa8621a98621bd7621bc7621bb7621ba7621b) else (if j < 35 then 0xba731ba9731aba631aa8631a98631bc7631bb7631ba7631bd9531ac9531ab9531aa9531ac8531ab8531aa8531a98531ad7531bc7531bb7531bb7531a86531a76531bc9431bb9431ba9431ba9431aa8431a98431b98431ac7431bb7431ba7431ba6431a86431a76431bc5431bb5431bb5431a95431b95431a85431a75431b75431adba21adb921ada921bda921aca921a else 0xc9751bb9751bdc651acb651aca651aba651ac8651ab8651aa8651a98651bc7651bb7651b87651adba41bcba41bdb941acb741bba741bd9741bc9741bb9741bdb641ba8641ad7641bc7641bb7641ba7641bd9541ac9541bc9541ab9541bb9541aa9541ac8541ab8541aa8541a98541b98541ac6541a86541a76541bda931ada831aca831ac9831ab9831aa9831ada731b)) else (if j < 38 then (if j < 37 then 0xb7432bb7432aa7432ba7432a97432b87432ac6432ab6432bb6432aa6432ba6432a96432a86432a76432bc5432bc5432ab5432bb5432aa5432ba5432a95432b95432a85432a75432b65432b65432adb961adb861ada861aba861bba861ac9861bb9861bed761bdb761bcb761bda761bca761bba761bcba51bdb851ada851aca851aba851ae9851ac9851aa9851ada751b else 0xa8632a98632bc7632bb7632ba7632b87632aca532aba532bba532ac9532ab9532bb9532aa9532ba9532ac8532ab8532aa8532a98532b98532ad7532bc7532bb7532ba7532ba7532a97532b87532ac6532bb6532bb6532aa6532ba6532a86532a76532bdb432aea432bba432bc9432bb9432ba9432ba9432ad8432ac8432ab8432bb8432aa8432a98432b98432ac7432b) else (if j < 39 then 0xb6542bb6542aa6542ba6542a86542a76542bdcb32adb932acb932bca932bca932aba932bba932adb832aea832ada832aca832aba832bba832ac9832bc9832ab9832bb9832aa9832adb732bcb732bcb732ada732bca732bca732aba732bba732ac9732bc9732ab9732bb9732aa9732ba9732ac8732a98732bdb632bcb632bca632ad9632bc9632bc9632aa9632ab8632a else 0xb9642aa9642ba9642ad8642ac8642ab8642aa8642a98642bd7642bc7642bb7642ba7642b97642aed542bdc542adb542bdb542acb542bcb542ada542bda542aca542bca542aba542bba542ae9542ad9542bd9542ac9542bc9542ab9542bb9542aa9542ba9542ac8542ab8542aa8542ba8542a98542b98542ad7542bc7542bb7542ba7542ba7542a97542b87542ac6542b))) else (if j < 44 then (if j < 42 then (if j < 41 then 0xba942bba942adc842aea842ada842aca842aba842bba842ad9842ac9842ab9842bb9842aa9842adc742bdc742adb742bcb742bcb742aea742bda742bca742bca742aba742bba742ad9742bc9742bb9742bb9742aa9742ba9742aa8742a98742bed642bec642bdb642bcb642bcb642ada642bda642aca642bca642aba642bba642ad9642bd9642ac9642bc9642ab9642b else 0xba752bba752ac9752bc9752ab9752bb9752aa9752ab8752aa8752a98752bed652bed652adc652aeb652bdb652acb652bcb652ada652bda652aca652bca652aba652bba652ad9652bc9652bb9652bb9652aa9652ac8652ab8652aa8652a98652bd7652bc7652bb7652b87652aeda42bdba42bdba42acba42bcba42adb942bcb942bcb942ada942bda942aca942bca942a) else (if j < 43 then 0xa9762aa8762aedc52afda52beda52beda52adba52bdba52acba52bcba52aec952adb952bdb952acb952bcb952aea952bea952ada952bda952aca952bca952aba952bba952adc852adb852bdb852acb852bcb852ada852aca852bca852aba852bba852ae9852ad9852ac9852bc9852ab9852bb9852aa9852aed752bdc752bdc752adb752bcb752bcb752aca752bca752a else 0xdcb62afda62beda62afca62beca62adca62bdca62aeba62beba62adba62bdba62acba62bcba62aed962bfc962bdb962bdb962acb962bcb962ada962bca962bba962bba962adc862bdb862bdb862acb862ada862bda862aca862bca862aba862bba862ad9862bc9862bb9862ba9862bec762bdc762bdc762adb762bcb762bcb762ada762bca762bca762aba762bb9762a)) else (if j < 46 then (if j < 45 then 0xa8543a98543b98543ad7543bc7543bb7543bb7543aa7543ba7543a97543b87543ac6543bb6543bb6543aa6543ba6543a86543a76543bedb92adcb92bedb82afcb82adcb82adca82adba82acba82bcba82aed982adb982acb982ada982aca982aba982aedb72beda72bdca72bdba72bcba72bed972bdc972bdb972bcb972bfa972bea972bda972bba972bba872bb9872b else 0xdc643adb643bdb643acb643bcb643ada643bda643aca643bca643aba643bba643ad9643bc9643bc9643ab9643bb9643aa9643ba9643ad8643ac8643ab8643aa8643a98643bd7643bc7643bb7643ba7643b97643aec543bdb543bcb543bcb543ada543bda543aca543bca543aba543bba543ad9543bc9543bc9543ab9543bb9543aa9543ba9543ac8543ab8543aa8543b) else (if j < 47 then 0xd7653bc7653bb7653b87653aeda43adca43bcba43adb943bcb943bda943bda943aca943bca943aba943bba943aed843adc843bdc843adb843bcb843bcb843afa843ada843aca843aba843bd9843bd9843ac9843bc9843ab9843bb9843aa9843adb743bdb743acb743bda743bca743bca743aba743bba743ad9743bc9743bb9743ba9743ba9743aa8743a98743bed643b else 0xda853aca853bca853aba853af9853ae9853ad9853ac9853ab9853bb9853aa9853aed753bdc753bdb753bcb753bda753bca753bca753aba753bba753ad9753bc9753bb9753bb9753aa9753ab8753aa8753a98753bdc653bdc653adb653bcb653bcb653ada653bda653aca653bca653aba653bba653ad9653bc9653bb9653bb9653aa9653ac8653ab8653aa8653a98653b)))) else (if j < 56 then (if j < 52 then (if j < 50 then (if j < 49 then 0xca863bca863aba863bba863ad9863bc9863bb9863ba9863bed763bec763bdc763beb763bdb763bcb763bcb763ada763bda763aca763bba763bba763ab9763aa9763aa8763aedc53beda53aeca53adca53bdba53bdba53acba53bcba53adc953bdb953bdb953acb953bcb953ada953bda953aca953bca953aba953bba953afd853adc853adb853bdb853acb853aea853a else 0xfda73beda73beca73bdca73bdca73afba73bdba73bcba73bed973bec973bdc973beb973bdb973bcb973bea973bda973bca973bba973bba873bc9873ba9873bfeb63bdcb63bdcb63aeda63afca63bdca63bdca63aeba63adba63bdba63acba63bcba63aed963bed963aeb963bdb963bdb963acb963bcb963ada963bca963bca963aba963bed863aec863acb863ada863a) else (if j < 51 then 0xedcb3afeda3aedca3bedca3aedba3bedba3aecba3adcba3bdcba3afed93bfed93aedc93bedc93aedb93bedb93adcb93bdcb93afda93bdca93bdca93acba93bcba93aedc83aedb83aecb83adcb83aeda83aeca83adca83aeba83adba83acba83aed983adc983adb983acb983aea983ada983aca983aba983afed73bfdc73bedc73bfeb73bfdb73bedb73bfcb73bdcb73b else 0xda754bca754bca754aba754bba754ad9754bd9754ac9754bc9754ab9754bb9754aa9754ac8754ab8754aa8754a98754bfb654bdb654bdb654acb654bcb654aea654bda654bda654aca654bca654aba654bba654ae9654ad9654bd9654ac9654bc9654ab9654bb9654aa9654ad8654ac8654ab8654aa8654a98654bd7654bc7654bb7654b97654afedb3bfdcb3bedcb3b)) else (if j < 54 then (if j < 53 then 0xdca54bdba54bdba54acba54bcba54aed954bdc954bdc954adb954bdb954acb954bcb954ada954bda954aca954bca954aba954bba954aed854adc854bdc854adb854bcb854bcb854ada854bda854aca854bca854aba854bba854af9854ae9854ad9854bd9854ac9854bc9854ab9854bb9854aa9854aed754bec754bdc754bdc754adb754bdb754acb754bcb754aea754b else 0xed964bed964adc964bdc964adb964bdb964acb964bcb964ada964bda964aca964bca964aba964bba964aed864bed864adc864bdc864acb864bcb864ada864bda864aca864bca864aba864bba864ad9864bc9864bb9864ba9864bed764bdc764beb764bdb764bcb764bcb764ada764bda764aca764bca764aba764bba764ac9764aa9764afdc54bedc54aedb54bdcb54b) else (if j < 55 then 0xfeb74bedb74becb74bdcb74bfea74beda74beca74bdca74bdca74afba74bdba74bcba74bed974bec974bdc974beb974bdb974bcb974bea974bda974bca974bba974bed874bdb874bda874bba874bb9874ba9874bedc64bfeb64bfdb64bedb64becb64becb64adcb64bdcb64aeda64beda64afca64beca64adca64bdca64afba64beba64adba64bdba64acba64bcba64a else 0xdcba4afed94bfed94aedc94bedc94aedb94bedb94adcb94bdcb94aeda94bdca94bdca94acba94bcba94afed84bfed84afec84afdc84aedc84bedc84aedb84bedb84aecb84adcb84bdcb84afda84aeda84afca84aeca84adca84bdca84aeba84adba84bdba84acba84bcba84aed984adc984adb984acb984afa984aea984ada984aca984aba984afed74bfec74bedc74b))) else (if j < 60 then (if j < 58 then (if j < 57 then 0xed865aec865adc865adb865bdb865acb865bcb865ada865aca865aba865ad9865bc9865bb9865bed765bec765adc765bdc765adb765bdb765acb765bcb765aea765ada765aca765aba765ae9765ad9765ac9765ab9765aa9765ad8765ac8765aa8765afedc4bfedc4afedb4bfedb4aedcb4bedcb4afeda4bfeda4afeca4aedca4bedca4aedba4bedba4aecba4adcba4b else 0xfca75aeca75beca75adca75bfba75aeba75adba75bcba75bed975bfc975bec975bdc975beb975bdb975bcb975bdc875bdb875bfed65afdc65aedc65afdb65bedb65bedb65aecb65becb65adcb65bdcb65aeda65beda65adca65bdca65afba65aeba65adba65bdba65acba65bcba65aed965bed965adc965adb965bdb965acb965bcb965ada965aca965aba965afd865a) else (if j < 59 then 0xfed85afec85afdc85bfdc85aedc85afeb85afdb85aedb85bedb85aecb85adcb85bdcb85afda85aeda85afca85aeca85adca85bdca85aeba85adba85acba85bcba85afe985afd985aed985afc985aec985adc985afb985aeb985adb985acb985afa985aea985ada985aca985aba985afed75bfed75afdc75bedc75bfeb75bedb75becb75bdcb75bdcb75afda75aeda75b else 0xed976afc976aec976adc976aeb976adb976acb976ada976aca976aba976aed876adc876acb876ada876aca876aba876afedc5bfedc5afedb5bfedb5afecb5aedcb5bedcb5afeda5bfeda5afeca5aedca5afeba5bedba5aecba5adcba5bdcba5afed95bfed95afec95bedc95bedc95aedb95bedb95aecb95adcb95bdcb95aeda95beda95adca95bdca95adba95bcba95a)) else (if j < 62 then (if j < 61 then 0xecba6adcba6bdcba6afed96aedc96adcb96afdc86aedc86aedb86afcb86adcb86aeda86aeca86adca86afba86aeba86adba86acba86bcba86aec986bdc986bda986bfed76bfed76afec76bfdc76bedc76bedc76aedb76bedb76aecb76becb76adcb76bdcb76afda76aeda76beda76afca76aeca76beca76adca76bdca76afba76aeba76adba76bdba76acba76bcba76a else 0xfec97bedc97bfeb97bfdb97bedb97bfcb97becb97bdcb97bfda97beda97bfca97beca97bdca97bfba97beba97bdba97bcba97bfed87bedc87bedb87bdcb87beda87beca87bdca87bdba87bcba87bed987bdb987bcb987bca987bba987bfedc6bfedc6afedb6bfedb6afecb6bedcb6bedcb6afeda6bfeda6afeca6bfeca6aedca6bedca6afeba6aedba6bedba6aecba6b) else (if j < 63 then 0xfeda8afeca8afdca8aedca8afeba8afdba8aedba8aecba8adcba8bdcba8afed98afec98afdc98aedc98afeb98afdb98aedb98afcb98aecb98adcb98afea98afda98aeda98afca98aeca98adca98afba98aeba98adba98acba98afedc7bfedc7afedb7bfecb7bfdcb7bedcb7bfeda7bfeca7bfeca7afdca7bedca7bfeba7bfeba7aedba7bfcba7becba7bdcba7bfed97b else (if j < 64 then 0x4f00003f00002f00001f00000ffedcbbfedcbafedcabfedcaafedbabfedbaafecbabfecbaafdcbabfdcbaaedcbabedcbaafedc9bfedc9afedb9bfedb9afecb9bfecb9afdcb9bfdcb9aedcb9bedcb9afeda9bfeda9afeca9bfeca9afdca9aedca9bedca9afeba9bedba9bedba9adcba9bdcba9afedc8afedb8afecb8aedcb8a else 0)))))))
  (block >>> (i % 48 * 24)) % 16777216
def saved (i : Nat) : Nat :=
  let j := i / 32
  (if j < 24 then (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then [0x134c04f,0x804c0d0,0x134024e,0x134c24f,0x2b402ae,0x2b4c2af,0x80cc2d0,0x80d42d0,0x80d02d3,0x1b4046e,0x234048e,0x23cc491,0x23cc491,0x2b404ae,0x2b4c4af,0x2bcc4b1,0x814c4d0,0x81544d0,0x13504d3,0x14504d3,0x14504d5,0x81504d3,0x23cc691,0x2b406ae,0x2b4c6af,0x2bcc6b1,0x2bcc6b1,0x81cc6d0,0x1b546d0,0x1bd46d4,0x1bd46d0,0x1bd46d4] else (if j < 2 then [0x81d46d0,0x1b506d3,0x1c506d5,0x81d06d3,0x1bd06f3,0x1bd06f3,0x2b408ae,0x2b4c8af,0x2bcc8b1,0x23cc8d2,0x23548d0,0x23d48d4,0x23d48d0,0x23d48d4,0x82548d0,0x24508d5,0x23508d3,0x82508d3,0x23d08f3,0x23d08f3,0x2bccad2,0x2bccad0,0x2bccad2,0x2b54ad0,0x33dcad1,0x33dcad1,0x2c50ad5,0x345cad3,0x34dcad5,0x3c5caf3,0x3cdcaf5,0x3cdcaf5] else [0x44dcb15,0x44dcb15,0x3c58cf7,0x3c58d17,0x3c58d17,0x3c60d19,0x3c60d19,0x3c68d1b,0x3c68d1b,0x34d8cf7,0x3cd8cf7,0x3cd8d37,0x34e0cf9,0x3ce0d39,0x8364f38,0x34e8cfb,0x34e8cfb,0x836cf3a,0x34f0cfd,0x8374f3c,0x44dcd16,0x34dcd16,0x44e4d18,0x44e4d38,0x8361139,0x44ecd1a,0x836913b,0x837113d,0x837913f,0x3cdcf16,0x3cdcf16,0x44e4f18])) else (if j < 4 then [0x3ce4f18,0x44ecf1a,0x83e913b,0x3cf4f1c,0x3cf4f1c,0x83f113d,0x83f913f,0x8401141,0x4560f16,0x4560f16,0x4560f16,0x4568f16,0x4570f16,0x45e8f18,0x4670f1a,0x46f8f1c,0x4d60f36,0x4d68f36,0x4d70f36,0x4de8f38,0x4df0f38,0x4e78f3a,0x4e78f3a,0x55f8f58,0x55f8f58,0x5600f58,0x5678f5a,0x5680f5a,0x5700f5c,0x5700f5c,0x4d6d137,0x4d75137] else (if j < 5 then [0x4ded139,0x4df5139,0x4e7513b,0x4e7d13b,0x4efd13d,0x134024e,0x13cc251,0x1b4c26f,0x1b4c46f,0x234c48f,0x23cc491,0x2b4c4af,0x234c68f,0x2b4c6af,0x2b4c8af,0x33dcad1,0x44dcb15,0x45e8f18,0x4670f1a,0x4df0f38,0x4df8f38,0x4e70f3a,0x4e78f3a,0x4ef8f3c,0x5678f5a,0x5680f5a,0x4ded139,0x1b4046e,0x1b4c46f,0x1bcc471,0x23cc491,0x134c24f] else [0x134c24f,0x134c24f,0x2bcc6b1,0x33dcad1,0x44e42d3,0x44ec2d3,0x4560f16,0x4570f16,0x4d68f36,0x4df0f38,0x4df8f38,0x4ef8f3c,0x5600f58,0x2b4c6af,0x2bcc6b1,0x1b4046e,0x23cc491,0x2b404ae,0x33dcad1,0x3c584d0,0x3cd84d0,0x3ce04d0,0x44dc4d3,0x44e44d3,0x44ec4d3,0x44f44d3,0x44e44f3,0x4570f16,0x45e8f18,0x4d68f36,0x4df8f38,0x4ef8f3c]))) else (if j < 9 then (if j < 7 then [0x55f8f58,0x5700f5c,0x4ded139,0x234068e,0x2bcc6b1,0x3c586d0,0x3cd86d0,0x3ce06d0,0x44dc6d3,0x44e46d3,0x44ec6d3,0x44f46d3,0x44dc6f3,0x44ec6f3,0x45e8f18,0x4e80f3a,0x2b4c8af,0x2bcc8b1,0x44dcb15,0x3cd88d0,0x3ce88d0,0x44dc8d3,0x44e48d3,0x44ec8d3,0x44f48d3,0x44dc8f3,0x44e48f3,0x4d65137,0x3c58ad0,0x3c68ad0,0x3c70ad0,0x3cd8ad0] else (if j < 8 then [0x3ce0ad0,0x3ce8ad0,0x3cf0ad0,0x3cf8ad0,0x33dcad1,0x44e4ad3,0x44ecad3,0x44f4ad3,0x345cad3,0x345cad3,0x4670f1a,0x44dcb15,0x5600f58,0x4568f16,0x4570f16,0x45e8f18,0x4d68f36,0x4df0f38,0x4ef8f3c,0x55f8f58,0xcfb23488d11b486d113484d1,0x115b3de88d223446d21b444d21344026,0x20df8175be12b48ad10924027,0x55f157b3ce8f1624548f6145848e11b8026,0x2b448af123c026,0x5efd15844d8b14,0x115823d08ae1230027,0x6f8559c4d611583e70f373458026,0x6f8559c4d60f9c2cdcaf42b488ae1a3c48e,0x1be156713583e70af42b488ae1238026,0x567959c55ed15844dcf9c2b448b21a34026,0x8375be14d611363e70b9c2b48ad1093c249] else [0x6f8539c4df535b4d611363e70b9c2b488ae123c24f0924026,0x6f8539c4df535b4d611363e70b9c2b488ae1bd048f0924026,0x6f859bf55ecf3722b8026,0x1be166f97be4d6117b45611383cdc8ae0920026,0xad42b4491824546b4145449211a8026,0x20db6f8535a4d6117b44d88ae1a3c48d11a8026,0x13583574af42b4891522b84ae124c249,0x4d60d36235824b,0x6f8557f4d6115b4560ad223588ae1a3c4921238026,0x1be166f935845ed15844d8f372b488ae0924026,0x6f859be4ded35845ed15844d8f3735ec8ae0924026,0x6f8579c55ecf3722b8026,0x678579c45651363e70d592bd0ad222b848e092c249,0x4574f9c2c548b11a3448c,0x6f8579c55e8f392bd08f422b848e0924026,0x8d222b868c,0x1be14e70f9c3c5caf42b4c48f11a8026,0x1be13e70d5b345c91622b86af,0x1be15e70f3722b824a0924026,0x6f8579c3cdc8ae0924026,0x82713be44d8afb2bd0ad22b4447311ac24d,0x6f851363e70b9c2bd0ad222b847311ac026,0x1be15e70f3722b8026,0x1be03c5cd3834588f41a40249,0x1be04decf3734e0d160920026,0x4df137b3458b391ac44d511b0026,0x6f8179e4df137b3c5caf42b4c68d0924026,0x6f819bf4decf393c5caf42b4c8ae0924026,0x45ecf373458b172c548b71a3448c,0x5e70f372b4c026,0x1be05e70f383cdcd3834648ae1abc4f4124c48f,0x5e7137b3cdcd3822d48ae0924026])) else (if j < 10 then [0x4df137b34e0af422d068f123c249,0x1be066fd37d4decf393cdcd363464026,0x5e7137b3cdcd3822b848f0924026,0x179c4decf3734e08ae0924026,0x5efd37c4ded13623608d623508ae123846a,0x5e7137c4decf3733e0ad423608d623508ae11a8026,0x5e7137b3cdc8ae0924026,0x179c55f13583d64f172d648b211a8249,0x5e7157c4de8f172bd0ad222b848e0924026,0x1be05efd1393cf4d7b24548d823408ae,0x1be05efd79c44e51362bd0ad224e48ae123c24b,0x17bf5e7135944e4f3724e48ae123c026,0x179c3cdc8ae0924026,0x1be05e711372b448b622c8026,0x179c44e4f3722b8026,0x17bf5e711383cdcd172b448b422c047311ac026,0x5e70f3722b8026,0x6f819bf4d6117d45ed13622b84af0938027,0x1be066fd35845f517b456113635f4d7b2bd08ae0930027,0x6f817be5e7137d4d6115844d8af422b8027,0x1be14df535844d8f9c2e70af422b848f0934027,0x6f859bf5ef937d4d611363cdcad222b8027,0x66f959c55fd57d4d6115824548ae12bc24e,0x6f859be55f535845ed15844d8f372b488ae0930027,0x209b56751363ef8f5b3cdcd5b2b4448f,0x826d59c55fd1383ef8f9d34e4afb2b4448f,0x5ef979c4d6113844d8f372b488ae,0x159c45611363cdcd162d60b1522b8027,0x17be5e7135844e11363cdc8ae,0x113844dc8ae,0x17bf5e70d362ce0b3722b868d12d44af0a3c027,0x3ce0f3723644f8123c28f] else (if j < 11 then [0x20ba81557bf5e70f383cdcd3624648ae13e048f11a828f,0x5efd79c4decf5a3d60f3734f091923548d222c48ae13e04af123c28d,0x5efd79c4ded1583d68f583cdcd3c23548d222b84f8,0x20555efd17b44d8f5a3cdcb1522c48ae1a384f60948027,0x5efd79c45611363d68f372c5491822b875a094824e,0x836917c45ecf5a3cdc95a246475a1464027,0x179c56751383cdc8ae,0x17bf5e7137b4d6d1363cdcd17246491522c48ae1bd824e0930248,0x137c4decf173564d162b5c8d51a3c24c,0x4df137b4d64f373458b5d2c5c4b5,0x5efd79c4ded35b44d8f373464b19246491522c88b122b86f6123424e0930248,0x81557bf5e7137b4d6d1363d6cf373464b192c5491924548ae,0x5efd37b34588ae1348027,0x17bf4df4f3723508ae,0x5efd57d44f0d5b34f4ad222b8027,0x5efd79c4ded35b45e913c44d8f5b3cdcb1524548ae,0x4df537b4564f9c34e4cf82b44915123c24a,0x815115934e0915123c24a,0x137d4ded1593e70d1733e0af424548ae1bd0027,0x115d4564f9c2be091722c848d,0x46f915d3e70ad322c88b11234248,0x81551be45751593e70f7b3458b152bd091523d08ae1bd0027,0x19bf5ef979c45f11383cdcb1524548ae,0x179c45e91383cdc8ae,0x5e7135844e0f37356cd3d2b488ae,0x209b5e711383cdcd392b4891723508ae1a4848d,0x815179c44e0f372b4891522b848d,0x20545e711383cdcad222b848d,0x179c44e0f37345ccfa24508ae,0x19bf4df537b4d651593cdcd1722b8027,0x20985e7135944e0f3735f4d1724548ae093824a,0x5e711383cdcad222b848d] else [0x5e7135844e0d162c548ae,0x17bf4ded35945ecf373460d1622d88b21bd0027,0x179c44e0f3722b848d,0x5e711383cdc8ae,0x137c45f51363e70d192e70ad22b44027,0x34f4d3934d8b9c2b488ae0938027,0x17be5e713593cdc8ae,0x5ef979c3cdc8ae,0x179c55f113722c88ae0928027,0x17bf44e51362b6093922b824e,0x17bf5e711392bc88ae0930027,0x5e715bf55e937a3df0cf82be448f,0x5e715bf44f0f372be48ae,0x20dc5e70f3722b824e,0x5e70f3722b824e,0x5efd35c44e51363d74f3d35ec8d823408ae,0x179c3cdc8ae,0xf362bd068d11b4026,0x17bf5e7137a4564f393cd8d39234868d11b424f,0x5efd79c44e48ae,0x3458b3825648d223446b012c0027,0x3564b3822c06d112d048e11b4027,0x17bf3564d162decb3822c06d11a384d312c048e11b4027,0x5efd79c56f8af922b8027,0x5efd5be4decf362be08ae123846c0924027,0x17bf56f937b3cd8af822b848e11b0027,0x17bf4ded15d3ce4f362ce08ae1a30027,0x5efd5be4ded15d3cd8af822c48ae134c46d11ac027,0x17bf56f957c2be08b01238027,0x17bf56f937b4574f363564af822b848e1234027,0x5efd5be4ded15d3cd8d592be08ae1238027,0x2b488b122b828e])))) else (if j < 18 then (if j < 15 then (if j < 13 then [0x5efd5be4decf362be08ae1238027,0x5efd5be55f0b382bd08d212b824c,0x66fd59c4574ad522b84af,0x19bf5efd5be4decf362cd88d222c48ae1234027,0x5efd79c2bd4ad323488b012c4027,0x17bf5e715be22b8027,0x5e715bf55f0b382bd4ad323488d122c0027,0x56fd57c55ecb382bd8af52bc84b0123c027,0x5efd79c23488b022b8027,0x5e7157c35608ae12bc027,0x55f157b4e7cf173564d3c22b84af,0x5e715bf55f137b2b488ae0930027,0x17bf5e708d222b8027,0x56fd57a4decf3b3cd8d592d648b122b868e12b8027,0x5efd5bf55e937b456513a3cecf363564b5922b868e12b8027,0x56fcd592ce08b012d048e0938027,0x56fcf7b3564b3824e08b022b87381b4468e134c48e0938027,0x2b588ae1238027,0x17bf56fd37b456513a3cd8d592b5c8b122b868e12b8027,0x55f157b4e7cf362c60b1622c48ae1a384b11234027,0x17bf5e708b122b8027,0x5efd79c22b8027,0x55f157b2bd8af5125c4920ab824b,0x20566f819bf55f157b3560d362bd448d0ad8026,0x83617bf55ed39e45648d122b86d11348026,0x20d866fd7bf55f157b4df4d362bd48d122c08ae1b44026,0x17bf4e7913a3564d162ce0af525648d122c04d10934026,0x5efcf7b3ce0d1934588d122c024b,0x17bf3decd592ce08b0135c4b0123824b,0x17bf3decf383564d162c548d122c075913444b0092c026,0x5efd79c22c08ae,0x211f567157c4decd162bd08d222b846c] else (if j < 14 then [0x5e7157c4560f593cd8693124c249,0x847d7bf567157c4ded15934e0af423488ae11b0026,0x84797bf3564d162ce0af423588d222b846c,0x5efd79c22b824a,0x5efd79c3564af422b8249,0x55ed1592c6448c,0x211e5efd79c2bd08ae,0x84797bf5e708ae,0x5efd79c2bd48ae,0x139f4decd592bd0ad7,0x17bf5e708ae,0x5e7157b4efd39d4564b162bd08ae1a444b21230026,0x179c4efd39d3cd8b162c54af424586ae1234026,0x847d79c55ed39d456513c44e8b162bd091622b86ae12c8026,0x5e711593560af422b8026,0x179c45f4f3b2c5caf423d08ae1230249,0x179c45f4f3b2c5cafa2bd08ae1230249,0x5e711582bd08ae1230026,0x5ef979c3ce8d19,0x179c3560af422b8026,0x159c3cecf362b5cad222c48ae0930027,0x157d4e70f3b3cd8d582ce08b122b848d0930027,0x211e81d957d4564d5822c88b11ac86b1,0x5e70f3b35608b122b86b112d448d0930027,0x179c3cecd5822c48ae1ac44b50930027,0x5e70d582bd08ae,0x5ef979c3ce8d59,0xf362bd0ad62b4c68d,0x20564ef91583cd8d592bd0ad52b4868d0928026,0x5e7139d2bd08ae,0x179c2bd0ad222b8027,0x5e70af42b488ae] else [0x15be3e70f363564b152bd0ad31a34026,0x5e70af422b8026,0x179c2bd08ae,0xf3b3ce0f1d3564d162e70b3b26708d122b86d112c02b00930027,0xf3b3ce0f1d3564b9c12e848e1234027,0x179c44e8f383564d1622b8027,0x55f517d44e8f3b3cd8d162bd4027,0x5ef979c4e74d7a,0x159c55ecd162ce88d223448b0135c027,0x6f8159c55ecfbf35f4d7b3458b3a2c54af523444d71234027,0x66fd7be55ed39d4d6cd7b3458af52b548d122b84d70948027,0x1be155ed15944f0f5d2c54af522b86ae1230027,0xd7b3458b3a234468d11ac24a,0xd7b3458b3a25ec8d11a344b011b424a0920027,0x6f8579e4e7d39d456513c3560b3b,0x35ecd162ce897b234468d12c046d0928027,0x6f8579e55ed39f4e7515944f0f5d35ecd583458b152bd497b23448ae1ab8027,0x8175be12bd4af2092c027,0x5e7113c44e8f3834588ae1ab8027,0x5ef979c55e8f38125c251,0x5e7979c4e7d39d456513c3560b3b,0x5e7113c44e8f3834588ae0928026,0x209a5670d7b34588d71238026,0x19bf55ed39d4d6cd7b3458b3a2c58b15235c8b022b86d11238026,0x1be155ed15944f0f5d2c548b022b86d11230026,0x179c456513c3458b3a22b84b0092c026,0x5e7113c3458b3a22b84b0092c026,0xb3b2bd48b1,0x17be5e7139d4d6513c3458b3b2bd4026,0x17be456d1583e70f3b3cd8d1622c0492092c026,0x82711be3cecf3835648d31248026,0x4decd59134c4b41230026])) else (if j < 16 then [0x5e70ad3,0x5ef939c4d651583564cfa2becaf5,0x5ef979c4564d36345ccfa2becaf523488d11a34026,0x179c22b8026,0x5ef979c4d651583464cfa2bd48d11bd06d1123c46f,0x5e708ae,0x17be567937c3de8d172be4ad5234448f,0x17be4564f392bd48ae,0x17be5e7535d3cdcd39345cad123548b0,0x17be44d8f3733e4ad123508d11a34026,0x815179d4de913634dccf824548b00920026,0x82617be4d64939245446a,0x17be5e7537a4d753593cdcd39345cad123488b01a3448e093c026,0x17be4de9159345caf422b848e,0x137d4de8d162c5c4d509b024f,0x4df537a3458b592c548b11a3868d135448c,0x19c04ef937a4564f173458b382b5cad3123024d,0x17c05ef937a4d651593cf4f373458b592b5cad322c46d51a384d5123024d,0x20565ef917a3568d162b4c46f,0x5f017be4de917a4564f3d2bd08f422b84f41238026,0x13be4de8d162d6cb382c5c48d,0x17be4564f3922b848e,0x205580d537d2ce46b112c446a,0x5ef937a3464d162bd08d622b848f,0x858119e4568916,0x17be4564f392ce08ae,0x4df515a4564ad224548ae12d024c,0x2055567537d4de8af41a344ae0934248,0x567537d4de915933e0af4235868d12b848f0934248,0x20544ef937d456915933e0ad224548ae123c249,0x1be1567537d45691593ce4b392bd0ad222b848f,0x5ef959d44e51363564d3d22b86af] else (if j < 17 then [0x17be567513944d8af42b4448f11b4249,0x17be567ccf92b4448f,0x6f857be567513944d8af42b44915235868d123c248,0x17be45691593ce48ae,0xad22b4493924d869312c846b,0x17be4de913634e4d172bd095b256491422b86d2123c248,0x836d7be5e7515944e0f392ce4ad122c06921a34048,0x5ef91593ce48ae1a48248,0x17be4564f3922b8248,0x17be4df537a4564d392b449151ad0693,0x5ef937a456d15944e0d392ce48ae123c46a,0x20db456d13944d8ad222b8692123c249,0x5ef935f34e493924d88ae1ac86af124c249,0x5ef91593ce48ae,0x83fd79d2b4495b1ae06971340497,0x179d4d7d35d4d6ccf92b48ad11ae0493123c46a093c026,0x83760db5efd79d4e70cf8,0x5efd79d2b48ad124dc91622c8493093c026,0x5efd79d4d6cf7b3ce46b0,0x17bf5e7557c3ce4d1b345cad1245891422c88b01ae06b0124c48f11a8026,0x179d345c9162450492,0x1be055e91373de8ad122c8693124c46d,0x804913b44d8b7a0934027,0x66fd7bf55f157a3ce491624508ae1a4c46d,0x17bf5e7557c3ce4d1b345cad1245891422c86931a344b211b4026,0x19be5efd79d5670d1733e0916,0x66f97bf4df135b34e4cf82b4891622b8027,0x66f97bf55f11363ce491624508ae1a4c46d,0x4564f3924508ae1ab8693,0x135a34e4d3622c006a,0x1159345c6ae11b8027,0x847159d4d6cf3922c046c] else [0x66f959c44e88d722d06b5,0x847979d567113a3ce4f363458cf922d08b011e046c11a8027,0x847a11c5e7535b4d6513a3ce4d1633e491624548b422c046a0924027,0x81d4cf92be46ae11a8248,0x211e84720755efd79d3ce4cf924589151a3446d11a8249,0x211e5efcf393cd8cf9245891522d046c11a8026,0x81d57bf5e7535944e913833e4ad124589151ab868d11a806a,0x6b11ab848f09b824b,0x4de913c3458af424588b21ac46ae1a34515124826e09a8026,0x211c5efd79d4de913c3458af42b5c91624548b21ac46ae1a3451512b826e09a8026,0x211c81d57bf5e7537a4d6513c3cdcd162b5c91624548b21ab868d14544ae09b826a092406a,0x3ce4f36345868d092c027,0x4de913c3ce4d1624588b21ac46ae1a34515124826e09a8026,0x81d535944e0f391ad46b01a3446c092c029,0x20755efd79d4d6513c44e0f393cd891624546ae1a3446c09a824b,0x211c81d579d44e91383ce48d11ad46b01a3446c0928249,0x847a0ba5e7559c3570d5a24588b2,0x17bf5e751383ce4f362be0ad72b4c91622c84b10924027,0x20755efd79d456513c44e91383ce491624546ae1a3446c09a806a,0x66f959c44e8af513d0497,0x847979d567113a3ce4d162bd46d30928026,0x84799bf5e746b81a4c492,0x83697bf5e7559c3ce4af5245891522e06b81a4c026,0x17bf3ce4cf8245891522b869311b4026,0x66f97bf4df115a34d8cf824588d222b8027,0x84719be5efd13a3ce4d3633e091624548d222b86970920027,0x66fd59c4674f393464ad31bc8697,0x847207566fcf3934588d223448ae1a5c46d0938027,0x11593ce48ae1ab8693,0x66fd79d356cd1733e0916,0x4564f3922b8693,0x4564d5a345c8d623448ae124846e]))) else (if j < 21 then (if j < 19 then [0x5efd59d4564d1733e08ae1a48249,0x66f97bf5675159345ccf822b8692,0x19be567515935f0d1733e46ae1a484b01234027,0x815a05455e935a0920026,0x19be5efd59d4564d1722b8692,0x81e60555f0519d3ce4af222c846b0934249,0x81557c1467515a4564f392c548ae1c544ae11b8026,0x82560595efd19d3ce4af222b86920924027,0x826607581657bf4df119d2be08b211ac027,0x19be56751593ce48ae,0x20354e748f923d049111ac027,0x205d80d60314d84f7c3ce4b7c22c0027,0x6f8537a45751363df0f5d3ce4d5b2df0b7a22c06921a3446b0928027,0x356c97a22c024b0920027,0xf7c3ce4d5b2df0b392bcc8ae11ac24a,0x6f859be456d1363df0f5d3ce4d5b2df0b3925e88b022b869211ac027,0x456d1592be491522b86920928026,0x19be4d6515b3ce4b7c2de8af9245475b1a3449611ac026,0x19be4564f392be48b022b846b,0x66f91593ce4af922b846b,0x19be4564f3922b846b,0x8b422c08ae123026c,0x66f91593ce48ae,0x3c5891713c824a,0x4564f3922c88b022b846a0928027,0x19bf5674cf6235846b,0x56fd3592be4af424d88b422c046b,0x82699bf56fd35945651363ce4d1733d8af922d08b011ac24a,0x8269be066fd19c4564f3933d8af9245c8b422c88b011ac24a,0x6f819bf55f137a4564f7a3ce4f1733d8b7a22c06921a3446b0928027,0x11593ce48b022b868d0928027,0x115b4564f7a3cd88d21b48026] else (if j < 20 then [0x4564f3922c08ae1a3424a,0x826a0546f815be4e7119c1a4868d,0x82699bf4d711363de8ad1123c24b,0x209a81519bf4d711363de8d592b448d222c068d092c026,0x6f819bf45e91593de8f372de8ad122c06921a3424b,0x209a56fd59c4df91593cd88d21a344921238026,0x209a56fd59c4df917a4564f3622d06921a3424b,0x8269be0567137e45e91593df0f3622d06921a3424b,0x11593ce48b022b868d,0x3574b3c2ce44b00938026,0x13bf3574d5b3458b3925e88b922c068c11ac24b,0x4564f3922c08ae,0x66fd1593de8d162c548b11a3048d,0x211c66fd59d4d648ae1a3048c,0x115c456cf7a34588f4124806b,0x6f8159c4d64f7a3cdcd162b5c8b122b8515124824d01ac026,0x6f8159c4d651383de8f393458b152b5c8b122b84ae124846b01ac026,0x4564f3922b868c,0x66fd3594568d16245c8b622c4249,0x11593ce48ae,0x456915922b8027,0x115a45648ae,0x4564f382c548b11a3448c,0x179d456d1593ce0d182c5cafa0934026,0x19be5e7537d456cd182bc88b312c84b0,0x45648b122b848c0924026,0x115922c48ae0924026,0x45648b122b8026,0x81e205a55e8d5b22d48b0134426e09ac026,0x45648ae1a30026,0x2056567557a4ded15b44f0f593568d583458b382bd448d11a8026,0x815959d55e937b456d13c3d64d5a3458b382bd48d11ac048d11b846a0924026] else [0x159d55e937b456cf593458b382bd4ad323448b222c04b211b846a0924026,0xf7d2ce095923444b011a824a0924026,0x19c066f957a4df537b456cf593458cf82ce0af52b4c8d122c88b01b4468d13444b20924026,0x115922b8026,0x356493822c06d111ac24b0920027,0xf7d3564d162ce0b1524e08b022b86d1123846b0920027,0x55e8f38356cd1622b846b0920027,0x55e915b44f0f383568b592b5c8b122b846b09b4027,0x5674f592c58b1524e08b0092c027,0x55e915b3ce0d1622b846b0920027,0x159d55e937b456d13c3458b382bd48d223448b01ac06970938027,0x19be55e915b44f0f9d3ce0d162ce08d222c069711b4027,0x157a456cf3834588ae0920027,0x205866f957a4e7d15b44f0f382c54ad722c46f51a34027,0x159d456cb1522c04f611b0027,0x5e7517d35648d122c86b011b026c,0x1be15e7517d2bd48b01ac4474,0x45648ae,0x179d567115a44e0cf82bd491723588b011c4248,0x56751383ce4af5245c8d611c4248,0x567d59d2bd48d61a3848f,0x179f5e7515a44e0f593564af52bc891723488b01ac0027,0x159d2bd4917235868f11b4026,0x159d33d8af5245c8d61c5c68d11b4026,0x5674d592bd48ae1a3448d11b4026,0xd592bd48b022b86b0,0x179d567115a2bd4af2235c8d21b5c6d21a3446d,0x815e00d5674f59346caf52bc88b40920026,0x5674f59346caf52bc88d222c06d71b4868e,0x2bd48b022b86b0,0x81d179d567537a4d6915833d88b21ac0693,0x19be55e91582d64b372b50ad122c84b5])) else (if j < 22 then [0x2c508b21ac86921a3c272,0x567557a4d68d592b488d022c88ae1ac06921a3c4b412c4027,0x209666f959d55e8f372bd8af42b488b222b86b01a4868f12d048d11ac027,0x82599be567557a3cdcb592bd8af42b488b222b86b01a4868f1234248,0x567557a4560f37346caf62b448b01a384b40920026,0x157a4d64d582bd8ad222b84b4123c027,0x567557a4d64f372bd8ad222c08ae1a384b4123c027,0x567557a3cdcaf623488b022b868e12d0248,0x5e7557a4560b592cdcad122c84b5,0x159d55e8f5b22c08ae1ac0248,0x5674f5922c08ae1ac0248,0x4e74af72b488ae12d04b1,0x20544e7d35a44d8cf62bdc8d723487151a3848d11bc248,0x159d22c08ae1ac0248,0x179d567513a44d8d3b34e4d3733d8af71a3c24b,0x837d7e14d693592bc88d423488b01238249,0x81e57bf5e7539d4d68ad42b448d823406b011a824b,0x56748b022b86b0,0x19bf4d711363de8b7a2b4448f123424b,0x66fd5bf567135c3de8b7a2be4ad22b4491723408b21c5c6b21ac048d,0x159c4d70f7a2be4af42b488d122c88ae12d048f,0x209a81d2054567135c44d88d21a3448e,0x8b022b86b0,0x836cf7a2b48ad122c06b1,0x44dc8b022b848e,0x82619be4d693594560f7d346c48e,0x55e8f7b2b488b022b848e,0x5e7515834588b0,0x157b22c08ae,0x179d55e93582b48ad122c88b01c5c6b1,0x2b50ad124689151ac469512d026d,0xf7b3cdc8b422c08ae] else (if j < 23 then [0x20dd22c08ae,0x5efd79d4670f38,0x66f97bf22c08ae,0x17bf22c08ae,0x22c08ae,0x5e7557d4560f361ab869311c4027,0x55f557a4d6115822c86ae,0x837557b4d6917a3d60f373570d36346ccf61a4c271,0x5ef8ad222b86ae,0xf373458b5a2ce0b172c5491824548b11a3424b,0x567537d45f51363458b1522b8693,0x81551363d74f583cdc470,0x20555e8517d45e91363d60f372d60b1522c468e1a3448e,0x4d74d162c548b722b846b,0x135c45f517a3cdcb1522d48ae1ac46ae11ac027,0x567537d45f517a44d8d162c548ae1ab84ae,0x17be22b86ae,0x157d4d74f3722b86af,0xf36245c6f611b046a0928026,0x815557d55e937d34f0af422b84af1234470,0x55f535d22b86af,0x55e93582d608b222b868f,0x5ef88ae11c4027,0x4d70f5822b86f61abc026,0x17be22b8471,0x179d45606f6124c470,0x804557d4d70d1b22b84700928026,0x55f535c22b86f712bc476,0x5ef88ae,0x157a4d708ae1bd8470,0x137e4d7135934748b222b846c0a34248,0x157c4df935c4d64ad224548ae11c4027] else [0x157c55e935c44d8f3922b86f6,0x17bf5e74cf82c508b2,0x4d70f5922b86f6,0x20dd5efd35d457113c33e09170928249,0x20dc457115a34e0ad222b86f60924027,0x4d7515c4568ad2245c8ae1bd8249,0x20dc81dd35d4d6515c346c8ae1a4c4af11c4027,0xf5922b86f6,0xdbf2b48ad126746b212c447111a8027,0x20dd22b86f6,0x20554efd35c36748b112b848e0938026,0x22b86f6,0x3cdc8ae11c4027,0x8ae11c0248,0x17bf4d711582bd8ad31bdc24c,0x135c22b8027,0x135d3d708ae12bc474,0x115c22b84af0924027,0x8ae11c4027,0x8ae12bc027,0x17bf4560f5d2be06f712b8027,0x22b8027,0x4d74f5c22b824d,0x4d7113c2b488ae,0xf5c22b84ae,0x22b84ae,0x8ae,0x5efd79d457115a3d74b172c546f712bc026,0x17bf5e7557a4d7515822c46f712bc026,0x5efd79d55ed35d,0x19be3df0f7a3474cf62c5c4b311c4249,0x3df0b1d12cc4911230026]))))) else (if j < 36 then (if j < 30 then (if j < 27 then (if j < 25 then [0x19be4d7535a4d64f7c3de8f5d2c5cb1523d06f60930026,0x5efd79d4d7515c4568f372c5cb1512bc026,0xf362c5c4b311c4249,0x5efd79d4d7515812bc026,0x5e7557d3cd8b1712cc026,0x179d55f535d2c5c4b311b4026,0x179d45611362c5846d,0x5e7535d45604af0920026,0x4d7535a3d74f582c5491512bc24d0924026,0x837979d35f4b181a3c48e,0x17be5e7559d4d753582c5c4af0924026,0x5ef979d55f535d2c5c4af0924026,0x179d4d7515812bc026,0x4d75358345cb1622cc6b312cc026,0x17be5e7117f45f48d51a3c48e,0x213f5ef979c45f4f36234868e1238249,0x179c4d751582c58026,0x825d79c55ed35d3cd8cf62c5c4af092c026,0x179c55ed35d345cb17234c4af092c026,0x20db567535d45ecf372c547151a384af1238026,0x19be5e7135d3cdcd192c5c7151a384af1238026,0x4d753583e70ada2b408d4234424d,0x66fd79c4d753581a384af0934026,0x5e7157b4d74f373464b171a384af1238026,0x179c55ed35d345cb171a384af1238026,0x5e7157b4d74d172c5c68e12bc026,0x5e7135d4d60f372c5c48f0930026,0x66f979c4d753583e74ad022c868f092c026,0x5e715be4d753583e74ad022c868f092c026,0x5e715be4d753582c5c68f123c24d092c026,0x5e7135d4d60f372c5c68f123c026,0x4d7535833f0b152b4048e09a8026] else (if j < 26 then [0x5e7157b4d74f372c5c68f12bc026,0x4d7515812bc026,0x179c4d751592c5868f12dc48e,0x209981660515e715bf4564f7b346468e11a824b,0x15bf3458b5c2d64ad111ac026,0x814579c56fd57a4d751592c58ad112dc026,0x6f8157b4e7d3593cd8f162b5869013c84b9,0x814579c56fd35d4564b162b444b912dc026,0x179c55ed1593574ad62b446911a38026,0x816579c4e70d5d1a384b311a824b,0x179c457515944d8d5d2b446911a384b712cc026,0x66fd79c56f957c4574d1733e88d912dc026,0x5e715be55e915d4564ad11a404b711ac026,0x56f957c4df4b58,0x20515e7135d4564ad112e44b712cc026,0x55f557a4d651593564ad112dc026,0x179d56fd35d457513823d469013c84bb,0x1be056f957c44f08f51adc69412dc251,0x66f915b44e0f3a3ce48f512dc251,0x20755e7557c4d7515d456d13c44e91381adc4bb12dc46b0944249,0x5e7515b23d469112dc24b,0x1be14de915b44f11383df4f3d235c695,0x1be14de935d456d13c44e0ad623e08f4235c695,0x814579d55f135d3564d162b58ad112ec4b712cc026,0x1be05e7515b345ccf8,0x19bf567535d,0x6f8179d55f135d4564d172c58ad112ec026,0x5ef959f35648d91a3c48e,0x1be155f115d4568f7d3564b162b448d212dc026,0x4d74ad112bc026,0x179d44d8d7d2d6cb1623648d21360026,0x17be4de88d823506b51acc68e] else [0x4ef91362c5091509a824d,0x5ef979d4ef915944d8f7d2d6cad0234848e1230026,0x5ef91363df0f5f3cdc8f423444af092c026,0x209d6f8557a4df4f392d64b162c54ad423d051512bc28e0934026,0x1be155e937d3ce4d7d2d64b162c54ad423d08d914544af1238026,0x6f857be567115944d8f7d2c54ad023d04af1238026,0x1be15ef915944d8f7d2b408d212cc48e0934026,0x1be15ef959c45651363d74ad023d04af1238026,0x5ef8b392cd88b31234026,0x6f857be5e7559c3ce4b362c508b313e04b7123c026,0x20596f857be567157a44d8b362c50ad012dc48f0944026,0xb1512cc48f1230026,0x1be15ef959c4d751592b4048f0930026,0x6f857be567157a2b40915124c24f,0x20596f857be55e915b44d8b152b68ad024508b2093c026,0x6f857be567157a2b40915124c24f,0x8165be15ef957a456d1362c54ada2b40914093c026,0x6f857be55e935d456cada2b40959123424f0934026,0x1be15ef915944d8ad024508d0123024b,0x5ef93be44d8f372c50915234024d,0x20545ef91363cdcaf922c88b11a3c026,0x6f857be4d7515b12bc026,0x4d7515b35f0cf922c84af1230026,0x135d456cd7c33e48b212bc026,0x13be33e48b31234026,0x1be15670cf923c8493123024b,0x6f8559c4ef913635f0cf92c508f21230026,0x1be14d7515b12bc026,0x20fd6f859bf4d74cf92b688b21230249,0x15a15674cf92d748b91a3448c,0x6f8535d33e4b1512bc48c11c8026,0x815115a45651363cdc473])) else (if j < 28 then [0x45691363cdcb14,0x6f8535d33e491512bc026,0x1be14d7535a12bc026,0x6f8535d12bc026,0x17bf457515a45651363cdccf912bc026,0x83f59bf457515b3df0b1725744af0944026,0x20ba4e70cf92c58b151234026,0x20fd66fd39c44d8f7c33e4b16257448d0944026,0x45f0cf92d74493123024b,0x33e48d222d868c12cc48c0924026,0x209d80ccfbf33e48d2,0x1be04e7137c45f11363df0f3733e4b5d2c508f21230026,0x83f5be04df117c457515944d8f3b3cdcf1733e4b5d25748f412bc026,0x1be055f11383decf3934e4b1623448b512c84af1238026,0x4d74b1523448b522cc4af1238026,0x135d23448b522cc4af092c026,0x4d744af1230026,0x82e1be044e51363decf372cd848d0a34026,0x135d12bc026,0x6f8137b3ce48d422c84af0938026,0x6f819bf4ded13622c84af1234026,0x20bd3efcf9c2b408b222c4249,0x20bf5f04cfb2dec8bb1a3448c,0x66fd3bf4ded35c4d6d1382b408b422c87151230026,0x1be066fd79c4d7135b44e11362b408b21230026,0x6f819bf5e7113844d88b212bc026,0x4d6cf5c2d708b21c544af1230026,0x6f859bf44d88b212bc026,0x4d713593de89151234026,0x4d70cf92cd88d422c86d40934249,0x66fd13844d88b212bc026,0x209b80bd9bf567513c44e0b152b408b30934249] else (if j < 29 then [0x205466fd1382c54ad012bc026,0x19bf44e0b152b40026,0x20da81560515e70f5a3d60f3722cc48e11a824b,0x836a0515e7159d3d68f372c5495a22cc24c0924026,0x82699bf5600d171a3846a,0x81459bf5674cf62c548b312bc24c0924026,0x66fd59d44e0b1512bc026,0x837179c4d6cf372c54ad11ad44b311b4026,0x827159e3460d17123846a,0x5e70f373464d1724d88d3,0x5e7135c4d6cb152b448b30930026,0x19bf44e0b1512bc026,0x20dd66f95bf4d7113c33d88d512ec24f,0x66f935c346cb1513d04b3123848c093c026,0x83f5be156fd37a44e0ad023d08d2234424d,0x33dc8d22344291,0x19be4de935c44e0d372c54ad024dc8d223448b312c8026,0x66f95bf3d74b1b2b408d1,0x179d44e0b1523484af1238026,0x13be4e74d5c33dc91522c871512bc48f0934026,0x1be144e0d392c544af123c026,0x4674cf72c548b212cc026,0x4674cf72c544af123c026,0x81517bf4d71359467491522c8715123c026,0x17bf4d71359467491522c8715123c026,0x5e751382c548d212bc026,0x19be5e7135c2c548d222cc026,0x45ecd5a22c84af1230026,0x11382c548d212bc026,0x113833dcb1512bc026,0x66f935c44d8cf62b408d5,0x1be066f935c2c54ad1234c8bb0930026] else [0x82660556f8557d45f11383d704f412cc24b,0x211c8145be166f959d45711383d70f373468cf62c54ad125688d30930026,0x44e0b1512bc026,0x6f8557f4d7113844dccf62ce0ad01acc4b3092c026,0x6f8535c44e11373d74cf7092c249,0x6f8579c44f51383d70cf723d824b,0x1be14d711382c50ad0092c026,0x1be144e0ad112bc026,0x6f8513812bc026,0xb382cdc8b30928026,0x6f8137d4ded13844dccf62ce0afc2b408f622cc6b312cc026,0x11383d74cf612bc026,0x44e0cf612bc026,0x3d70cf72df48f622cc6d212cc4980924026,0x20fd826d9bf33dc8f723c88d211a824b,0x113812bc026,0x19bf4de8f3b3560b1423446b513404b5,0x1be066f8f3b2c508d113404bb,0x157f4df137a3cf4f3b3560b142344696134046c0930026,0x5e7557b3c646b31a584b2,0x203255fcf3d3cecf1b3568d582c508d11abc4d012bc46b0924026,0x8405be04ef88d11340475,0xcf723444af11ac026,0x83ed9be4e7137a4d68f1933dc8d622cc6b211d4251,0x33dc4af11ac026,0x4d7113933dc6b211a8026,0x19bf4d7135844ecf5933dc6b30924026,0x814917c3560cf72ce48b31b4848f11a8026,0x17bf55f4f7b3464cf72ce4b1424e46d2134048f11a8026,0x20fd66fd37c3d60d1933dcb392c509391b484d0123c46a0944026,0x19bf4df137a4d70d1933dcb141b486b31a444d0123c46a0944026,0x179d3d60f3b3564b141a4424b]))) else (if j < 33 then (if j < 31 then [0x209866f957d4df113a33dcb1424508f2123024b,0x66f91393d60cf72c508b311a8026,0x19be44e4f5833dc6b311a8026,0x816a05266f8b140928026,0xcf712bc026,0x3564b3723446921a3c4b31238026,0x20dd81e60775efd59d3d64cf62cdc8d2234469212cc48e0124026,0x20dd81e6077567557a4e7d37c4d60f59345ccf623488d11a484b312382490124026,0x135c44e913933d8b14092c026,0x8404d7f33e448e,0x2c544af092c026,0xcf933d88b422cc7371b4868f093c026,0x825959c4df135a4d60f593c5ccf62b4091422cc6d21a3c24f092c026,0x20db4e7137c4de91373d64f17345ccf622cc6d2123c24f092c026,0x5674f5b3c5c6b31a404b2,0x4d693583d6cf593c5ccf933d8b1423488d1093c026,0x55ec7391cdc4d61238475,0x567137a4d693583decf59345cb142b588d222cc6af12c848e093c026,0x836d39c2c508b312c84af1238026,0x836d57a4e713583decd1712cc48e,0x850159e5670d5a3474b14,0x157b2ce4b1713584b31238026,0x4af092c026,0x55ed37c4de8f59345ccf62c504b3125448d093c026,0x20575e7535845e8d5933e0b1424508b212cc026,0x137c4de935c3d64f19345ccf624504b3125448d093c026,0x5e753583d64cf82c50ad622c86d7,0x815d37a4d60f5933d8b142b588b21acc4b2093c249,0x12bc026,0x5e70b142b58026,0xb142b58026,0x2c50026] else (if j < 32 then [0x19be5e70f373570d5a22cc026,0x179c4d60f5b3d64d5c35688f622cc026,0x179c55ecf593464b5823d44960a4404d,0x825d79c55ed37b4d64f593568d192d6024f092c04d,0x66f979c44d8f5d3cdcd5c3568d19,0x825d79c3d64d5c3568d582d60026,0x80c5be13e70f5d3d606af12b824b,0x6f859bf4d6d17c3d6cf582b54026,0x19bf5670f582b5c026,0xf582c648f61c64026,0x80c57bf4decf3734d893723d4026,0x66fd79c2b5c026,0x179c2b5c026,0x117a3d60f3735708f61c54026,0x80d579d4df4b3823dc8f41250490,0x20315ef979d4df535a3cdcd3623dc026,0x5ef979d3cdcd5c3560026,0x17bf44d8d5e3560d3723dc4ae,0x17bf5e7519c3d60cf6,0x5efd79d4df11363cdcd38346ccf623dc24f,0x17bf5e751363cdcd5e35608f712b824f,0x5efd79d4df515c3cdc4ae,0x20de6f8179d4de919c4570f372cd88f612b824b,0x17bf5e7515c3cdcd5a3560d3623d84ae093c24b,0x179d3cdcd5e3570d5a3560026,0x5e7557a346cad725648f50a4404d,0x2b5c026,0x17bf5e74f393cd8026,0x5efd79d3cd8026,0x1be04d6519d4568f3712d0026,0x83757bf5e74026,0x6f8179d4d6d19c4570f373574cf8] else [0x17bf5e74026,0x1be15efd15923d0026,0x8371be04564f7b3cdc026,0x4df113623608d423448b21a3028c094c249,0x17bf3cdc026,0x20dd82657bf4efcd38,0x17bf4560026,0x5efc026,0x179c4564026,0x179c34e0026,0x6f851363efcf5d1cdc690,0x179c22c8026,0x5e70026,0xd372ce48b512d0026,0xad814e4026,0x815137c34dc026,0x115934e4026,0x4564026,0x26,0x5e751583df4f1935eccfc33d88b11a384b0,0x17bf55ecd7d33d8b1722c44b612c048c,0x5ef979c44e4f9d,0x205a4d6d3582cdc08c,0x837d7be5e713583464cfc33e8cf62cdc8b11a384b212c008c,0x66f979c44d8f373570d5a3464cf6,0x11582b604ae,0x20de55fd37d44e0f9c34e4cf6,0x4d6d35834e0cfb2c548b5,0x4df4f9c2b548f41ad449411ac24a,0x83797be55fd39c4d6d35844e0f9c33d8b152b604af,0x1be04e7135b45f4f37345cb7d2b544af,0x20de66fd7be567135844e1136345ccf62b604af])) else (if j < 34 then [0x205b80d60314efcf5a3cdcb7d256848c,0x20de66fd7be5e7135844e1136345ccf62b604af,0x20df4d6d3584560b182c5493b22cc6b5093024a,0x20df827609b66fd7be4d6115844d8f5f23d08b3093024a,0x44d8f5f3cdc8f5,0x837d9bf5ef935845611363d7cb7d2dec48c093024a,0x8275be04e7135b4d60b1712d448d,0x8275be066fd39c4df537b4d6d3582c5cafc123424c,0x20df6f819bf5ef979c4d6115844d8cf612bc24a,0x6f8535844d8f9c3670cf61b504d4123424c,0x837d9bf5ef979c4d6115844d8cf612bc24a,0x20df6f859bf4d6113634dccf62344490,0x20dd82f59bf3e708d122c86b2,0x66fd7be5e71358456113633d8ad8,0xb1822c8292,0x19bf5ef8f9d33dcb1524548f413d024c,0x20fd66fd7be33eccf72c548f422cc24c,0xcfb2c60b1524548b213d024c,0x83f605566fd7be33dcb1923d08b2,0x83f59bf5ef91363c5ccf72c644d1,0x83f59bf5e7117d3e70f582c644b1,0x19bf5ef979c4d6115844d8ad8,0xd582b4493622c84af,0x3cecf363560b1724d84af,0x19bf5ef979c4560f3634d8b1924d84af,0x66fd7be5e7117d34d86ae,0x1be05ef939c4d6d35945f515823548b91acc46b,0x20dc567157d45f4f3b3cd8d1724d84af,0x66fd59c55f517d3cecf3634d8d1724d84af,0x66fd7be5e7115844d8ad8,0x17bf45f515844d8f3a3ce0d7b,0x17bf4d611363ce0f372c64ad82b4424a] else (if j < 35 then [0x5efd57b44d8f3a3ce0f3735ecb192b6093a,0x66fd79c45611363ce8ad8,0x850605b3e7cf3b3cd8490,0x205b5f057bf4570f3b3ce0f363574b19,0x17bf55ed37b4560f3b3cd84af,0x4df137b3d60b192b60ad113d0491,0x19bf4df137b4d611363d60f3b3cdcb582b408b4123424c,0x19bf5efd37b4d611363cecf393cdcb192c54ad8124424c,0x19bf5efd37b4d611363cecf372c64b152b608f4124424c,0x17bf45ed1363d68f383cdcd1b33d824e,0x17bf567917d345c24e,0x19bf5efd35846fd17b44d8f3b3ce0f37345ccf62c6024e,0x20555efd37b45ecf3935ecb182c548d11a3024a,0x205566fd7bf4ded35845ed1363cecf3735ecd172c60b15123024a,0x66fd7bf5e7135844e11363cecf37345cb152b608f4124424c,0x837e05b66fd1363d60f3b3cdc8d11258490,0x19bf5efd79c4d6113844d8f3b3cdcd172c54ad823d04af,0x19bf5e7115844d8ad8,0x17bf4e7937d4d68f5b3464b18,0x66fd39e4d7135a4d60f5b3ce0b1423484d2,0x66fd17d44ed13833d8b372c508d21b484d20b4824c,0x45606f61b484b3123446e,0x203656f915833eccf82d60b3924e48d21bd86d212cc24a,0x15be4560f7b33ecb582ce4b3724e48f623486f61b484f612cc24e,0x66fd7be5e7115844eccf62cdcb182c508d21b484d20b4824c,0x19bf5ef979c456113b33d8b372c508d21b484d20b4824c,0x66fd79c4d7135a4d611583ceccf62c508d21b484d20b4824c,0x5e70f3a2c504d2,0x80c99bf44ed13833dcb1423486d21344252,0x1be166fcf5a3cf4b14,0x1be0567157b3d68d5a2ce4b142b404d1,0x203244f113935ecd582ce4b1425608d21d60252] else [0x20325e7117c3568cf82ce48d022cc46b,0x20325e7117c3568cf833dcb392c5093923486d212cc248,0x66fd79c55ecd7b33dcb1423486d213484b30b4824e,0x80c99bf5e70d5a33e0cf72ce4b1423486d213584b3,0x80c99bf5e70cf833dcb392c508d21b484d6134024c,0x20523d6cf5833dcb392c5093911c4248,0x159c55ed1393d68f17356c4d6,0x20523d6cf5833dcb392c50939,0x19bf55ed1393d68f17356c4d6,0x203266fd79c55ecf1733dcb392c508d21b484d6134024c,0x19bf44ed1383d68cf72c508d2135848c,0x66fd79c4560ad8,0x19be55ecf5b33dcb14,0x1be166f959c4560f3b2c504b3,0x567557d55ed3592dec6d41abc46f,0x56f959d55f557b34f4cf62decb382c508b31b486b313584d212d4248,0x66f979c4560f5b2c504d612d44b3,0x179c567515a345cb141bd851512d4470,0x15be45691363568d172decb141abc248,0x6f8579c567537f3d6cf17345ccf62decb382c508b31acc515135c4b5,0x66f979c4560f5b2c5024c,0x6f859be55ed17b3cecf363560d192d6c6af12bc46f,0x117b3574d582c548f423488b30930248,0x6f859be55ed17b456d1583d6cd5d2d6cb152b584d712bc248,0x82ed9be55fd35d4d6115b4560f5b1c544d611b424e,0x81ed9be4dfcfbe3ce4b3912c446d,0x82edbe166f959c4d6115844e11363d6c4d611b424c,0x6f859be567157d456113844d8f5b22c84d612bc248,0x6f859be567157d55ed17b45611383d6cb1512bc248,0x19be45ecf3b2c548b311c024c,0x1be166f959c55f557b45ed15844e0f5b2c544af,0x117b3e74b1722c86f60930249])))) else (if j < 42 then (if j < 39 then (if j < 37 then [0x20ba56f959d45ecb1522c824c,0x20bb6f8559d44d8f9d33d8ad00930248,0x66f979c56f959d4560f9d33d8b1523d88b21bd824c,0x5ef979c3cd8b1723d88b312cc46b,0x1be15ef979c56751583d6cf3622cc68e12cc46b,0x6f857be5e7159d4560f5b2decb182c548b312cc248,0x19be5e711583d6c4af,0x5ef979c3d68f36345c474,0xf3a3cdcb7b12bc46a,0x19be5e70f5a345c8b312bc249,0x3d608b31a34248,0x113d44e0cf722e08b31acc68c1348248,0x826dbe144f51383e74cf723484d1,0x1be166f93be4d611383d68f3933dcb7b2c508b31a30248,0x6f859be4ded35845ecf5a3d60b7b2b408b312cc248,0x1be166f957b4ded17b3d68f372dec8b312bc248,0x66f979c55ed15a3d68d1722cc4af,0x45ecf5a33d88b2,0x117b3e74f5a22c868c,0x20bb6f8559d44d8f5a3cdcad6,0x179c4560ad8,0x4df537a33dc6d21a344d1,0x1be15e7535844e913844d8cf72b4068d123424c,0x6f8579d4d6915844d8cf72b4068d123424c,0x83ee05d8165be15e7515833dc4d0,0x1be15e7535a4560cf72b408b21a3424c,0x6f8179d4d68f3b33dcad622c84d1,0x8151be05e7537a4d69358456113633dc8d611a824a,0x20546f8179d4de935a4560f5833dcb1923588b2135846a093024a,0x5e7535a4560cf72b408b21a3424c,0x44d8f5a3d64cf72cdc68c,0x1be05e8579d3d68f3b3cdccf72b588b21a3024c] else (if j < 38 then [0x4df537a3560cf72b588d4123846d,0x20bc4df537a1a304d4123426d,0x83f5be15e751383d60cf72b408b722c868c,0x5e751583d68ad022c824c,0x4560f5a2b608b2,0x179d3d68d5c33d8ad822cc46d,0x11363d74f583cdcb1712cc470,0x5e755be3d74f583cdccf62c5c8f622cc4b311c024e,0x2057814579d3d74f5a3560cf62c5c8b30930249,0x20de44e91371a3824a,0x15be567557a457115844e8f373570d582c6868e0acc24a,0x1be055e935c4d6915844d8f373560ad822cc68e0acc24a,0x159d55e935a456113a3d74f593cdcd5c3560b1a2c5cad822cc68e0acc24a,0x567515c4560f5d3d68f593560b1a093824b,0x825d59d456113a3d74f5a3d64d5c3560b172b60ad11acc68e0938248,0x20de5e7557b2c68b18134824e,0x816179f4d784d3,0x6f819be5e7515c3d74f583cdcb7a22ec6bb1acc68e125c46b093824a,0x179d55ed13a3d74f5a3d60d5c2de8b1722ec8b31aec6b31a3846b093824a,0x825e0574560f5d3d68d5c3560cf62c5cad8,0x5e7cf3734644d31258490,0x55e935a44d8d5812bc490,0x837179d56fd35c4d691363560ad812bc496124024e,0x83720575e755bf3d68d5833d8ad812bc24b,0x837179d44dcf5a33d824a,0x5e7559d46711363d68f593560cf822cc491,0x179d44e11363d70f5a3560cf62b608b31348491,0x81d579d44d8f5c3d60cf622cc68c134c491,0x56fd59d3cd8b9c,0x11583d68cf62b60ad7,0x211e4df135a4d64f5a3d64d5a3564ada23d08d11bd068c134c2af,0x137c4d693594674d1b2c548b3093802c] else [0x80d519c3d68f593564d1b33d88f422cc6f4,0x4d651583d68f3733d8ad622cc4af,0x157a4d6119c44e8ad6,0x6f8557b4df537a44e913833f0cf62b508f7,0x209980c5be15e7557b4df51363d68f3733d8ad82b504af,0x83760553cdcd3633d88f7,0x81d579d44d8f5a3d60cf62b608f722cc491,0x5e753584670f5a3cdccf62b60ad622cc4af,0x5e7535a44d8f3733d8ad823dc4b312bc496124024e,0x179d4d68f373560cf62c68ad82b588f712bc496124024e,0x20314d6919d45691583cdccf833d8b1a2b60ad623dc4d7124024e,0x4560f5a3cdccf62b608f7,0x20dc826179d4674f5a3d60f37345ccf62b608b312cc497124446c,0x209866f979d467513c3d74f583cf4f37345cb7a2b608bb1aec6b31a384d3125c46b093824a,0x837609866f979d467515a44d8f5d3d60f373568d172de8ad82b588d122ec8b31a304b3125c46c093824a,0x179d467515a3d68f583cdcd1733d8ad82b588f622cc4b3,0x11583d68f3733d8ad8,0x20dd5efcf7a33e08f5,0x205780c4f5a3d6493623d468c,0x4560f5a33d8ad8,0x209a44f0f3d3cecb9c2c50692,0x5e751583d68f5933dc8b3,0x826117a2ce48b31a3c68c134824a,0x826579d55eccf91a3c68c,0x6f8579d45e913d3d60f3b2ce4b1423408b31a304d2124424a,0x1be15e7535a3d60cf72c508b3124424a,0x6f8579d4d68f5833dc8b3124424a,0xcf72c68b1523d08b31bd068c12cc24a,0x44e91393560b9d1a3c68c134846b,0x6f8157d4de935a44e8cf72e74b1a23d08b31bd068c12cc24a,0x19be5e7535a3d60cf722cc491093024a,0x66f979d4d68f5833dc8b3093024a])) else (if j < 40 then [0x8151be066f957d4de913a22cc496093008e,0x6f8557d4de913a3d70f3b2c504b5,0x66f937a4d6913a3d70f583cecd3922cc4961248490093008e,0x66f979d4d68f583c5ccf722cc24c,0x11583d68ad8,0x5e751583cd8b14,0x5e7515844d8b14,0x5e74f5834dccf62c508f623486f6,0x456113a2c50ad8,0x19be5efd5a14e7535a4d64d3733e07151a3848f093804a,0x66f97bf4e7537c4de935a4d64b152b608d22344715124446b,0x80d17bf4d693592be08d009b424c,0x19be5efd39d4df137a4d693592c54ad82348715124446b0930248,0x19be5efd35a4d64b15245447111a8248,0x19be5efd39d4df137a4d693592c54ad824547151bc84910930248,0x837e05981517e14e7535a4d64b152b6048f11c046e093024a,0x66f97e15efd39f4e7537c4de935a4d64b172c54ad824547151bd86f412bc491,0x135a4d648d423448b21a5046a,0x5f8539f4d693592b604b4123824c,0x135a4d648d423448b21a5046c,0x66f97e15efd37c4de9359456913a3d6cf372c5cb152b609151c544af,0x135c4d6cf7a2c548d423446b5,0x4e7135c4d6d3593de8d1b2c548f422cc6f41ad44f412bc2af,0x4d7135923d08d522c84af,0x157a456113a3cdcad8,0x179d2c60b15235068e,0x8260d37235424a,0x20985e7d79d3cdcd172b6048e093824a,0x456113a3cdcad8,0x5e7557a4568f5b2c5cad823d48b3134448f,0x4560f362b6024a,0x8371be156751583574d59126024e] else (if j < 41 then [0x81459be55e91583d6ccf823d48b312bc498124024e,0x55e935d4560ad82b448f522cc498124024e,0x11583cd8ad8,0x20db5e7539c4d6915a4560f5b2c508b21b4824c,0x836e0575e74f5923488d11a3046a,0x20db5e7557a4e713584560f7b2c508b71a3824e,0x20db836579d4e7135a4d611583d6cb1423488b312cc24e,0x179d55e915844ecf5b22cc4b3,0x4560ad8,0x115a4564cf933d8b371acc248,0x20db66f979d45691593cdcd5933d8b1423d86b311ac24c,0x836d9be5e7535a456915933d88f622cc46b,0x55e935a3564b1523d08d222cc4b311ac2b3,0x19be5e7535a456915933d88f622cc46b,0x19be5efd15a4564cf82cdc8b311a824e,0x66f97bf45691592cdc8d122cc46a,0x66f957a4d6115a4564cf622cc46a,0x19be5e7535a456915933d88f622cc6f6,0x85060593dfcf393cd8470,0x17be55f0fbf2b608d923484d9,0x66f979d4568f5b2b608b3,0x5efd19d3d68f59234848e,0x3d68cf6235846b,0x5efd19d45691593d68f59356446b,0x13594568cf722cc4b3,0x157a467515a3d68ad822cc46b,0x159f55f119d3d68cf62c68ad6134846a,0x19be5e7515a2b608b3,0x66f979d456d15933dc8b3,0x17be5e751362d6cb1613404710930248,0x66f97be5e7515b45648b31340248,0x5ef935f33e44d1] else [0x19be5ef979d4d6cf593cdcd7d33e0b362c506b311ac24e,0x179d55e8d7d2d6cb141be06b71a3846b,0x19be5ef979d55e915b44d8d7d2c58b14134446b,0x17be4565137,0x81e57be5e7519f456cd7d2d688d31bc868e,0x66f97be5e7557a4d6d15b44f0d7d3564b5a1a38248,0x179d4df4d1611b424e,0x179d4df515b4564b382c58b1511b424e,0x179d34e0ad0,0x66f97be5e74ad822cc46b,0x827607980c53bf3ce0f1624e046b,0x80c59be5efd57c4df515d456cd59234c6bb1adc46b,0x66f97bf5e7557c456cd593458b162b4446b,0x19be5efd79d55f115b3564b162b4446b,0x19be44d8f3735e8b5b2c586d01adc479,0x4df113633e46b61acc4d211cc46d,0x66f937c45651363cdcd7a345ccf92d6c8f422cc6af12cc479,0x137a44d8f7c2c588f422cc6b21abc4b3,0x19be4df137a44d8f7c33e4b1623d08b31ad86af12cc46b,0x19be5e74ad822cc46b,0x19be44d8d7a33e4b5b2c586d21adc248,0x1be166f979d4df11363df0cf92d6cb162c506b7,0x66f979d4df1359456d1363df0cf92c588b31adc46a,0x66f979d4df11363df0ad822cc6b7,0x19be5e751363df0ad822cc6b7,0x66f979d55e937d4d6d15b3564b5a11d0470,0x5e751593ce0b5911d046a,0x19be5e7537d4d6d15b4564b161ad447411c046a,0x5ef979d4df115b44d8cf82cd88b311c046e,0x19be5e7515b45651363df4cf822cc6b511a8249,0x19be5e7515b4564f7d2cd88b311a8248,0x66f979d44d8ad822cc6b7]))) else (if j < 45 then (if j < 43 then [0x19be5e7515b45651363df48b311a8249,0x66f9359456d1363df0cf91b444b311e0470,0x19be5e751363ce4ad822cc249,0x66f979d456d1592cd88b311a8248,0x19be5e751362b608b3,0x66f979d2b608b3,0x19be5e7515b2b60249,0x115933e48b21b44248,0x81d137a2c58b1522c824c,0x66f979d456d13633e4ad8,0x5e7515b44d8cf82c5cad822c8248,0x19be5e7515b44d8ad8,0x66f979d456cad8,0x5674cf92de88b61a3048d,0x9151b4046a,0x66f979d2b6048d,0x66f979d33e4ad8,0x19be5e74ad8,0x4564b171a3046c,0x179d4568cf62c58ad822cc46b,0x20756f8135d4d6cf7a3cdcb9c22dc46b,0x3de8f36356c8f4123846b,0x20da80c579d33d8ad8234468c11b046b,0x83699bf3ce4f362c58470,0x179d33e0ad8,0x66fd15a3d64b162b4046a,0x1be04564d1733f0cf922dc51611a806e,0x1be066fd37c456d15933e477a1a304b312c446a,0x6f8137c456d15933e4b1622dc68d,0x467077a1bc84b31234249,0x6f8137a2c586d01a3424c,0x1be066fd37c4de91593d64cf92c5877a11a824c] else (if j < 44 then [0x3d64cf91b4446b,0x81d157a33e4b162c548b31abc4b3,0x66fd13b3d64cf92c5897a23488d1,0x4570cf92458716134846b,0x6f819bf55e937c4de91593d64d7a33e4b1625e877a1abc24c,0x82e935c44d8b591a3048d,0x20ba66fd35c4564f592c5cad0235068c,0x5e74ad8,0x135c456513635ec68d,0x67055c045651363decb172b4046a,0x11363deccf91a344b3,0xcf81b4046a,0x5e7139c44d8d3b2c5891622c86f412cc46a,0x5e7115935ec68d,0x5e7157a33e091624508b71a3c4b511c046e,0x5e7115944d8cf82c50ad624508b922dc4b511d047011b846a,0x66fd39d4d6cad6135c474,0x179c55ed39d4d6d3594564ad611d0470,0x5e7135b4d6515935ecb14245469312bc46a,0x19bf5e7139d35ecd1b2c50474,0x179c456513635eccf82c5046a,0x826537b3cecb162c544af11c046a,0xf9c2c584ae,0x157c4ded15944e8f3b2c58b1522dc4af11c046a,0x4e7137b456513a2ce0b162c548b711c046a,0x456468c12b846a,0x5e7115944d8d7b33e046a,0x179c456513635ec46a,0x179c44d8f7a3cdc8b222c446d,0x82e579c55e913635ecb592b408b21a3046d,0x137a44d8b152b6024c,0x11382b60ad123d08b212bc248] else [0x137b44d8ad822c84af,0x4d64b592c58b151abc68e11b424a,0x20555e7137b4d64b162c54ad0234446b,0x826e07967859bf4ded15944e8f7b2c58b152b4448e11ac24a,0x20555e7137b456513a35ecb592c58b152b446b71a3846b,0x139c4df515d456513a2d608f5,0x66fd39d4d6cad6135c494,0x20555e7137d4d6d15944e8b582b5824b,0x815579c4ded35b456513c44e8d7b2c58b152b4468e11b046b,0x44d8b152b604af,0x4d64ad812b8248,0x66fd57c4df4b592b446d41abc248,0x20542cd86b3134846d,0x81e59bf5e7157c4df4f3b2d646d41abc69411bc46b,0x81e5be166fd1363decb142b4046f,0x209981e59bf5e7157c44d8b142b406d81adc47111bc46b,0x81519bf5e7157c44ed1363cecd7b2d64b141b5068c12bc46b,0x19bf55f135d35ecd172d64b162c50ad123486d41abc46b,0x81e59bf5e7157c44d8f3933e0b142b408d811bc46b,0x19bf5e7157a456513b44d8f3b35ecb141b504af,0x157b45644d2,0x179c4e7115944d8d7b2c504af,0x205580c579c4df535b456513a3ce8d7b2d60ad6123846b,0x137d4d6cf3a2c50ad82b586af11ac2af,0x44d8ad8,0xad8,0x179c45711362c5046b,0x205966fd15c4564f7b2b586ae,0x5e7157a4570f392c5446c,0x179c45711592b586ae,0x5e7157a3ce44d2,0x179c55e937c])) else (if j < 47 then (if j < 46 then [0x81559e166fd37b456513a3decd1b3458b152b44248,0x5e7137b456513a2ce0b162c54249,0x5e7137b456513a3decd162ce0b152b54ad1,0x5e7157a,0x179d4ded159,0x5e7557c3ce4d593458ad123d446b,0x81d59bf5e7535b2b588f4123846b,0x179d55f137a3d64d593458248,0x17be5e74d5b345cb161a3848f,0x66f979d4564d172c58ad123d06f611ac24a,0x19be5efd79d4564f372c58ad11bd846b,0x66f979d4564d172c58ad123d06f611bc46b,0x17be5e75136356cd3733e0490,0x19be5efd79d4d6cf3734dccf8,0x19be5e75159345cad123d06f611bc46b,0x66f915923d0248,0x66fd57a4564cf9,0x66fd79d457115933e0b1723d046b,0x55e915923d0248,0x19bf567557a467113a2b588f5,0x66fd57a4564d1b345c8f5,0x19be5670f7a345c8f5,0x5674cf62b408f5,0x55e915a456513a3ce8f3723d446b,0x159d4df0d362b586ae,0x157a4564248,0x816515a4564f393cd8cf82c68b1611c024e,0x205956751593ce4f3633e0b1a2c5847009c024e,0x55e935a3cdcd3612bc470,0x157a456915944e8f371bd04b3,0x567557a4564ad1,0x159d55e9159] else [0x157a4564cf9,0x66f959c44e88f422dc6f5,0x55e9159,0x3ce4f362c5c46a,0xf362c5c8f4,0x15bf4560f393cd8b17,0x157a4e70f7a3cdc8f5,0x15bf55e939c2b408f923d046b,0x159c55e8cf9,0x567157a,0x55e939c44e8f3733d88b3,0x19bf567539d4d651583cdccf623d08b31a384af,0x19be55e91363d68f3733d8b3622cc68e,0x4df135a4d64d9d3468b1511ac24a,0x209a66f937c4d693592c5cb1523d88b311ac24e,0x4df135a4d6519d346cb1522cc24e,0x826d9be5efd79d4e7535a467113633e08f623d06b512bc46b,0x157a44e8cf82c548f422cc46b,0x55e913a33e0b1523d08b3,0x2057567515844dcf5933e046a,0x20575ef915844e91373d6468e,0x55f139d34dc8d71a3848f,0x157a44e8cf823d08b3,0x55e913a33e08f4,0x157a44d8d371a3846c,0x157a4d6913a33e4490,0x825d79d44e913733e424a,0x157a44e88f4,0x157a44ecad0,0x55e913b,0x55e8b14,0x20dc81597bf5e7559d3cd8b1723d44af]) else (if j < 48 then [0x5efd79d5674f5a3d64f362c5c8f5,0x179d567515844e0f5a3d64f362c5c8f5,0x5ef957a,0x17bf5e74f382c5c4f6,0x157a,0x5e7535a4674f9d3d704af,0x5efd79d,0x5efc4ae,0x5efd37b3ce4b381a40250,0x17bf3d60cf6,0x5e70ad0,0x17a05e7159e567137a,0x17bf,0x815d37d4d6cf9c3cecad523d86f6,0xb362bd024d,0x815537d4d6cf9c3cdcad5,0x567137b3e70f3b,0x179c,0x1139,0x137a,0] else []))))))[i % 32]?.getD 0
def readInput (i : Nat) : Mask := mask (premise guard (inputCode i))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section0 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 0, Sat v (unpack (saved i))) :
    ∀ i < 24, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 0) hp h 0xbf959b (by decide +kernel)
  have h := advance (base := 3067) (i := 1) hp h 0xbf7037 (by decide +kernel)
  have h := advance (base := 3067) (i := 2) hp h 0xbf8630 (by decide +kernel)
  have h := advance (base := 3067) (i := 3) hp h 0xbf9635 (by decide +kernel)
  have h := advance (base := 3067) (i := 4) hp h 0xbf76b4 (by decide +kernel)
  have h := advance (base := 3067) (i := 5) hp h 0xbf96b7 (by decide +kernel)
  have h := advance (base := 3067) (i := 6) hp h 0xbf709e (by decide +kernel)
  have h := advance (base := 3067) (i := 7) hp h 0xbf809f (by decide +kernel)
  have h := advance (base := 3067) (i := 8) hp h 0xbf90a0 (by decide +kernel)
  have h := advance (base := 3067) (i := 9) hp h 0xbf771b (by decide +kernel)
  have h := advance (base := 3067) (i := 10) hp h 0xbf8774 (by decide +kernel)
  have h := advance (base := 3067) (i := 11) hp h 0xbfa791 (by decide +kernel)
  have h := advance (base := 3067) (i := 12) hp h 0xc07 (by decide +kernel)
  have h := advance (base := 3067) (i := 13) hp h 0xbf77bd (by decide +kernel)
  have h := advance (base := 3067) (i := 14) hp h 0xbf97c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 15) hp h 0xbfa7d7 (by decide +kernel)
  have h := advance (base := 3067) (i := 16) hp h 0xbf717e (by decide +kernel)
  have h := advance (base := 3067) (i := 17) hp h 0xbf817f (by decide +kernel)
  have h := advance (base := 3067) (i := 18) hp h 0xbf9187 (by decide +kernel)
  have h := advance (base := 3067) (i := 19) hp h 0xbf9188 (by decide +kernel)
  have h := advance (base := 3067) (i := 20) hp h 0xbf9189 (by decide +kernel)
  have h := advance (base := 3067) (i := 21) hp h 0xbf918a (by decide +kernel)
  have h := advance (base := 3067) (i := 22) hp h 0xbfa8a2 (by decide +kernel)
  have h := advance (base := 3067) (i := 23) hp h 0xbf78cd (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section24 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 24, Sat v (unpack (saved i))) :
    ∀ i < 48, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 24) hp h 0xbf98d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 25) hp h 0xbfa8e5 (by decide +kernel)
  have h := advance (base := 3067) (i := 26) hp h 0xc15 (by decide +kernel)
  have h := advance (base := 3067) (i := 27) hp h 0xbf7231 (by decide +kernel)
  have h := advance (base := 3067) (i := 28) hp h 0xbf8232 (by decide +kernel)
  have h := advance (base := 3067) (i := 29) hp h 0xbf8234 (by decide +kernel)
  have h := advance (base := 3067) (i := 30) hp h 0xbf8233 (by decide +kernel)
  have h := advance (base := 3067) (i := 31) hp h 0xc19 (by decide +kernel)
  have h := advance (base := 3067) (i := 32) hp h 0xbf8235 (by decide +kernel)
  have h := advance (base := 3067) (i := 33) hp h 0xbf923f (by decide +kernel)
  have h := advance (base := 3067) (i := 34) hp h 0xbf9240 (by decide +kernel)
  have h := advance (base := 3067) (i := 35) hp h 0xbf9241 (by decide +kernel)
  have h := advance (base := 3067) (i := 36) hp h 0xbfa24b (by decide +kernel)
  have h := advance (base := 3067) (i := 37) hp h 0xc20 (by decide +kernel)
  have h := advance (base := 3067) (i := 38) hp h 0xbf8994 (by decide +kernel)
  have h := advance (base := 3067) (i := 39) hp h 0xbf9998 (by decide +kernel)
  have h := advance (base := 3067) (i := 40) hp h 0xbfa9b1 (by decide +kernel)
  have h := advance (base := 3067) (i := 41) hp h 0xbf72a8 (by decide +kernel)
  have h := advance (base := 3067) (i := 42) hp h 0xbf82a9 (by decide +kernel)
  have h := advance (base := 3067) (i := 43) hp h 0xbf82ab (by decide +kernel)
  have h := advance (base := 3067) (i := 44) hp h 0xbf82aa (by decide +kernel)
  have h := advance (base := 3067) (i := 45) hp h 0xc27 (by decide +kernel)
  have h := advance (base := 3067) (i := 46) hp h 0xbf82ac (by decide +kernel)
  have h := advance (base := 3067) (i := 47) hp h 0xbf92b9 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section48 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 48, Sat v (unpack (saved i))) :
    ∀ i < 72, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 48) hp h 0xbf92b8 (by decide +kernel)
  have h := advance (base := 3067) (i := 49) hp h 0xbf92ba (by decide +kernel)
  have h := advance (base := 3067) (i := 50) hp h 0xbfa2d4 (by decide +kernel)
  have h := advance (base := 3067) (i := 51) hp h 0xc2e (by decide +kernel)
  have h := advance (base := 3067) (i := 52) hp h 0xbf7316 (by decide +kernel)
  have h := advance (base := 3067) (i := 53) hp h 0xbf7315 (by decide +kernel)
  have h := advance (base := 3067) (i := 54) hp h 0xc30 (by decide +kernel)
  have h := advance (base := 3067) (i := 55) hp h 0xbf8317 (by decide +kernel)
  have h := advance (base := 3067) (i := 56) hp h 0xbfb319 (by decide +kernel)
  have h := advance (base := 3067) (i := 57) hp h 0xc34 (by decide +kernel)
  have h := advance (base := 3067) (i := 58) hp h 0xbf9323 (by decide +kernel)
  have h := advance (base := 3067) (i := 59) hp h 0xbfb326 (by decide +kernel)
  have h := advance (base := 3067) (i := 60) hp h 0xbfb32e (by decide +kernel)
  have h := advance (base := 3067) (i := 61) hp h 0xbfb346 (by decide +kernel)
  have h := advance (base := 3067) (i := 62) hp h 0xbfb349 (by decide +kernel)
  have h := advance (base := 3067) (i := 63) hp h 0xc3a (by decide +kernel)
  have h := advance (base := 3067) (i := 64) hp h 0xbfb36c (by decide +kernel)
  have h := advance (base := 3067) (i := 65) hp h 0xc3c (by decide +kernel)
  have h := advance (base := 3067) (i := 66) hp h 0xbf73b3 (by decide +kernel)
  have h := advance (base := 3067) (i := 67) hp h 0xbf73b4 (by decide +kernel)
  have h := advance (base := 3067) (i := 68) hp h 0xc3f (by decide +kernel)
  have h := advance (base := 3067) (i := 69) hp h 0xbf73b5 (by decide +kernel)
  have h := advance (base := 3067) (i := 70) hp h 0xc41 (by decide +kernel)
  have h := advance (base := 3067) (i := 71) hp h 0xbf73b6 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section72 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 72, Sat v (unpack (saved i))) :
    ∀ i < 96, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 72) hp h 0xc43 (by decide +kernel)
  have h := advance (base := 3067) (i := 73) hp h 0xbf83b7 (by decide +kernel)
  have h := advance (base := 3067) (i := 74) hp h 0xbf83b8 (by decide +kernel)
  have h := advance (base := 3067) (i := 75) hp h 0xbf83b9 (by decide +kernel)
  have h := advance (base := 3067) (i := 76) hp h 0xbf83ba (by decide +kernel)
  have h := advance (base := 3067) (i := 77) hp h 0xbf83bb (by decide +kernel)
  have h := advance (base := 3067) (i := 78) hp h 0xbf83bc (by decide +kernel)
  have h := advance (base := 3067) (i := 79) hp h 0xbf83bd (by decide +kernel)
  have h := advance (base := 3067) (i := 80) hp h 0xc4b (by decide +kernel)
  have h := advance (base := 3067) (i := 81) hp h 0xbf83be (by decide +kernel)
  have h := advance (base := 3067) (i := 82) hp h 0xbf83bf (by decide +kernel)
  have h := advance (base := 3067) (i := 83) hp h 0xbf83c0 (by decide +kernel)
  have h := advance (base := 3067) (i := 84) hp h 0xbf93d5 (by decide +kernel)
  have h := advance (base := 3067) (i := 85) hp h 0x3d6c50 (by decide +kernel)
  have h := advance (base := 3067) (i := 86) hp h 0xbf93d7 (by decide +kernel)
  have h := advance (base := 3067) (i := 87) hp h 0xbf93d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 88) hp h 0xbf93d9 (by decide +kernel)
  have h := advance (base := 3067) (i := 89) hp h 0xbf93da (by decide +kernel)
  have h := advance (base := 3067) (i := 90) hp h 0xbf93db (by decide +kernel)
  have h := advance (base := 3067) (i := 91) hp h 0xbf93dc (by decide +kernel)
  have h := advance (base := 3067) (i := 92) hp h 0xbf93dd (by decide +kernel)
  have h := advance (base := 3067) (i := 93) hp h 0xbfa43d43c (by decide +kernel)
  have h := advance (base := 3067) (i := 94) hp h 0xc59 (by decide +kernel)
  have h := advance (base := 3067) (i := 95) hp h 0xbfa43e (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section96 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 96, Sat v (unpack (saved i))) :
    ∀ i < 120, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 96) hp h 0x43fc5b (by decide +kernel)
  have h := advance (base := 3067) (i := 97) hp h 0xbfa440 (by decide +kernel)
  have h := advance (base := 3067) (i := 98) hp h 0xbfa441 (by decide +kernel)
  have h := advance (base := 3067) (i := 99) hp h 0xbfa442 (by decide +kernel)
  have h := advance (base := 3067) (i := 100) hp h 0xc5f (by decide +kernel)
  have h := advance (base := 3067) (i := 101) hp h 0xbfa443 (by decide +kernel)
  have h := advance (base := 3067) (i := 102) hp h 0xbfa444 (by decide +kernel)
  have h := advance (base := 3067) (i := 103) hp h 0xbfa445 (by decide +kernel)
  have h := advance (base := 3067) (i := 104) hp h 0xbf7b31 (by decide +kernel)
  have h := advance (base := 3067) (i := 105) hp h 0xc64 (by decide +kernel)
  have h := advance (base := 3067) (i := 106) hp h 0xc65 (by decide +kernel)
  have h := advance (base := 3067) (i := 107) hp h 0xbf7b32 (by decide +kernel)
  have h := advance (base := 3067) (i := 108) hp h 0xbf7b33 (by decide +kernel)
  have h := advance (base := 3067) (i := 109) hp h 0xbf7b34 (by decide +kernel)
  have h := advance (base := 3067) (i := 110) hp h 0xbf7b35 (by decide +kernel)
  have h := advance (base := 3067) (i := 111) hp h 0xbf7b36 (by decide +kernel)
  have h := advance (base := 3067) (i := 112) hp h 0xbf8b37 (by decide +kernel)
  have h := advance (base := 3067) (i := 113) hp h 0xbf8b38 (by decide +kernel)
  have h := advance (base := 3067) (i := 114) hp h 0xbf8b39 (by decide +kernel)
  have h := advance (base := 3067) (i := 115) hp h 0xbf8b3a (by decide +kernel)
  have h := advance (base := 3067) (i := 116) hp h 0xbf8b3b (by decide +kernel)
  have h := advance (base := 3067) (i := 117) hp h 0xbf8b3e (by decide +kernel)
  have h := advance (base := 3067) (i := 118) hp h 0xc71 (by decide +kernel)
  have h := advance (base := 3067) (i := 119) hp h 0xbf8bfaadbba647046fb45c62c35c3ec46c31a94a95a96a9734544cb9e462465bb5c3daf8af6af38fb9d17efafa377c61c5eb8420f75c6234674f262c76746e46c8f0bf04ff479b1948650729c172aa2be1beeb6f48d1992c981aa01bfe7745475fb529 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section120 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 120, Sat v (unpack (saved i))) :
    ∀ i < 144, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 120) hp h 0xc73 (by decide +kernel)
  have h := advance (base := 3067) (i := 121) hp h 0xbf8bf9bfac74504b46c35c46c31a94a95a96a97b92bb6c3dadc472c6346745d4634669d2afaaf4af7af927fc62b84c5eb5cc619c09bf47f46c47950ebe9becbe35095084fc (by decide +kernel)
  have h := advance (base := 3067) (i := 122) hp h 0xbf8bfabaa47bc6247aadeb49c35c31a94a95a96a9734345c44fba0465bb8c3d9d17efafaaf3af6af875c27f623467b85b84c5ec619bd46c46e479aa237762c0fc4f4bf2bf4b1abe129c172beeb6f2c919948d81aa01bfec065475fb529 (by decide +kernel)
  have h := advance (base := 3067) (i := 123) hp h 0xbf8bf9bfac76b4bc35c46c31a94a95a96a97b95bb9c3dae047cc6346745d4634669d2afaaf4af7af927fc62b84c5eb5cc619bd9c047f46c47950850d509be9be3bec (by decide +kernel)
  have h := advance (base := 3067) (i := 124) hp h 0xbf8bf9bfa481ae2b4ec63c35c46c31a94a95a9745145d463467bbbc3d9d2af4af7afa27fb84c5eb5cc629bd9bf46c47fc7750d50abe9be3bec (by decide +kernel)
  have h := advance (base := 3067) (i := 125) hp h 0xc78 (by decide +kernel)
  have h := advance (base := 3067) (i := 126) hp h 0xbfab83 (by decide +kernel)
  have h := advance (base := 3067) (i := 127) hp h 0xbf9b5b (by decide +kernel)
  have h := advance (base := 3067) (i := 128) hp h 0xbfab84 (by decide +kernel)
  have h := advance (base := 3067) (i := 129) hp h 0xbfab85 (by decide +kernel)
  have h := advance (base := 3067) (i := 130) hp h 0xbf9b5c (by decide +kernel)
  have h := advance (base := 3067) (i := 131) hp h 0xbf9b5d (by decide +kernel)
  have h := advance (base := 3067) (i := 132) hp h 0xbfab86 (by decide +kernel)
  have h := advance (base := 3067) (i := 133) hp h 0xbfe (by decide +kernel)
  have h := advance (base := 3067) (i := 134) hp h 0xbfa648 (by decide +kernel)
  have h := advance (base := 3067) (i := 135) hp h 0xbf968c (by decide +kernel)
  have h := advance (base := 3067) (i := 136) hp h 0xbf971f (by decide +kernel)
  have h := advance (base := 3067) (i := 137) hp h 0xbf9779 (by decide +kernel)
  have h := advance (base := 3067) (i := 138) hp h 0xc08 (by decide +kernel)
  have h := advance (base := 3067) (i := 139) hp h 0xc0a (by decide +kernel)
  have h := advance (base := 3067) (i := 140) hp h 0xbf988a (by decide +kernel)
  have h := advance (base := 3067) (i := 141) hp h 0xc14 (by decide +kernel)
  have h := advance (base := 3067) (i := 142) hp h 0xc23 (by decide +kernel)
  have h := advance (base := 3067) (i := 143) hp h 0xc34 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section144 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 144, Sat v (unpack (saved i))) :
    ∀ i < 168, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 144) hp h 0xc3d (by decide +kernel)
  have h := advance (base := 3067) (i := 145) hp h 0xc69 (by decide +kernel)
  have h := advance (base := 3067) (i := 146) hp h 0xc6a (by decide +kernel)
  have h := advance (base := 3067) (i := 147) hp h 0xc70 (by decide +kernel)
  have h := advance (base := 3067) (i := 148) hp h 0xbf8b3c (by decide +kernel)
  have h := advance (base := 3067) (i := 149) hp h 0xbf8b3d (by decide +kernel)
  have h := advance (base := 3067) (i := 150) hp h 0xc72 (by decide +kernel)
  have h := advance (base := 3067) (i := 151) hp h 0xbf8b40 (by decide +kernel)
  have h := advance (base := 3067) (i := 152) hp h 0xc76 (by decide +kernel)
  have h := advance (base := 3067) (i := 153) hp h 0xc77 (by decide +kernel)
  have h := advance (base := 3067) (i := 154) hp h 0xc7c (by decide +kernel)
  have h := advance (base := 3067) (i := 155) hp h 0xc05 (by decide +kernel)
  have h := advance (base := 3067) (i := 156) hp h 0xc84 (by decide +kernel)
  have h := advance (base := 3067) (i := 157) hp h 0xbfa729 (by decide +kernel)
  have h := advance (base := 3067) (i := 158) hp h 0xc86 (by decide +kernel)
  have h := advance (base := 3067) (i := 159) hp h 0xbff (by decide +kernel)
  have h := advance (base := 3067) (i := 160) hp h 0xc9b (by decide +kernel)
  have h := advance (base := 3067) (i := 161) hp h 0xc9c (by decide +kernel)
  have h := advance (base := 3067) (i := 162) hp h 0xc16 (by decide +kernel)
  have h := advance (base := 3067) (i := 163) hp h 0xc8b (by decide +kernel)
  have h := advance (base := 3067) (i := 164) hp h 0xbf96d0 (by decide +kernel)
  have h := advance (base := 3067) (i := 165) hp h 0xbf96d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 166) hp h 0xc66 (by decide +kernel)
  have h := advance (base := 3067) (i := 167) hp h 0xc68 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section168 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 168, Sat v (unpack (saved i))) :
    ∀ i < 192, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 168) hp h 0xc6d (by decide +kernel)
  have h := advance (base := 3067) (i := 169) hp h 0xc8f (by decide +kernel)
  have h := advance (base := 3067) (i := 170) hp h 0xc90 (by decide +kernel)
  have h := advance (base := 3067) (i := 171) hp h 0xc93 (by decide +kernel)
  have h := advance (base := 3067) (i := 172) hp h 0xc75 (by decide +kernel)
  have h := advance (base := 3067) (i := 173) hp h 0xc89 (by decide +kernel)
  have h := advance (base := 3067) (i := 174) hp h 0xc9e (by decide +kernel)
  have h := advance (base := 3067) (i := 175) hp h 0xc97 (by decide +kernel)
  have h := advance (base := 3067) (i := 176) hp h 0xc9a (by decide +kernel)
  have h := advance (base := 3067) (i := 177) hp h 0xc09 (by decide +kernel)
  have h := advance (base := 3067) (i := 178) hp h 0xc9f (by decide +kernel)
  have h := advance (base := 3067) (i := 179) hp h 0xbf780f (by decide +kernel)
  have h := advance (base := 3067) (i := 180) hp h 0xbf8810 (by decide +kernel)
  have h := advance (base := 3067) (i := 181) hp h 0xbf8811 (by decide +kernel)
  have h := advance (base := 3067) (i := 182) hp h 0xbf981c (by decide +kernel)
  have h := advance (base := 3067) (i := 183) hp h 0xbf981d (by decide +kernel)
  have h := advance (base := 3067) (i := 184) hp h 0xbf981e (by decide +kernel)
  have h := advance (base := 3067) (i := 185) hp h 0xbf981f (by decide +kernel)
  have h := advance (base := 3067) (i := 186) hp h 0xbfa841 (by decide +kernel)
  have h := advance (base := 3067) (i := 187) hp h 0xca3 (by decide +kernel)
  have h := advance (base := 3067) (i := 188) hp h 0xc8d (by decide +kernel)
  have h := advance (base := 3067) (i := 189) hp h 0xca4 (by decide +kernel)
  have h := advance (base := 3067) (i := 190) hp h 0xca6 (by decide +kernel)
  have h := advance (base := 3067) (i := 191) hp h 0xca7 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section192 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 192, Sat v (unpack (saved i))) :
    ∀ i < 216, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 192) hp h 0xc74 (by decide +kernel)
  have h := advance (base := 3067) (i := 193) hp h 0xc79 (by decide +kernel)
  have h := advance (base := 3067) (i := 194) hp h 0xc96 (by decide +kernel)
  have h := advance (base := 3067) (i := 195) hp h 0xbf8885 (by decide +kernel)
  have h := advance (base := 3067) (i := 196) hp h 0xcaa (by decide +kernel)
  have h := advance (base := 3067) (i := 197) hp h 0xbf791a (by decide +kernel)
  have h := advance (base := 3067) (i := 198) hp h 0xbf891b (by decide +kernel)
  have h := advance (base := 3067) (i := 199) hp h 0xbf891c (by decide +kernel)
  have h := advance (base := 3067) (i := 200) hp h 0xbf9929 (by decide +kernel)
  have h := advance (base := 3067) (i := 201) hp h 0xbf992a (by decide +kernel)
  have h := advance (base := 3067) (i := 202) hp h 0xbf992b (by decide +kernel)
  have h := advance (base := 3067) (i := 203) hp h 0xbf992c (by decide +kernel)
  have h := advance (base := 3067) (i := 204) hp h 0xbfa94c (by decide +kernel)
  have h := advance (base := 3067) (i := 205) hp h 0xbfa94d (by decide +kernel)
  have h := advance (base := 3067) (i := 206) hp h 0xcb8 (by decide +kernel)
  have h := advance (base := 3067) (i := 207) hp h 0xbf8b3f (by decide +kernel)
  have h := advance (base := 3067) (i := 208) hp h 0xc8a (by decide +kernel)
  have h := advance (base := 3067) (i := 209) hp h 0xc24 (by decide +kernel)
  have h := advance (base := 3067) (i := 210) hp h 0xc8c (by decide +kernel)
  have h := advance (base := 3067) (i := 211) hp h 0xbf89f5 (by decide +kernel)
  have h := advance (base := 3067) (i := 212) hp h 0xbf89f6 (by decide +kernel)
  have h := advance (base := 3067) (i := 213) hp h 0xbf9a03 (by decide +kernel)
  have h := advance (base := 3067) (i := 214) hp h 0xbf9a04 (by decide +kernel)
  have h := advance (base := 3067) (i := 215) hp h 0xbf9a05 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section216 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 216, Sat v (unpack (saved i))) :
    ∀ i < 240, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 216) hp h 0xbf9a06 (by decide +kernel)
  have h := advance (base := 3067) (i := 217) hp h 0xbfaa35 (by decide +kernel)
  have h := advance (base := 3067) (i := 218) hp h 0xbfaa36 (by decide +kernel)
  have h := advance (base := 3067) (i := 219) hp h 0xbfab82 (by decide +kernel)
  have h := advance (base := 3067) (i := 220) hp h 0xbf7a90 (by decide +kernel)
  have h := advance (base := 3067) (i := 221) hp h 0xbf7a91 (by decide +kernel)
  have h := advance (base := 3067) (i := 222) hp h 0xbf7a92 (by decide +kernel)
  have h := advance (base := 3067) (i := 223) hp h 0xbf8a93 (by decide +kernel)
  have h := advance (base := 3067) (i := 224) hp h 0xbf8a94 (by decide +kernel)
  have h := advance (base := 3067) (i := 225) hp h 0xbf8a95 (by decide +kernel)
  have h := advance (base := 3067) (i := 226) hp h 0xbf8a96 (by decide +kernel)
  have h := advance (base := 3067) (i := 227) hp h 0xbf8a97 (by decide +kernel)
  have h := advance (base := 3067) (i := 228) hp h 0xcae (by decide +kernel)
  have h := advance (base := 3067) (i := 229) hp h 0xbf9aa4 (by decide +kernel)
  have h := advance (base := 3067) (i := 230) hp h 0xbf9aa5 (by decide +kernel)
  have h := advance (base := 3067) (i := 231) hp h 0xbf9aa6 (by decide +kernel)
  have h := advance (base := 3067) (i := 232) hp h 0xc37 (by decide +kernel)
  have h := advance (base := 3067) (i := 233) hp h 0xce4 (by decide +kernel)
  have h := advance (base := 3067) (i := 234) hp h 0xc8e (by decide +kernel)
  have h := advance (base := 3067) (i := 235) hp h 0xcce (by decide +kernel)
  have h := advance (base := 3067) (i := 236) hp h 0xca8 (by decide +kernel)
  have h := advance (base := 3067) (i := 237) hp h 0xc67 (by decide +kernel)
  have h := advance (base := 3067) (i := 238) hp h 0xcb7 (by decide +kernel)
  have h := advance (base := 3067) (i := 239) hp h 0xcca (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section240 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 240, Sat v (unpack (saved i))) :
    ∀ i < 264, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 240) hp h 0xcb9 (by decide +kernel)
  have h := advance (base := 3067) (i := 241) hp h 0xca5 (by decide +kernel)
  have h := advance (base := 3067) (i := 242) hp h 0xcbb (by decide +kernel)
  have h := advance (base := 3067) (i := 243) hp h 0xcbc (by decide +kernel)
  have h := advance (base := 3067) (i := 244) hp h 0x63388871e5446e45d951a (by decide +kernel)
  have h := advance (base := 3067) (i := 245) hp h 0x5446323cd3e572088b5d86e3519 (by decide +kernel)
  have h := advance (base := 3067) (i := 246) hp h 0x51c5207010d68d03d4968 (by decide +kernel)
  have h := advance (base := 3067) (i := 247) hp h 0xc40ca22d64f852bc062aec91c4d606720afc129b43419c1f7baad9abeb72310324512ca9c87b1d20553629dc365f2621754164ccd8097d861b3513a5 (by decide +kernel)
  have h := advance (base := 3067) (i := 248) hp h 0xccc74b5b1c325295b45f826d (by decide +kernel)
  have h := advance (base := 3067) (i := 249) hp h 0x369aecafdbd8 (by decide +kernel)
  have h := advance (base := 3067) (i := 250) hp h 0x5ec74c52dce511e820c11 (by decide +kernel)
  have h := advance (base := 3067) (i := 251) hp h 0xc508203df92db60aa7b63c3baecc113dec1fc98bf2c8715ab6821251d53661e5d06213657f03888ff711 (by decide +kernel)
  have h := advance (base := 3067) (i := 252) hp h 0xc880a374cc065f926e8886e352a3d2519c579cfce7491bb4bb7bf241d90abc07864098997803f71da7232122035d0701 (by decide +kernel)
  have h := advance (base := 3067) (i := 253) hp h 0x52b0f2c2286026f74c5ef5f2613148ce09c69ba9df54461eba115acf86e45c25215230d8970969c57c7a3d297d6330e0182 (by decide +kernel)
  have h := advance (base := 3067) (i := 254) hp h 0xc7ace7cb2c50ce04fabdd9cb9d19cf28a544ce5bf0cbec54c62c57a789803c34873d2ad9a9d6336b68cf1831440957010e21350b352352f2145c20486f27a91eb (by decide +kernel)
  have h := advance (base := 3067) (i := 255) hp h 0x3d2c6ca54ce06336b68cf996c3b3c9c0d14457d70174cbac1287e651cbba52e5f72a630858009904b7af (by decide +kernel)
  have h := advance (base := 3067) (i := 256) hp h 0xbb4c22c6c86026f99a5b2c9144f950be8c3b5c26e4cfb3ed409a6b99ec38a13c261da10f5f82120ce52e5d07340a70ba1ec90a2539df46d031bac00ebba6631bc12e (by decide +kernel)
  have h := advance (base := 3067) (i := 257) hp h 0xbb4c22c9199a5b244fcfc544c1114818f0ce61203c53b6507fd1ac9df46d031bac00ebba6631bc (by decide +kernel)
  have h := advance (base := 3067) (i := 258) hp h 0x518bf4b30beabb2c22c5ac3bb87b90ce0b47babcf7ce526f86026ecfa491969bb4bb7bf2950bc0cf9cfd5195216d96dc0d89c69df15a61e7fd53b (by decide +kernel)
  have h := advance (base := 3067) (i := 259) hp h 0x51951b52151dc22c3b700c98ce092dce599a8602013eb6dc6d98f73c79df9bace79690d873d15abc34604757e7bac286bba2fe7ffa6b53b3ed61214cc383f4a133f8c26b946e34248962cc (by decide +kernel)
  have h := advance (base := 3067) (i := 260) hp h 0x6f51e820567b07606555612c (by decide +kernel)
  have h := advance (base := 3067) (i := 261) hp h 0xcecbb7496bb8c22a54850bb3cfe3f8ce0c383c72739a0476478bab9dfbacaa1bc5bba4107ff90c53b61214c12852ed005ef5f72fe9f32862b5363889aeb3d4 (by decide +kernel)
  have h := advance (base := 3067) (i := 262) hp h 0x12886026f14c5c2c386e43f4a131da9a52128df5d0701 (by decide +kernel)
  have h := advance (base := 3067) (i := 263) hp h 0xa13c265f87863f4 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section264 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 264, Sat v (unpack (saved i))) :
    ∀ i < 288, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 264) hp h 0xc0652b7867a974cc6c4ab8895ef5f741f2fccfe2869f33d4363aeb (by decide +kernel)
  have h := advance (base := 3067) (i := 265) hp h 0x69999a26f86074ca54bb5aecc22c3b69c3eb5c2ce09d36e4d01b94506bcdb757f389953aa2b612d0252e7a92fcd045f89f72b5471aa148c (by decide +kernel)
  have h := advance (base := 3067) (i := 266) hp h 0xaecca2c3bc39d05c87ce2ce5536bc3c51a0782092d621a13c2dc85c11c9dc1f157a1e28152b15a54854cc4c5ef61c19f64ab5574f0fe1aa45e33d9e6a42c6035838d1e2b8f4757685c5bac6d7b6586f8809de382 (by decide +kernel)
  have h := advance (base := 3067) (i := 267) hp h 0xb90c5ab87cfebd1be1b7b512cbecffd06ce7cd19cb26e (by decide +kernel)
  have h := advance (base := 3067) (i := 268) hp h 0x26f999860c0674c5c249210a1096e45ef52a54489788766e88878ab4f3d2baf3e77ac2fa2858f22121da78077e63d3fd10c852bba7b342b8c343206f89d06511765a1b7 (by decide +kernel)
  have h := advance (base := 3067) (i := 269) hp h 0x86f86c75b365383 (by decide +kernel)
  have h := advance (base := 3067) (i := 270) hp h 0xc0652bbd5c22bebbc7b6ecd7ce0518beabb2c91d08ce1ce2ce5bbd96faf577a4585e3c2d9fe2815efc2fb9b4fd510b4cb65d096d75c58a31e2448c1fb8f7209345d832d23b36525e58c0175b502c (by decide +kernel)
  have h := advance (base := 3067) (i := 271) hp h 0x86026ece566888b66e26bccf866c5ac39 (by decide +kernel)
  have h := advance (base := 3067) (i := 272) hp h 0xc01ca9c87ce1ce2ce3ce5519536c85c91c00bc3a5ba07a0b2bd2bbce0bf6b87b8b6f4a21bbdb4c1e84584482128f2b8f5d0a1170232d33535236534dba161e95385515c1b755406507e21656c56067f (by decide +kernel)
  have h := advance (base := 3067) (i := 273) hp h 0x8ddc229a9b7aa663e73d28cf (by decide +kernel)
  have h := advance (base := 3067) (i := 274) hp h 0x52e52b531c5ac3bc22d07bebbc7b6ea807aac8578713bbd54f9beabb2d0ba27cd75c20a7d0c999821d0d5447015d02121c61e89baa56ba1452a5c485c57a9d3d2183633 (by decide +kernel)
  have h := advance (base := 3067) (i := 275) hp h 0xc5ac3bc22d07bebbc7b6ece0bd5b414f9beabb2cd7a3b44bd0ed0ac855f8787d0b26b9fba275c29c6bacbba452485a9d2b22faa666f4d0c9993e73d2d0d70170c2121e87a40480956b6 (by decide +kernel)
  have h := advance (base := 3067) (i := 276) hp h 0x61e61215a1490d80a88b12f8970 (by decide +kernel)
  have h := advance (base := 3067) (i := 277) hp h 0x26f999860c2226e6e26d92a69b59ba9c6ba19f3bf6d07bc7d1053a5367f17bf9d73d23e7 (by decide +kernel)
  have h := advance (base := 3067) (i := 278) hp h 0xc5ac3bc22ce0d07bebbd5518beab30bb2cd7c91ba0d0f51d521519c98d11c87ce2ce553696f4a79310d84be15ab4c61e448365b8f32d934 (by decide +kernel)
  have h := advance (base := 3067) (i := 279) hp h 0x1e2c1f92d720b885d8bf1c18cc393bb9c (by decide +kernel)
  have h := advance (base := 3067) (i := 280) hp h 0x51d00151b519c5ac3bc51c98c4592d931b88b8bbf1b43b28b7944b3a6b9c719ab7a1b93b565c33c260c767b6e38d288bcccc2dc8528152b6d95ef8610fe33a9e6399 (by decide +kernel)
  have h := advance (base := 3067) (i := 281) hp h 0x9e690ecbe82fced0ba4a193ba1b457c1110f0c78f282754477a7202c005ec88c1f2850761ce66756155c (by decide +kernel)
  have h := advance (base := 3067) (i := 282) hp h 0xcedbe7ca9c87cccce1ce5536b99c5ca3f456b8d512af2c5162186f99d7f7ab693b830c185d8720c1f2125d0702d159e739928087933a869b79b8ba0b9d7c8552b5ef398770882b2cba039f3ad76c87c87e3333803deb63b66ba8386358 (by decide +kernel)
  have h := advance (base := 3067) (i := 283) hp h 0xb9aa3f456ca9ce2ce5b9fc514a699dab6d135c56d7d16b9cbf1b7e4b292da07820c1fc2dc85c1121228152b5d05ef7040fe33f87939d (by decide +kernel)
  have h := advance (base := 3067) (i := 284) hp h 0x86f87c325c5a75d37acccc39b063867521c58698a5358cf6d12bf5ba8b6338087e (by decide +kernel)
  have h := advance (base := 3067) (i := 285) hp h 0xc01c87cccce1ce3ce5c5ac3bd12c00536bbdbc6c51c50bf5ce099dab6c36c48621b4fd14d17cc344b9b67db8e95d83c2b419c361c5d07203deb87354c1fb66a077f0c8552b5ef768d186d75c55ca1e2a44a3ea3c45049cbb74764c9a863587f91f7386221711 (by decide +kernel)
  have h := advance (base := 3067) (i := 286) hp h 0xcdc44b1a9ca98ce99ec3b3c2118860c389b69a5a2d6d98df8dd0a7b79b973fc3edbd38e19ae4353ff426952b952513f81ec3eba68 (by decide +kernel)
  have h := advance (base := 3067) (i := 287) hp h 0x273271c3bd19d12c38c3674c99a26f9995b2860bf5ce75f20ffc251cf5ff52e52b2127947835d028070102e00b64ad1ab9a456953b9f0ce40d5e03ed3e7bd3bd0b9cb974063fa9ae9a920c8db253b70ba5b90bb4 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section288 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 288, Sat v (unpack (saved i))) :
    ∀ i < 312, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 288) hp h 0x9e7a1b10f1da90e0ba2125d0 (by decide +kernel)
  have h := advance (base := 3067) (i := 289) hp h 0xad2456b9cc5ac45b99b9fbd3bf1d194c13edb91b883eba0e3fc40dab2a133c7c7bb977c89a1894783ba8969bd053686066f6e41094b86675c27a92fc5212860d861e15a (by decide +kernel)
  have h := advance (base := 3067) (i := 290) hp h 0xc85c53c3bd12d19d0b26ebf574c99a5b25c29cb6e4ce7d1b99ec38d1cd1dcc344b9b68e95d8cef75502e5ef5d0722b9200b52e7019df64a0a720390a90c1a9bb73f83fc118ba83eb3eda2d358a68bd333d1ec9ae2514359523ff (by decide +kernel)
  have h := advance (base := 3067) (i := 291) hp h 0xd12d19c3bbf574c86099a26f5c26e4d1e0a35f97805f25ef8941da9b89b6723212b9f5d040d7013ed203bd390eb9c9e7 (by decide +kernel)
  have h := advance (base := 3067) (i := 292) hp h 0xc067885fc77e117786cedc222b06e8271a1bcbeb9951266eb76c51c38c47b739e782f854a5abb7ce5bb490e10c74cb9052a5efbc71b755406507606f67b8c52057b31e83fd6f43cf2faae6285 (by decide +kernel)
  have h := advance (base := 3067) (i := 293) hp h 0xc22d12271cbece0be79e7af2854a5a80390ece753b61214c12852ed205f89f72b2ba5bb4b90bc72fa12a6f45541e806520507667b (by decide +kernel)
  have h := advance (base := 3067) (i := 294) hp h 0xcbec22d12d19ce0bf574c86026f5c226e6e49cbce7d1fc49a1aab64054024572719a03c789da9dba8bb73f7899d21b9c409bd3bf14c1b919dfbb6a548507fd53b61214c12852e5ef90ad003002fe286ae83d28882b79f7aa347348f (by decide +kernel)
  have h := advance (base := 3067) (i := 295) hp h 0xbb4bd5ce7b87ad991328a972a5f21c6f270e1eb5d0214 (by decide +kernel)
  have h := advance (base := 3067) (i := 296) hp h 0xc0652bc2274c86026fbbdb6bce05ef5c2c2526e109b439b56e46ebd128928878aabf177e784b4f2829eed23cd77a42f6285ae6ae53cfc573fdbc68524131b443211789d (by decide +kernel)
  have h := advance (base := 3067) (i := 297) hp h 0x2f6c2227a2b2acba9d2d12f8bc6465487ac9 (by decide +kernel)
  have h := advance (base := 3067) (i := 298) hp h 0x52c5fd5f8c22c85999a2d26bccf26e9ba9cad258f87eba568b17a42f353ab97452048612bd04850741493e7a9d67b0a83cf7015196f9ae65d01f2215 (by decide +kernel)
  have h := advance (base := 3067) (i := 299) hp h 0xcd7c85c22d12c3bd19cb326e9995449ca7eb53a612d2652f53152e1357a6153a56acbb97bd0a883e713f4301a0646 (by decide +kernel)
  have h := advance (base := 3067) (i := 300) hp h 0xc22d12c5ac3bd19ce086026f5c226ed22bbda78c7dc54be73c3ba5d24d27bb4bd5ce7b87ad928a9cf972a5f9d36f2c571eb41c237214941abd5d85d00c970e16821c53a91361280914e (by decide +kernel)
  have h := advance (base := 3067) (i := 301) hp h 0xc7acd7ce7c50759ce0cecbd59cb9cfc4074bb87c7dc54c57d28be73c3521ba59ee41c972808abd0db53d150612 (by decide +kernel)
  have h := advance (base := 3067) (i := 302) hp h 0xc7dcbece1cd2cb3c22d28d12860be798099926e5445195255235210e273b6ded299ca49096b7eb73fb9753a97698f6123e70eb153430acb6461a0 (by decide +kernel)
  have h := advance (base := 3067) (i := 303) hp h 0xbbdd19c3bc329b627fb9c4579cb96ea5a9e7ce70d86f380315a53b7e461261c28514c9bcab6ba5408bb43e7b908babc72fa (by decide +kernel)
  have h := advance (base := 3067) (i := 304) hp h 0xc3bc22ce0d2851952151dd1926f99999a86026e6d96dc9b8d12bf5b9fd2a9cbce7d2bbd3bf14c18283edb913eb54440d9df9693c77240d8ba8c0dbb76337fd3d253bae861228614c306c388c2a131d8894 (by decide +kernel)
  have h := advance (base := 3067) (i := 305) hp h 0xc870f2537c22bb3491a54c3299a860ce05957c07bfbec61a3ed3ebb593d2bbdc4d3c77e8ae8966b9fba840dbb77837c8271a139df82c7fd05c62701d65f90e1bf0d55205d27002051e85c66d92872863003065a98c2025 (by decide +kernel)
  have h := advance (base := 3067) (i := 306) hp h 0xc22ca2c3961a144543d2d613616ce3ce533dbc692da07820351c1fc2dc88c11b9f28133f39d352a44958cf60ce7645201ce5c36d9 (by decide +kernel)
  have h := advance (base := 3067) (i := 307) hp h 0xbd3b7ec22bf5a54bb64c142dce0d2e5397db15aa40c11128cf682052a0f4ce560926f99a3002fe5f93ed286ae83d27779f72b747348faa3 (by decide +kernel)
  have h := advance (base := 3067) (i := 308) hp h 0x539537542c2215a17cce010fa13c387c64093c93d2bac5bdbba1c165f00f036 (by decide +kernel)
  have h := advance (base := 3067) (i := 309) hp h 0xbf4bb2b3074c69926f99a860c3bc22bb752a9505f9d306131437bf5433d24093ed63ca6b82ca13ab210f14b0ce7fd5209df6dc0875c60401ec747265 (by decide +kernel)
  have h := advance (base := 3067) (i := 310) hp h 0x506bcdb75bdabf34fbc87ca24aac22c6c4477cdc7ad2cc326998606127bf59544e9a5aecbba61a69cb5545e41f9d37e7ba14128ff7c9ab227382d9df05c7ff01d65f1c1cf25d17002051e85c66d92862fe3065a98c2025 (by decide +kernel)
  have h := advance (base := 3067) (i := 311) hp h 0xc2274cc3299a860613a54bb5aecce075a61a3eb7bf5957c01439d33c7b555434757e7bacbbad32b00b94494bb83f8babc3882dbc59a027305c4109df6613d490c7ff1c17e801dcf25d27002051e85c66d92862872fe3088c20255a9 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section312 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 312, Sat v (unpack (saved i))) :
    ∀ i < 336, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 312) hp h 0xb94478bb8aa14272b53d4778 (by decide +kernel)
  have h := advance (base := 3067) (i := 313) hp h 0xaa1ae92b550b505bc240b3d4778 (by decide +kernel)
  have h := advance (base := 3067) (i := 314) hp h 0x74c26f99ad2cbb4a54bb5c22bc0492c3b52ace0d2f5f9d31bd13eb3c7d3353961254215a0f480e12810f6092fe286a13c387c64093c9bacbba3fb78b2cb363aebd34d353d248c7774719f7 (by decide +kernel)
  have h := advance (base := 3067) (i := 315) hp h 0xbb7b63c3ba07820a3c950c2dc88c11cf60ce28175a5209d35c36d987b76b380 (by decide +kernel)
  have h := advance (base := 3067) (i := 316) hp h 0xbc0d2cbbdd36c3baec492c87ce2ce5820a076d2c11c2dc85c0415a281539056616803d2f38dd37b94bf4bc3b7b33d351a4211ecf652d7555fc04a3582d0476305bac7b4bba (by decide +kernel)
  have h := advance (base := 3067) (i := 317) hp h 0xce7cd19cb26e (by decide +kernel)
  have h := advance (base := 3067) (i := 318) hp h 0x8757fdc879e7cec3f8a1599ab9c983c3b3ebc269b6a680896d98013ff4359ae1540e152403d5c672c1ec251 (by decide +kernel)
  have h := advance (base := 3067) (i := 319) hp h 0x1181a964a08d064 (by decide +kernel)
  have h := advance (base := 3067) (i := 320) hp h 0xd2cd3ba2d33d9ae4353ff9520ce2515201ec5c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 321) hp h 0x26b5710f1d2c77577f10f9a2d0ba1a575755b4314b6d9358501803b97d3a9e3087d3cb9c8474060629ae54f1541ac (by decide +kernel)
  have h := advance (base := 3067) (i := 322) hp h 0xc25a07d2cc229a2c3bce5ce099a69974c3c752a3eb5f95ffa6810f79415a53961314b803d3d9b6280b9c9e7 (by decide +kernel)
  have h := advance (base := 3067) (i := 323) hp h 0x1aec94c5a1bab8a65c6594adb094c785749ca3e952cf60ce75a5208725c36d9 (by decide +kernel)
  have h := advance (base := 3067) (i := 324) hp h 0xa68c95c22d2cca2bc7c3b512b96ce046abb73c7b43a863eb50163799ab8bc11ca9ce5931a076d4c1fc2dc88c04212281d3f54f06284549c4c765c1ba0e913c5265325c35ce5ec6d970a75a872358386 (by decide +kernel)
  have h := advance (base := 3067) (i := 325) hp h 0x8bd2fe3ebc95c94c5ac3b2e8aac827b96b8a2d7ca9cccce5cb2aed4ada5ea0792fc2dc1f2812121ba0e913c5265325c65ce5ec6d970a75a872358386 (by decide +kernel)
  have h := advance (base := 3067) (i := 326) hp h 0xb944f9d39bbdd2cc5ac3bc224cdaed8514f7b87ce0d3855398cbf2ba5501b73512b979a5ba8a8698e499ac53c7813bc6405543c4863cb4fd40a6c3c88339a2c38a1565cd41b663dece526f69974c86052a5f910f15a7e453961314b803d3e55084f9c43ce0836d99ae1540e75265c603d1ec72c251b9c8479e7062087 (by decide +kernel)
  have h := advance (base := 3067) (i := 327) hp h 0xce524e6998606135716d95c61ec251253b9cb9aba5bb4b90bc7b708b87cb5799a909005d82c82f3fa408b973e7a66 (by decide +kernel)
  have h := advance (base := 3067) (i := 328) hp h 0xc88897c26c2b6aa2bda0b574b8b579a2b09033a056399803 (by decide +kernel)
  have h := advance (base := 3067) (i := 329) hp h 0x8037fb399391383b97b65 (by decide +kernel)
  have h := advance (base := 3067) (i := 330) hp h 0x756c22c5a31cd43c519993de99dc873c23dfab661444b49237cb9c769a1b93bd445c36d987f870d450fd0561ce07cc1f68d (by decide +kernel)
  have h := advance (base := 3067) (i := 331) hp h 0xc0dd2cc22c3b44ea3c95054315a45811e0ce5397e452d7345205ec75a7e2d469b62802812859bcb9cc2dba59e7bb4803304b9005660cbc70907b62fa5796b101201d59561314cce5ab66aaa1b574c26 (by decide +kernel)
  have h := advance (base := 3067) (i := 332) hp h 0xc5163699d543545ab6cb1830b9c (by decide +kernel)
  have h := advance (base := 3067) (i := 333) hp h 0xc7d4e8b9cc2cc22c5ad39c4944b26ece0c48b433c2501b889a5b97a07a17ce5c3899a9a09a28d67c6c4293f8dd703612c1b3f725172dbb7d42b8c9d92205d10b652053a (by decide +kernel)
  have h := advance (base := 3067) (i := 334) hp h 0xbf2ba5bd8b73c2226f74cbc6c6c9a5ce052aabba208dd3c39f75f9d49205701c54789a5a1e851c8965c66e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 335) hp h 0x512b05a68b66d2c44ec22cbeb9fd47458c11128a9dd48ce526f74c52a5f960710fd49a1dbc13f7a1bab64029a278dd4abb4b90bc78b82fa27a2b27d1acc10861389e5396e30f45c628551c8f20b4 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section336 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 336, Sat v (unpack (saved i))) :
    ∀ i < 360, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 336) hp h 0xab64093d27bf77714c2b21282fa607 (by decide +kernel)
  have h := advance (base := 3067) (i := 337) hp h 0x10f1282c66072fa (by decide +kernel)
  have h := advance (base := 3067) (i := 338) hp h 0xc40ce53e1a08c22b8899a74c860c4a3e052ab9c5f9500d4c3f399dd4d15a0ce5395206137bf14b3d28033e7a668b82fa5c629b6dc (by decide +kernel)
  have h := advance (base := 3067) (i := 339) hp h 0x2fa28529475737c365769383290 (by decide +kernel)
  have h := advance (base := 3067) (i := 340) hp h 0x75736532d383a11870c886d95c3 (by decide +kernel)
  have h := advance (base := 3067) (i := 341) hp h 0x15a0ce11e9995397e452052dca9c875ce5ec75a04dd4fd502819c6c2d88b70c2121e867606a (by decide +kernel)
  have h := advance (base := 3067) (i := 342) hp h 0xb68bc0bd385c979bbdd42c22c5ac3bd2cd39c42bb2bea557bb7c39c91a3c950458c21a9db53449b8fd38b90b91bc750025c65ed4e999b65ca9d510d8c1163654319232d36500a0265ab70751c5dd5e40c025e23b (by decide +kernel)
  have h := advance (base := 3067) (i := 343) hp h 0xb054c1bd1d39c22bbdd4236d4a0ce049fb47bb744eb9fa5bd52d4b (by decide +kernel)
  have h := advance (base := 3067) (i := 344) hp h 0xc22d53d3926f99a74cd2cce0d36a54bb4c4252ab8db73ba5bf25f94a09a59f7bc67cdabb14c1286098bd7898966e35c651c7018dd (by decide +kernel)
  have h := advance (base := 3067) (i := 345) hp h 0xc49c22bbdd42d39c3226fd2c2c7457ab6402bb752a3f7a9d9a25f978dd54b90bc7bed2fa27a2b27d17776135390f4286285ae98f23d270740951cbc15c6acc6e389e (by decide +kernel)
  have h := advance (base := 3067) (i := 346) hp h 0x128d42d2cd53d3926fbb752a5f960960710f8bd2fed552c73f72c62fabc7b90d36bb4501b73b979a5a177cdc387c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 347) hp h 0xc22999d2cd39d56a542f2a56b93b90b91b97451ce8beba6645044b3e7a5ab9cbf1b30bb2ba13d2a5c5bd7bf03561300d54265417c1b6 (by decide +kernel)
  have h := advance (base := 3067) (i := 348) hp h 0xc2bce5c22d42c3bd2cd53d39c2c99a74cce0b47bb7a54a562f226ec423ead5744e950b90b91b97a5da62a669cb44615a0cebeb3e744b539520b9f3d2613a5bbb27d17edbf1622b9c8ff96e5d173d7005e420b25e (by decide +kernel)
  have h := advance (base := 3067) (i := 349) hp h 0xc7d4cf3e1c3bc22ce5b91be2d53b97c4a99a74cb9c3ead57bf115abb25396137bf7d13d227a3e72faa66 (by decide +kernel)
  have h := advance (base := 3067) (i := 350) hp h 0xb9094f42dc22bbdc3bd2c5ecce5bc7bebd578602fa15a0ce5395206137d1d5996e406ab682f27305d9e707f90e5d270020b20525e1e856e67655b (by decide +kernel)
  have h := advance (base := 3067) (i := 351) hp h 0x99ac3bd2cc22d42999d53d393ea52abb7b95d57c0d15a5435396137bf7d127ad589aed5abb4d36b734359a54267cd (by decide +kernel)
  have h := advance (base := 3067) (i := 352) hp h 0xc6cbd5ce7c22d42999d53c5ac3bd2cb87bb4bb5ce0b47bb7b63aaba076d282044ea3cc2dc04c11cf628115a75a7565399d30567f37fd6249df764766d373a73543a2ba546db68450388ba139dbf5b9f (by decide +kernel)
  have h := advance (base := 3067) (i := 353) hp h 0xc52c3b9cbb93b90a3bce844bc5c456b9ab9cb8dbefaac827ba0ca9cccc1111e15a0ce52d5395205ec5ce70f9037f66226d5c040568039e739928076438339fa0bb65c883ad5c387f6d9 (by decide +kernel)
  have h := advance (base := 3067) (i := 354) hp h 0xbbdc22c3bd2cd53d39d42ce052ab47bb744e950a3c600d5bce2ce5c5199dc36ab6d5c75ac48b90b91b4fb41b21bebbc744b769b9fc5ca5baabd5d500bf1b53b65bb2449b8fd51c111286366075432fa1072b2 (by decide +kernel)
  have h := advance (base := 3067) (i := 355) hp h 0xc5ad2cbbdc22c39ce0d53d39d42b47bb744e950a3cc21d5e74c74d0f15ec0efcf6752ce2ce552dc06b88b8777a79511eb6ebeba0ec5c457c11b9f82718e637b8d9fe96f19a543500bf10d883ebb233a36586c6d751a5dd5e40c025e23b (by decide +kernel)
  have h := advance (base := 3067) (i := 356) hp h 0x4a13edc42cd23d244ab8d5bd7bf996a9f4e703561374c00d54252a65317c5f91b6777a5c2b22f6 (by decide +kernel)
  have h := advance (base := 3067) (i := 357) hp h 0x99d63ac2226f74cab67c78d7abbc1052a6137015f954251c78117ca1788f1b6a5cbc680ebf6bbd8b32f65c66e3ccf2b2452a9d485 (by decide +kernel)
  have h := advance (base := 3067) (i := 358) hp h 0xcd7b90b91d5fd2cc22beb500bf1c7dce1cd2c53c52bbabb2b304e774c45252a4855f9a9d781a1fd6085c5576531b4183543d613fd3d27bf7776132b25422f617ca5c1b6 (by decide +kernel)
  have h := advance (base := 3067) (i := 359) hp h 0xd62c5ad5fd2cc22bd5491bd7b87c7dcbece1cd2c54ce0ce7be7be174c26e3c328a9cfb30bb252aad946d605c573d25f9bac77726b9c65bd03500d6587bf61361e54215b17c12b1b9a66 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section360 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 360, Sat v (unpack (saved i))) :
    ∀ i < 384, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 360) hp h 0xcd7ce7c50c22bd569b28a9cfce0b5f605c57858a5f41c12babd8351821505435370606200881659ee808 (by decide +kernel)
  have h := advance (base := 3067) (i := 361) hp h 0x27a9acc22491cbecd2cb3ca03042f640326e05a544059a568b19ca65306e8f81b46771531f27c87be20b99d7003fd5d13cf5209630d3 (by decide +kernel)
  have h := advance (base := 3067) (i := 362) hp h 0xc2261acbece1cd2ca0c54c53ce0a7861374c86026e3c37be1437c752aba5d64b4f54399dbb47e40593f56537cb1b49a9d657d37d14303fdbbaa56bbb42b8b32f63d02856d95c65200d396543742c (by decide +kernel)
  have h := advance (base := 3067) (i := 363) hp h 0xb4f31dbbdbd5b6ea9eb539c3ae58f2acbce1cd77874e41fec324de701866c6ea56864d2c8b32f651c2b25c66e389a89e42b78d432 (by decide +kernel)
  have h := advance (base := 3067) (i := 364) hp h 0xb97c22d2cd5fc3bd63ce0cbece1cd2c54ae6a7886074c26e3c386b52a9cfba55f9ce7bb4a56b908b34f9bb79bad678ce776701cbf9fb51cbac5c66e96fbd258c62cf306 (by decide +kernel)
  have h := advance (base := 3067) (i := 365) hp h 0xc57c22d2cd5fc5ad63ce1cd2ca0c53c3999974c26e059d663e752a9cf6565395f9ce71b415c781490d68bbaa664523fd2fa8b848588fa9d8f22b27076e351c5c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 366) hp h 0xd2cd5fc5ad63c22ce1cd2ca0c54c39ce074c26e0593c352aba55f9d646531b4d69c4f3c943078dd6653915cae63cfa9d776485452a56bbad25bac (by decide +kernel)
  have h := advance (base := 3067) (i := 367) hp h 0xa56bbabacd25 (by decide +kernel)
  have h := advance (base := 3067) (i := 368) hp h 0xc22ce0d6ad63d2c543549840d5fcbece1cd2c54cd6a7874c26e3c352aba55ff5f910778d9fb450d64bb4d6b452485a9d1832b213530460c (by decide +kernel)
  have h := advance (base := 3067) (i := 369) hp h 0x9b58e86d95d0519 (by decide +kernel)
  have h := advance (base := 3067) (i := 370) hp h 0xbbdcdbccfcb0c47c6e700ce16325438d2b4fd6d34aae63cf3e7ae54e44dea669767aa73f52e5215f85c277e6e4892 (by decide +kernel)
  have h := advance (base := 3067) (i := 371) hp h 0xc7dcbece1cd2cc5cb3c53d6cd0bced4e399974cccfcc2c47c6cc6ec91c4099d49394e7c78d7613701d6e54452a53951c5f97da5dd5d977678134aad672e589b4f88fae624f6e33cf5873e71eba67a664df4de4f34e4baf (by decide +kernel)
  have h := advance (base := 3067) (i := 372) hp h 0x77a88b6aa1086e30890b405051c53c5c90b92261f6 (by decide +kernel)
  have h := advance (base := 3067) (i := 373) hp h 0xb951c2262455db0c10f552a0fd5fa29b2ca (by decide +kernel)
  have h := advance (base := 3067) (i := 374) hp h 0x51cc06c1115a5c326c34bceda7bd7153c05007968dc985db2451f10aa5305fa5ec2ca76f29b1d46dc (by decide +kernel)
  have h := advance (base := 3067) (i := 375) hp h 0xae6d6fd6cbbd512c22501cecccfcc2cb0c47bdbce054399db43c36ab6c48b4f3cf9c37e435c8f29b51fead2cedb1bbe8bd0a88b793e731142141a636d70c88c85d727077095ce702c39ad952451a33abed6d76e686f2ce2ca2cc2ed29b2968ae87939d9850e35a2b0ece61a564900c023 (by decide +kernel)
  have h := advance (base := 3067) (i := 376) hp h 0x52051ac22c4750172b6d7ce099d953b43ced353be84e8709bd0b79abb958c4ec4fb593e78f599977aca9c887026e633a2ce352287867 (by decide +kernel)
  have h := advance (base := 3067) (i := 377) hp h 0xf2d745ce03aca9613 (by decide +kernel)
  have h := advance (base := 3067) (i := 378) hp h 0xb9ca3fcbeaf239979338352d8705ec75a (by decide +kernel)
  have h := advance (base := 3067) (i := 379) hp h 0xc0fbfc82551ac22501ccd6d9553b60ce0861b4c9c03488749e6863acbd76cedbe8b7941a33a33536034da4f7539b97085ecc918e62158e752d5302451255db18f1b7c980cc659932b89b8cbf3949a7d13619f59e (by decide +kernel)
  have h := advance (base := 3067) (i := 380) hp h 0x2859c4bb0b28b793a641a3542ca3535fa75452a (by decide +kernel)
  have h := advance (base := 3067) (i := 381) hp h 0x52ab73cb0d78d755fa5f954351c897a0c5c3636d77 (by decide +kernel)
  have h := advance (base := 3067) (i := 382) hp h 0xb73cb0d78d75543d7974c0a1ce5636d77 (by decide +kernel)
  have h := advance (base := 3067) (i := 383) hp h 0x26f699575571 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section384 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 384, Sat v (unpack (saved i))) :
    ∀ i < 408, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 384) hp h 0xcb0c47501cbe54399dc36043d78d7bce56aab60b65c88d7570f51c5c36d9d7a41ab79bb0be8360ced4a1383b99903870b6e9da4ac (by decide +kernel)
  have h := advance (base := 3067) (i := 385) hp h 0x613614ce52bd2bba2ba2333a33539934db9c (by decide +kernel)
  have h := advance (base := 3067) (i := 386) hp h 0x4b8c877c89993e73e540dc4db9f (by decide +kernel)
  have h := advance (base := 3067) (i := 387) hp h 0x7530f4d0bcecc475015396d9bdb99d626803d7d14dd7ea66bd0be8ced9530ce24f5201eb5c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 388) hp h 0xc0b7dc7deca9ce55129b29b4cb1cedcd0c9188ba0bb8bb8e543be89856e3889a0f636a88b591917e80e35245ce5c97081fa218 (by decide +kernel)
  have h := advance (base := 3067) (i := 389) hp h 0x501c22d6cd6f512ce0ccfcb0bbdb43543d73353348d7cc8552c26e5f0d7f9b5ad2cedb1bbe84e8bd0a88ad8c4f3e79996aa636089311d80050d7053ccc08eb9b4c91b8eb1da0f173191 (by decide +kernel)
  have h := advance (base := 3067) (i := 390) hp h 0xce2ce52bda0b2bb4beb8ba234a79b2ad6c0bcc0c4dd70419a80 (by decide +kernel)
  have h := advance (base := 3067) (i := 391) hp h 0x7d861a15b52c34bc3bb87042115cdcccfc47a5f698a23abd4199a9c4d42bad68eb40f70721478351c1eb88f5c66e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 392) hp h 0xd6fd6cc22d81bbdccfc6c9b5ce0bd8ad2b43cedc4ab1bd82999c3274c3e152abc75f9ad9a452829ee808d835397de613c4d14f4199a5 (by decide +kernel)
  have h := advance (base := 3067) (i := 393) hp h 0xabeb6ec22d6cc8714f151ce06998081a8b439ee54d84b088063 (by decide +kernel)
  have h := advance (base := 3067) (i := 394) hp h 0xb874f8abd4199a20f2a5fd6c861c4d14dccfad69575f89b50ce24f6d91eb0a75c652e520 (by decide +kernel)
  have h := advance (base := 3067) (i := 395) hp h 0x999613d6cc40c4799d7c87c9d857cb9a942b40fd86bc73e1c4ab9a456befba0 (by decide +kernel)
  have h := advance (base := 3067) (i := 396) hp h 0xd0bd81d6c512d6fceccb0c6cbdbbbd543bd8d848677da539d87c87ce2ce56142bda0bac52bb4be644a27a234a783533833535134dba0b9abef (by decide +kernel)
  have h := advance (base := 3067) (i := 397) hp h 0x9b9c6e7dab1653961433534da3fb9a953793bef72b52dba05205ec5c37696d987f8743ad76439f (by decide +kernel)
  have h := advance (base := 3067) (i := 398) hp h 0xcb0c4754363ac10553d899b5ad2ad67deced4a7b1b4becea65ac391b761a17153c (by decide +kernel)
  have h := advance (base := 3067) (i := 399) hp h 0x171c0619a26c644ac5a2c74d5fa52a (by decide +kernel)
  have h := advance (base := 3067) (i := 400) hp h 0x10a0f226fce5d8b53c614ac589a6442ca19a29b2850e11347e435c5245300505c35ee0796dc68dc985db2451d476f (by decide +kernel)
  have h := advance (base := 3067) (i := 401) hp h 0x74d52a5fa275 (by decide +kernel)
  have h := advance (base := 3067) (i := 402) hp h 0x335cb0abd543333ac564419ad8a456ced34da7b7531345ec530 (by decide +kernel)
  have h := advance (base := 3067) (i := 403) hp h 0x52a755c474f7539afd4fa34899d626b5f857c3616288b75a553c858702940665fa6d92ca6655c3b721c352052451272b0e3957985c91 (by decide +kernel)
  have h := advance (base := 3067) (i := 404) hp h 0xccdd81d88512d6cd6fc88c85cd326fceccb0c6cbbd0f2d8dce5bdb543bd8b60636b63c0f553d8eb6e4aeafcb87cea7d84be5394a76228570666651c37f6d8f5ec52d530793136a43a7dc91 (by decide +kernel)
  have h := advance (base := 3067) (i := 405) hp h 0xd90512d6cc22d6f9b5cc2cb0c47c6cce0bbd54399dbd8b43ad263aab6cedc48b1ba7b983b4fd81d88c2cc88c85cd3c2bc1055326fce5b60636d8cb6ead9a45b87afca5e754282cea9b252a9ee4bec0bcc06078084a7709593166ad651c592c915c3cacb1d6f38a367606c05053c1731c3665066 (by decide +kernel)
  have h := advance (base := 3067) (i := 406) hp h 0x532129c3b348c00a5eccfc6cce09724b0b605f84ceb43ce5110ad2a4584baac57d83511111f005abe94260161b2dd2e00f315b2772c05ef0db8602825219ee5c26e41dc2245d3701207913 (by decide +kernel)
  have h := advance (base := 3067) (i := 407) hp h 0xabea23c45115b4352b77ead95f2c2b60641ab79836097d927ba31029db1dc91ad66c009a061544cb418d4a7b604beb87cea (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section408 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 408, Sat v (unpack (saved i))) :
    ∀ i < 432, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 408) hp h 0xbc8b5f4aca5ec54c92512999bbdb9fca9ce24a7a5b4c78273dea0eabd88b70266e6e36765191e85d85d35d0212720ad2243ced226b1b (by decide +kernel)
  have h := advance (base := 3067) (i := 409) hp h 0xc45c2299dbe84e8ab8b43ad8a4584b28254e9ee80853d61b612ad975415b6c9868d93a22419835abdc4d5467ce64cad6c9d1abd948589723dfa5f1b90db2bc12bbd052152e42b5c25f840f6e4780894 (by decide +kernel)
  have h := advance (base := 3067) (i := 410) hp h 0xc924a73504c762a17113b19a5315465f8c9d05877a8270822c06a429b (by decide +kernel)
  have h := advance (base := 3067) (i := 411) hp h 0x5f8cb1cedcc326c3de77ab1ba7b2c02e028529b60135cae45f2d910f57520c1c3951d720792243c121f15c86d766a88206b10305819a546 (by decide +kernel)
  have h := advance (base := 3067) (i := 412) hp h 0x83519ac0626c15c34cae4cedcc3d91988a7b1112ca29b5f20f51030c151d5e90c82451f15c86d788235c (by decide +kernel)
  have h := advance (base := 3067) (i := 413) hp h 0x5f8ced77ab1bc88d98546c9d05808269cd9718e0e8525827b098722945c22ca6e6 (by decide +kernel)
  have h := advance (base := 3067) (i := 414) hp h 0xd6f512d6cbbdccfcc2cb0c47c6c9b599dbd8c36d91ab6c48b4fad2cedc4abe8b1bd95bc7b6e988a803e1999c87ce253661bd96ad6c91b1dd9953152b13bc8510815ca0b88b5bbae66e303251900b5d8c826517207221b2c1e13f5e3a88b8b7d8cc00b45d3226228243a0d262743b8d1a3 (by decide +kernel)
  have h := advance (base := 3067) (i := 415) hp h 0x9992bdca9ce22bb7024a7a27338351ba0a23335abd34dbefb9a (by decide +kernel)
  have h := advance (base := 3067) (i := 416) hp h 0xbc7959a5f1eb12b24f0d15df (by decide +kernel)
  have h := advance (base := 3067) (i := 417) hp h 0x51bd0b5c2d9bce5b5f3e174c701c4ab9cb99b9a45693bd9abef2035efba090e52e4a79e70a78b5271c2b (by decide +kernel)
  have h := advance (base := 3067) (i := 418) hp h 0x999a0bca94be70233534db9c39933aa2b (by decide +kernel)
  have h := advance (base := 3067) (i := 419) hp h 0x5ecd6f512d9ac22d6c753755bbdd90ce0ceccc2c47c6c8e834852b52ebdb99dbd8c85b43d0b26e6d95190a75d05d871372293ad9c8b8a622bbd9d4b4a2590ed9ece5b5f3e53e1701c4dc4a8d88dbb9fb9a40dbef3e7ba0a669d740f42b7f17ce53a612 (by decide +kernel)
  have h := advance (base := 3067) (i := 420) hp h 0xb73c22d6cd6fd9ad9fce0cc2c477dabbdd905efb435d899d74c74d7e0c36ce5abd335348720b2134d75fc1fb9ca3fb9a9e61e23995c56d786f87c75b76c344383b65b29d16 (by decide +kernel)
  have h := advance (base := 3067) (i := 421) hp h 0x4acafc9da75b (by decide +kernel)
  have h := advance (base := 3067) (i := 422) hp h 0xd6fd9ad9fd6c4c7bbdd905efc47c6c7da74c0f174d99dbd8ce5536c36b6062161c34875f9e67f7da1b6e33534d847b9c1a839933ada051dc980ca9314be948 (by decide +kernel)
  have h := advance (base := 3067) (i := 423) hp h 0x4c7d6f512d9ad9fd6cbbdccd26bd905ef5f8cc2c47c6c74c0f177ebd8ce5536a1ab60c48b4f9c3da29b99b786761bc91ced6d77d815ca7da7bb87988b6e0e819a5255465d85c8c9d7201f11f30c3243743826262 (by decide +kernel)
  have h := advance (base := 3067) (i := 424) hp h 0xc3bd6f512d9fda3ccfcc2c47c6cbbd5f84a3bd877e0f2ad4a1acedc48a7bb4fd9accdd907539b98679c353674cc916d761bce5a7d7d87d915cb60b87b8db6e98819a0e8546525c9d5d85c87201f31f10c3243826262743 (by decide +kernel)
  have h := advance (base := 3067) (i := 425) hp h 0x335abd34db9a456befba0 (by decide +kernel)
  have h := advance (base := 3067) (i := 426) hp h 0xda4d6cc22ccfc47c6c9b5ce099dbd8c36b43d6fbbdda3d90d9f5ef5f874c74d77ece2ce5c2b4a7b60606da5942242c9851db6ea5eb87afca4512a75b86f6d75c58a4a43cf3 (by decide +kernel)
  have h := advance (base := 3067) (i := 427) hp h 0x74f75bc7e4ac9da7ec16a86f6d75c551d0cc94933d351b9f45fbf5ba1 (by decide +kernel)
  have h := advance (base := 3067) (i := 428) hp h 0x75a4edcdb9b58e84e187074b5ef6d9da652b519511c855d02bb702da52c8704a2f33d351b9f45fbf5ba1 (by decide +kernel)
  have h := advance (base := 3067) (i := 429) hp h 0x4a74a9da6d6c7eeda874fda78a4a4335133d42db7bb7ebea (by decide +kernel)
  have h := advance (base := 3067) (i := 430) hp h 0x3e0da6511d6c99ab72b70c479b5ca9c87ce2ce3a604b2afc99d5364a6c36621167da94b4a25b7411551652bbea5efb7b74f75b33d86f3516d7a428a45c551d0ca944 (by decide +kernel)
  have h := advance (base := 3067) (i := 431) hp h 0xd6cda674ccecc47c6e9b52dd8a4ce1ce544f99dccd2915c5bc09bfab875d6d7348c4834738875fb5344935287939db9fbf5bebbe0b8fba1afcb659deb613828807683a73a287a (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section432 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 432, Sat v (unpack (saved i))) :
    ∀ i < 456, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 432) hp h 0xd6cda674cceccc2c478e8ce1ce2ce55d85d0bc0722c1e5e3daba40a428a734d4d6bc337db6373e8ff25f7111e5388a51365 (by decide +kernel)
  have h := advance (base := 3067) (i := 433) hp h 0xf174d74cbc7d6cda6536ce5abdc477da92d3de99dc98b68c3651d6217f074f61edacc9135133d42db7bb7ebea (by decide +kernel)
  have h := advance (base := 3067) (i := 434) hp h 0xc91c4d3ebbd14c1beabd3 (by decide +kernel)
  have h := advance (base := 3067) (i := 435) hp h 0x9a5d6cda6c47c6e9b58e899ddaadad5ef52b52ec85d0ba076d9ce55195b299a5d002edae70100b8d820a8df64c24f3e61a895612b40da663edbe0bd3 (by decide +kernel)
  have h := advance (base := 3067) (i := 436) hp h 0x99986061399a699c47c6cc6e6671510f27cb7cf3e008399d1a8c853e67c884966fb6c7cda271dc24f7300d103d5240df97c97fbc7cbdbf695fbd0 (by decide +kernel)
  have h := advance (base := 3067) (i := 437) hp h 0x9a5cecc47c6c627757bd899db12c3675a4d6162553db0ce2ce54a6bc3b633de4b2b689d3658a077f31b8c886243883659660d55205c36d987476439d (by decide +kernel)
  have h := advance (base := 3067) (i := 438) hp h 0xb884b4cefa259bd1dc34487068266756155c (by decide +kernel)
  have h := advance (base := 3067) (i := 439) hp h 0x755d6cda69a5348c47c6eb7299d4d2c3680575adb1b9f45f849956bf51a872b24fbe0ba115152020a6135cece3ce570f4a9b65c60b8f9de38276ddb2a07c885c36d987487bb617663a73a2 (by decide +kernel)
  have h := advance (base := 3067) (i := 440) hp h 0xd6cda68ebceccb0c47c6eb7244f54399dc36db35ec74c53552dca9ce2ce3ce57936363dea43a428a7c0fb68bc5bc34a61c5553bab4b26d7b6465851a5ce70f8fd7f3624388352a44bc6be0a8fb651421b9 (by decide +kernel)
  have h := advance (base := 3067) (i := 441) hp h 0xd6c9b58e87dada6c6cb72b12daf539626db4c91351dae99ac8761633d42db7bb7ebea (by decide +kernel)
  have h := advance (base := 3067) (i := 442) hp h 0xc91c4d419beb4f9bea4f6bf1 (by decide +kernel)
  have h := advance (base := 3067) (i := 443) hp h 0xca9c877da8e89b57026146d95d0539519 (by decide +kernel)
  have h := advance (base := 3067) (i := 444) hp h 0x52e8e89b56d912b519a615d041f7014128d9 (by decide +kernel)
  have h := advance (base := 3067) (i := 445) hp h 0xda6db5d6cdb6c477da9b5b9f45f84995699dbf5bebba11a872b24fabd74d861db75ef6d9999b5fdb85395206135c61eba6141f4127c9 (by decide +kernel)
  have h := advance (base := 3067) (i := 446) hp h 0xdb5d6cda6db9860999c477da9b599d5396d96137c7b6b7c840d41d3e7bca5003e1a66c4a8b89535c672b520 (by decide +kernel)
  have h := advance (base := 3067) (i := 447) hp h 0x99986074c5b2db5da6db6db9dbad6cc478e89b599d6d95ef02e51952e00b5d064c7011a812b8d840d41d3e7500a66 (by decide +kernel)
  have h := advance (base := 3067) (i := 448) hp h 0x86fdb7cdbccf9b5cccce533586b86cb6534d31c365c5c33a383b7975b5ef52bc85777b55bf6da6b53449b8fa1132d (by decide +kernel)
  have h := advance (base := 3067) (i := 449) hp h 0xdb9db5da6dbb511ce1ce2ce5bbebc0bc34a6af5c51d5c3df99dd624b2ab8bf1500c48bb2b53dbc6d7d0b861c8533552b34dc5ca3f4497938a4b8f6045c52ef51d2c2c98934 (by decide +kernel)
  have h := advance (base := 3067) (i := 450) hp h 0xdbbc87ce1ce2ce5bbdc5199dc36da6bc0511ab8c48b51b53d5cd62cb07dadbd543539636c11db9bc3a5b4a6db53df4b2bf1500bb2b6561433534dc5ca3f953d51b8f449 (by decide +kernel)
  have h := advance (base := 3067) (i := 451) hp h 0x5061acb1ced058079089c3963668d6aac11c1fc88c8504f6491a71425355ec5fa2ca2e08a78a32d92a676429b1ce9100ba51c5c36e2 (by decide +kernel)
  have h := advance (base := 3067) (i := 452) hp h 0x52ac6f17c5fa1a72caa222e07976ada425ff0464e2649bc7a37 (by decide +kernel)
  have h := advance (base := 3067) (i := 453) hp h 0x999dbecb1c6fcc3ca9c3bda4543ccfdb66367dead76c0350ad5c114a8bc34a63df4b2bf1a8fb304ccc6bdbf54253c17c193934c98a11c85dc00fe9e68796d751a5ce5db0b9245226 (by decide +kernel)
  have h := advance (base := 3067) (i := 454) hp h 0x7de8eb9b934fcb0c6cad5bd8543b12bc3a5b4a6636ae84b2c0fca2a07553c39c88c856589b361a707752a3954253c51c52a16f5c35ff5fc6f37978a46f12ef3002d2609b7e12bb308ba17c1b9 (by decide +kernel)
  have h := advance (base := 3067) (i := 455) hp h 0xb7bbeab7e42d (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section456 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 456, Sat v (unpack (saved i))) :
    ∀ i < 480, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 456) hp h 0xa076aa2bd2bbb87089a279b219cc0b17305053c (by decide +kernel)
  have h := advance (base := 3067) (i := 457) hp h 0x52a75a753350bf3c91985dc4c88c855fc2d02d229629d2870fd7e853c61ac39ca2afc8706226dc16d5c30e3524 (by decide +kernel)
  have h := advance (base := 3067) (i := 458) hp h 0xb7cbdba7db1db9f835c51999c36b72b63daec45ca9ce3b68b47beabc6b7eabbc4eb59dc55ec53052d1361b8658b87afc79275ba395b786f6d751a5ce7088e7ccd75402dada00c64d1af (by decide +kernel)
  have h := advance (base := 3067) (i := 459) hp h 0x74d5ecbc8b5fafcabdb8753052dda475b3de792b68b725b786fa396d751a5ce7088e7ccd75402dada00ccef4b44a9a7f13864d1b0 (by decide +kernel)
  have h := advance (base := 3067) (i := 460) hp h 0x6e36dc88b29dc852d05fc (by decide +kernel)
  have h := advance (base := 3067) (i := 461) hp h 0xdc85c3c886aa08905053c0b92281fc5cb (by decide +kernel)
  have h := advance (base := 3067) (i := 462) hp h 0xb1e39c515b20b744a94b4 (by decide +kernel)
  have h := advance (base := 3067) (i := 463) hp h 0x51cdc9 (by decide +kernel)
  have h := advance (base := 3067) (i := 464) hp h 0xdcaafcb87bc8da4b72dc775a52a7538709b2c0bcc0dcb5ce7090b4524ada108cef5fc4b42d04a929d9872960fd53c62216d0e3269 (by decide +kernel)
  have h := advance (base := 3067) (i := 465) hp h 0x52a5307521389bba7fcee (by decide +kernel)
  have h := advance (base := 3067) (i := 466) hp h 0xcdccb1c49dbe8d6c51ce0543c3bda4c3663a636cecccfc6e511c0fbfc553dc159cb703deb72b68dc2c92c91dc3ccb832c4cdc6bf5a8ab55be0b65b4cdccca2a07658c39c851b9a38dcd5ff5ec5fc7532d02e22867987e7cee61ab2053c174 (by decide +kernel)
  have h := advance (base := 3067) (i := 467) hp h 0x4f9a804f613bb721a9db664c (by decide +kernel)
  have h := advance (base := 3067) (i := 468) hp h 0xb1dbf5dca (by decide +kernel)
  have h := advance (base := 3067) (i := 469) hp h 0x52b531999dbecc3c85c87c3bda488b5bb2bd536cecccf5116e30322bb61b10851900b5d8720c83533dcf7b9a83a074b2b884a67d8ad5cc0c92db60b4dd068e5d30b0228246a27bdba8a1fc (by decide +kernel)
  have h := advance (base := 3067) (i := 470) hp h 0x2cc2d0b6377a52bc50c5183a424945ac2117116497c88c4519a4312425483066e8b47c1fc98c9d2e951d8205c25c85c51ce1ef8a95f220a8d2c87ccc536dbe61bda4b72b88ada7d8754ccd (by decide +kernel)
  have h := advance (base := 3067) (i := 471) hp h 0xbecbdba7dc510f252ba22dbec45536da4b47621b727f0a60dd229d5f20f575475b0c1ada5b786f72251d02d6d7c1e5e35c85ca1f31ea58c018731256 (by decide +kernel)
  have h := advance (base := 3067) (i := 472) hp h 0x74d7540f5a5eb5fbc8afc0c1c51dbe75b72251dda45b786fc1e5e302d6d75c85ca1ea58c018abdb72adacef7314b42574a91f4a7f (by decide +kernel)
  have h := advance (base := 3067) (i := 473) hp h 0xc22dbec51ce0c3bda435099dcecccfcc2c6e511c91daedb6c365f8dc3b72b7078677bb88c887d8ccdafcdd3bf5be0b4c990dd475a5f287029d2c12d06e81165c2548c9d1900ed527 (by decide +kernel)
  have h := advance (base := 3067) (i := 474) hp h 0xdbec51c3bda4350cecccfc915f877ea1ec4cdd5ca292d820c39c1dc98c9dc1e51d5e3dc354873e1162d029d5f27528676d75c819f15e9c7b55bdba7db6325f1f3 (by decide +kernel)
  have h := advance (base := 3067) (i := 475) hp h 0x9bb9b934ec4fc919c740eb1dc4cb55 (by decide +kernel)
  have h := advance (base := 3067) (i := 476) hp h 0xc7e4e3911511c3bad5dd79eaad3ccfc92daedb626cb68b72dd1b125f82248747861dcdd0ca292dc39c989b351da395c26eb6e839cb1dbf5b7b2d02e28a8ceeb20 (by decide +kernel)
  have h := advance (base := 3067) (i := 477) hp h 0xca2bca4aaccfc6caa78209b5c39b125f8c873508eb8669b310a53662a707a0e0b9b68224a397a91eb92dc9851d5c26eb6f58a73007932ef604 (by decide +kernel)
  have h := advance (base := 3067) (i := 478) hp h 0x2c2c6bc882d911c54c64c1a919a546c9dab0cccce58244bd83e2ce6e6934c9851d5c25c58618a3335c3934d8669b9 (by decide +kernel)
  have h := advance (base := 3067) (i := 479) hp h 0xc11c9d0fe5469e619a171 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section480 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 480, Sat v (unpack (saved i))) :
    ∀ i < 504, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 480) hp h 0xca9c87cccce1ce3ce5dbebbdc51c3bda4cecccfcc2cb0c6cbc0ad3ce2dce53661bdd15f877e77ac2b606dd6dd762a34edd8c91bc34a6ae8bdbb63ad7dd94b2b72bf14a8b304ccdda2ef6047958a72a65f70f50c1720c1fddb63605808206b6a41ce66d (by decide +kernel)
  have h := advance (base := 3067) (i := 481) hp h 0x493bcabc041dad33d2ae84ef4d3bcccbaae94ec4f0 (by decide +kernel)
  have h := advance (base := 3067) (i := 482) hp h 0x3e1b5f511c3bc40c4a4f9bebb704f6842ad3ae8db650054cbc04e73d264cc53c573e71a8a5c9767a60db52e5215f85c277e6e4892 (by decide +kernel)
  have h := advance (base := 3067) (i := 483) hp h 0xc22dbeddcc3bda4c3286099999accfcc2cb0c47c6cc6edae86799dad534f8eb7de27fc3670761a27070f612621202148157544cf054c64c1a86c009257ddde493bcadddbc0b12ad31a93501580b922458409d0618384d34efae83d23ed3e7979bd30ddbe05215c26e41dca6612b52e5f8786 (by decide +kernel)
  have h := advance (base := 3067) (i := 484) hp h 0xca2493bcadae5d8c39bc0ad59b9ad326c251ddf7de61a53cb1216f11534fddd8966e35c61eca6b3ed3d2ae84ef4d3a25 (by decide +kernel)
  have h := advance (base := 3067) (i := 485) hp h 0xdbec3bccfcc2c47c6c99dc36ddcc3299999a74cc4075a270da4daeddf52a5f9777776b538eb70770f51c2022105d95dd730de03e1b5fb88c4abebbf1ad3459bb2ba1bc03d2c53c57781a5c88f8b36e35c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 486) hp h 0x5f8776bc0c38c36c40b533cdc53ce7c398f33e5781490707a6488f8b87aa6e352e5c651c (by decide +kernel)
  have h := advance (base := 3067) (i := 487) hp h 0xc3bde1cecccfcc2cb0c4799d34aae4ad3bc04e9ce1cd2cc5cb3c534d999974c860de277e5f989252a6e4cf15c297552173f (by decide +kernel)
  have h := advance (base := 3067) (i := 488) hp h 0xc26c2b781a1c892ce5c3bc7bb974d226c0f2bc061374cbca860cd22f65f96e428552a5c2ae461d52115a0d873f96a96c976b944534b84893e5a9f3cd (by decide +kernel)
  have h := advance (base := 3067) (i := 489) hp h 0xa9f776887c2c10e4896e44535c296c5210d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 490) hp h 0x5210d896a96d3f92f63cd285ae4 (by decide +kernel)
  have h := advance (base := 3067) (i := 491) hp h 0x3042f66f9bc08c9 (by decide +kernel)
  have h := advance (base := 3067) (i := 492) hp h 0x3f5c0685f109cd77a463d10c7b5de410e77ede5de65c26e4897788de727a285ac7ae478c3cd89f3f9434bb8427 (by decide +kernel)
  have h := advance (base := 3067) (i := 493) hp h 0xc40ce5a08821c22de10f2b8874c8606131095f9513500bd7b725ef52acd79b5544bbade8c534043f396d3e57abbcd2fab942853f661d78815a8970d86e45215c2 (by decide +kernel)
  have h := advance (base := 3067) (i := 494) hp h 0xc9d05e822076381910396 (by decide +kernel)
  have h := advance (base := 3067) (i := 495) hp h 0x86f6671c687cc6fb9c75b55c76a561dea636c110fe9e839439676e381883b643b03ab (by decide +kernel)
  have h := advance (base := 3067) (i := 496) hp h 0xb17802394396c6fcccce1ce353c76e33832cc5c34caf1bc6b6ab8c621bf67f5b7537cb897f292fb649d4c1fc9875e51d38a360399bb0a401e25c56d788387c3b076a3ab (by decide +kernel)
  have h := advance (base := 3067) (i := 497) hp h 0xc5ab91ce1bf1bc0bbfaf1ba1deb514dec9e80fe1ce0c7c1f720 (by decide +kernel)
  have h := advance (base := 3067) (i := 498) hp h 0xc980ca945c51c01c87cccce193292f99d6bc0b2de1bc0aad3dea63b89ab84c6335cc1c484bc5d8a29b778972ca5c32f56f36763e29334ca4c8b9dc6f34db18be670829bb518e666aae4ccd86a (by decide +kernel)
  have h := advance (base := 3067) (i := 499) hp h 0xc22de94ac0f277a52bce0c50c51999b41bb35367c5c2cc2dc88cd2c36281bc16219bd5efa1c7f574d93982e37cded8a41a834875f9e839633839476edee51d5c56d786f88387c75b3b076a3813abb64 (by decide +kernel)
  have h := advance (base := 3067) (i := 500) hp h 0x396b179e5c6f32576b3815f20ff34c34bce3ce9a0992fb63bc6c2dc88c85c983aa28152b5fa360399a28bb09547260ce5205c36d987bb22b5eb88b722451d47713b03abb64 (by decide +kernel)
  have h := advance (base := 3067) (i := 501) hp h 0xde1c5cb99de3b8c4460f2de9c5199977a7c5ce1c2dc88c36bc0281a40848b9d954ab89bdc48939b53459def82e545636c1115a11e0ce53952d5205ec5c375a6d987037a76987d344b88bf1ba1df09e88051ce056c1f07c68d (by decide +kernel)
  have h := advance (base := 3067) (i := 502) hp h 0x9108050ba5d0519539056 (by decide +kernel)
  have h := advance (base := 3067) (i := 503) hp h 0xc50c519993dec85de199dca9ce1b6f26ed0ba092bd88b6aa513bc0a5928d497ab89ecaad4c64bca191da212a29c265f86e357460757912809015adf239632c338702db77195d0b942085db5c9a85c981f8244 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section504 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 504, Sat v (unpack (saved i))) :
    ∀ i < 528, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 504) hp h 0x2fba6450ca70 (by decide +kernel)
  have h := advance (base := 3067) (i := 505) hp h 0x34bb1a34cc22de1df1c5cb99b9d954a4031cc85b8c9e5b5326ed0ba0d6dc2804593e026b7875f8df35f0c40ce50ffb8899b0cebf1503ba1273ab84043e52717854123f1df48b87aa5c652e520 (by decide +kernel)
  have h := advance (base := 3067) (i := 506) hp h 0x61353b626054627c22de1ce9c7dc3286099a7be14b910b1836eb8896d61a3e0ab5219c6fce7bb47cb409b9c4cf9a73cf513bf17e5bcdb14661bb81c1427cf25d17002051e85c68b96d92fa285 (by decide +kernel)
  have h := advance (base := 3067) (i := 507) hp h 0x14c15acad85fc6fc7db9cc36c0b61d53961cde1a59ce75196d96f39b59b22859bcb89ba28b9bb32fab91bca (by decide +kernel)
  have h := advance (base := 3067) (i := 508) hp h 0xc85cadc6f4e085fc7db9cc5c4e1a59b8ca0ddf3c4092eb895d9df71280c77ab9398b82fa4075c627a2b278eac76e389c (by decide +kernel)
  have h := advance (base := 3067) (i := 509) hp h 0x128c3274c4e8b537ab0ff2fa29b2b28055f8df652e51c5397070f48f3285 (by decide +kernel)
  have h := advance (base := 3067) (i := 510) hp h 0xc7d80591039ac22de186099a352b993e0ba145aa5996d787a9fdf6612df85e374025edf90ba15a5d07e5215 (by decide +kernel)
  have h := advance (base := 3067) (i := 511) hp h 0x8db8d99a799dc47b94bb8a554272f643427a8e2 (by decide +kernel)
  have h := advance (base := 3067) (i := 512) hp h 0x5d051cc85ce08e8cf4d0bb94de11c6bb896a496a559b825d7a621552eae45f89f99fdbaba9fbc5489462 (by decide +kernel)
  have h := advance (base := 3067) (i := 513) hp h 0xa9f995776ce0c85489ccfcd09f926ec62462c5abab9d1b8abc5ce7494 (by decide +kernel)
  have h := advance (base := 3067) (i := 514) hp h 0x8b32f6bf485fcbe5c627abe16d9ac79b5b94bb8dfd2b26e389889c42778e434 (by decide +kernel)
  have h := advance (base := 3067) (i := 515) hp h 0xce9b88df5c22de1de3df1513bf1b72bd7c85bcd787cd7d0ba09ce5dfabc0c537814e7a1fdfb701dfcdfea558b1b941d7ccfc477da6e399d5197c7539613 (by decide +kernel)
  have h := advance (base := 3067) (i := 516) hp h 0xa86fbc0c14961214653a54305a67706e (by decide +kernel)
  have h := advance (base := 3067) (i := 517) hp h 0x2f22f3a578b1c22de15d9c6fa59c85a81ce5a5dc7d26e74cdffa7a9ca3e58f87eb5d1700e005195c75c952a1f21f860c20b135ac724972843440099d7c761353915c7daae44533cd489a9f (by decide +kernel)
  have h := advance (base := 3067) (i := 518) hp h 0xbc0b18c5cc4d4044e083196db8c45f8bc45a2f95875c26fdab8a9f3cdae42852fa6765a855b0221ea5e456e0d807fc0d14c05d543612007 (by decide +kernel)
  have h := advance (base := 3067) (i := 519) hp h 0x5c6c22de1de3dffdf1c5cdf5b99513c85b8cd0ba0d6d93e09b5787c5adf3c39b898213e5752bda98dc7a8b1586e027a62f627a285ac7ae43cd776cbf6e92cf2fc7ad6073e852a4345445256470ea19e (by decide +kernel)
  have h := advance (base := 3067) (i := 520) hp h 0xc22de1de3dffdf1c5cdf5b99513c85b8ca0d3e0787df3c409303e594eb89b884045ddbdaa85a83c7ae03e018b31e86f3bc0c1c5198319100c05d254370063a205c38 (by decide +kernel)
  have h := advance (base := 3067) (i := 521) hp h 0x8b31e76751e88b890dc6f8319e893ca1cbbd8c9669c1cc5cc0ec2c7b585fb8c8262bb10cde3e04df32125d8ce55d00c670112867b60707604b (by decide +kernel)
  have h := advance (base := 3067) (i := 522) hp h 0xa59bc0bbdc227816e540791089fe056f42fa2fc27a2cfac7 (by decide +kernel)
  have h := advance (base := 3067) (i := 523) hp h 0x8b1c52490c22de18607a62f63e05c227a7876e66f42fcac72cf5fd5a652e02400d51c5206537011b48ce0d33cd961 (by decide +kernel)
  have h := advance (base := 3067) (i := 524) hp h 0xca95cf8d7c22de1c4986099970e0b699d67b8ce5c2ce74006f94348c9bc0490dff3e53cd9610740488e260c1351530d361252053a (by decide +kernel)
  have h := advance (base := 3067) (i := 525) hp h 0xc5cc22de1b8c513b99df1c8526ed0ba0d3e0787df5e045c2de3dffdf3c40ce53e5842b88b89404bd7a85cd79cae06c7d8f8e078b37a42f3a57a7a6f91f2e087015d051c2158e854cae44533cd4896b56520951b104813d531 (by decide +kernel)
  have h := advance (base := 3067) (i := 526) hp h 0x13d1f818522daa1b2b48c (by decide +kernel)
  have h := advance (base := 3067) (i := 527) hp h 0x6b5c489958ce632776c7ace0519095c49c0dcb01829f704803fb99128b94b9745312bba2531739a59a5d25de0920bacba584540ade0aa85bf6a8848f13f186928cab5dc24a1fa (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section528 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 528, Sat v (unpack (saved i))) :
    ∀ i < 552, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 528) hp h 0x3cd3cfbadbb0be9 (by decide +kernel)
  have h := advance (base := 3067) (i := 529) hp h 0xce02f12f3ce79cd9cfc7ec56c57e0c6326b518213352f048095 (by decide +kernel)
  have h := advance (base := 3067) (i := 530) hp h 0x455bad483bb0bf3be9b94ad58e8 (by decide +kernel)
  have h := advance (base := 3067) (i := 531) hp h 0x4f8c85ce5a5d82192e544e0da73cd7a55a57a56e0e9c2ae6e0b8169fd9223cfcf13f02fba62a6dbdb (by decide +kernel)
  have h := advance (base := 3067) (i := 532) hp h 0x7ab7acc407a4b89b8bc7ac7bbdabdfbf6 (by decide +kernel)
  have h := advance (base := 3067) (i := 533) hp h 0xc7ac7bcd7ce7cd1c501d7109700ce0cecbdfbd5a739cd9cb28a9cfce5b4144bc56c55c7dc5767c4183cdbe73c9b738877be31cae126d14967e2140a81eb1f05c75d651ce0f (by decide +kernel)
  have h := advance (base := 3067) (i := 534) hp h 0x54000d1786531b5 (by decide +kernel)
  have h := advance (base := 3067) (i := 535) hp h 0xc22de1700b99c2bb2bbf6bada59c2cce11d726e99999b67ce10109e11a55bdba623e5c4d3cdb9f8877be31ca5b26d61314967e0a85bc035e12e0f5195d6 (by decide +kernel)
  have h := advance (base := 3067) (i := 536) hp h 0x53ae10ce52bf2bc6121091490a85195d65d01c6e0f (by decide +kernel)
  have h := advance (base := 3067) (i := 537) hp h 0xa62bf33e5bb03cd483 (by decide +kernel)
  have h := advance (base := 3067) (i := 538) hp h 0xde1ced99974c99bc40e15b94b89c472fb99da6d8d77c73f07016133cf539ae60f40b39c2e0e (by decide +kernel)
  have h := advance (base := 3067) (i := 539) hp h 0xa55a57c22de1c2bb9cce0b99c2ca5926ed0bce1cc5ca0c539ca99999b7ebe1451c5d91d7e168877be71dccf9fb613b94453450540bf3a8548cba1b2eaa1a5c17a23e1b61f86535c90590a8543c0c (by decide +kernel)
  have h := advance (base := 3067) (i := 540) hp h 0xc2b8b8e09c22de1c5cc2cb8dce0bc8b9926ed0b4b1a59ce1ca09998d420167c701c40e10e13e17c7acd7ce7bdaa738fa8f9b89c57c7ec568fe3c9be9e0c3c77f1bacb2e31cadd62067e2141f0e1451c5405c717a0a80a6c0c73f5439760591b9659 (by decide +kernel)
  have h := advance (base := 3067) (i := 541) hp h 0xceca15c3b8922815a5c2d (by decide +kernel)
  have h := advance (base := 3067) (i := 542) hp h 0xce592e7015d951c (by decide +kernel)
  have h := advance (base := 3067) (i := 543) hp h 0x4bab94ce99b5c398ea707 (by decide +kernel)
  have h := advance (base := 3067) (i := 544) hp h 0xbc3b752cc91129d (by decide +kernel)
  have h := advance (base := 3067) (i := 545) hp h 0xccfcb09b588763234b8ea6e6636707c11c390ba5aee1c0274c999100cce60ec6491a5 (by decide +kernel)
  have h := advance (base := 3067) (i := 546) hp h 0x51c528520e1be1dc5a94fc390ce75212852a607 (by decide +kernel)
  have h := advance (base := 3067) (i := 547) hp h 0x5ce5c370b887212ccfc3b (by decide +kernel)
  have h := advance (base := 3067) (i := 548) hp h 0x51c5d65d01d2212c3bccf7762b052b2b16066037ab7934bc4ba8a6c946ed2e92a3b2b3afbf3b2e (by decide +kernel)
  have h := advance (base := 3067) (i := 549) hp h 0xcdbccfcb06f48b58b3995b9c7762b0887632675de14a252b2b1670544606603c117ab7930ba0fe4bc4ba8a65f5c94e1c6edb2b2e92a3 (by decide +kernel)
  have h := advance (base := 3067) (i := 550) hp h 0xc48b507be31cc1c205c4945734c86b71d23ac38b9c8538777224a293d4a3e1fe19e20701ce5e1e53661de21c3b94f21215a67e12812a55406507e56b560 (by decide +kernel)
  have h := advance (base := 3067) (i := 551) hp h 0xc855f85fb52cc13cc0cbfccf26dce0cf4c5ac3b8669f7de19b6ba2b99a210680385c25d0702701abfce1ce5b6049ea59c5068d2bda09e09492c1f676b895a7e229fdbad483bf3bb0 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section552 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 552, Sat v (unpack (saved i))) :
    ∀ i < 576, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 552) hp h 0x7a86077ab7ac676c13c6f8b349a85fc5cbbdb8c4aae09b9c12a554065e2377ac2dc8828155c5ef56175b07638390c39975f877 (by decide +kernel)
  have h := advance (base := 3067) (i := 553) hp h 0x536e2412860615a52b61dc852bba094baa2733835ebad483bf3bb0 (by decide +kernel)
  have h := advance (base := 3067) (i := 554) hp h 0xc3b94f676c135c28b58b3212e22e255200cec118226364ba543816bad483bf3bb0 (by decide +kernel)
  have h := advance (base := 3067) (i := 555) hp h 0x52a52dcb07935438a66361c5c119b50fe34b877 (by decide +kernel)
  have h := advance (base := 3067) (i := 556) hp h 0x8ea52e676c13c508d27a87ab7ac0f8c5c5a785fc87ce16f31e853ade1519b8c5d04ae4aa702bb3e09b9c4a2e264ba7da9b561d5ef75b38138335e360badbb0bf3 (by decide +kernel)
  have h := advance (base := 3067) (i := 557) hp h 0x9082110b470755bc1cc3b34bad40c1c39c32ccf9108774a3ceace9c40ccc5f84a275f4be4ba72077ade15f5cc6c88670e1cb2bbf62a3b792cc421 (by decide +kernel)
  have h := advance (base := 3067) (i := 558) hp h 0x606c5cb99cecccfcc2cb07015ce4ceb9c7abb8caf18535f85d8ce5a5d4a24ba86f72077ac83c8867055ce27e28707e0ec39e290bac118265443e005864106b83ac122cc7922ec603 (by decide +kernel)
  have h := advance (base := 3067) (i := 559) hp h 0x1c62120b47075ee34bad4108c397624a352b5face95284ba5ae02700c649e1c4c9991ce60ec1a5 (by decide +kernel)
  have h := advance (base := 3067) (i := 560) hp h 0xa62b75381bf69d7b794be (by decide +kernel)
  have h := advance (base := 3067) (i := 561) hp h 0x539520524cecb9c72b4a29554a374925096196335e36032c33833ae2c4babdb97e9d5b690df16838a625 (by decide +kernel)
  have h := advance (base := 3067) (i := 562) hp h 0x7015ce702b99af1853b9cc1cc87ce55d8ce786f4a2720492c83e26ccfe2a6071280bae2b8ea15a9b586be2d52bc852bba094baa2733835ebad483bf3bb0 (by decide +kernel)
  have h := advance (base := 3067) (i := 563) hp h 0xbc3a8513d1aaad5 (by decide +kernel)
  have h := advance (base := 3067) (i := 564) hp h 0x52b531cc7c3bc85ccfa0b4be5bb03200b64be2fbf6bc6a88ad813f1ab (by decide +kernel)
  have h := advance (base := 3067) (i := 565) hp h 0x4c9b2b7ae1ed22d (by decide +kernel)
  have h := advance (base := 3067) (i := 566) hp h 0xa62c568b36f31e8675c3bad43e5519c1cccf4a35d8720e305f860677ac88670e31bf3b75b2e2cc3af2a3 (by decide +kernel)
  have h := advance (base := 3067) (i := 567) hp h 0xc22de18b36f31e8b9c4a26d75195d65d01c6212c3b6bfcec1d2e0e9c23cdae63cf092e324babdb7ab2fb606a6d52b3f0c856baa09ce5 (by decide +kernel)
  have h := advance (base := 3067) (i := 568) hp h 0x7aba62a098b9ced99d109ce599b2fba6d3f0c4f3cf3fc408bb04d27818d77c74f7a15613a5db94539e187da8b7ad8bc6 (by decide +kernel)
  have h := advance (base := 3067) (i := 569) hp h 0xbc3de1b9ce344bae15bf3a856aabb09931f84835eb2589fd0d257408955057903d09072e062252849 (by decide +kernel)
  have h := advance (base := 3067) (i := 570) hp h 0x4b9b8e4c9c42ca9cccce1ce3ce5cd972ac5d4a3de13dece072e4a5a41ad4b8c513b99b47b9f4aaa5944e2e23512528e82fc25f1e96f31e85a76756d7e2edb75d03385c3a27897 (by decide +kernel)
  have h := advance (base := 3067) (i := 571) hp h 0x999a096aa636de14c451ca0db2bbad4ba08903dc99e36a0f19132c35e70b2127dc050540178 (by decide +kernel)
  have h := advance (base := 3067) (i := 572) hp h 0xc13de1e09b9c8b8bc8b99e186f31e88b38b58b76d7205af14a2c38ce74925a7675e2e0a1e22e3352a51c6075c35c9128c88c0d2bb543a21e35bad9fd3cde37ce53e5a62b76bdb9a7cec7cbc3b61315a539 (by decide +kernel)
  have h := advance (base := 3067) (i := 573) hp h 0xbadb763cd3e5a62 (by decide +kernel)
  have h := advance (base := 3067) (i := 574) hp h 0x8b8c5ce09b9cc22de1b8ce38ca97001ff8ce999aaa699c40a083e026e8db9a7e39e15b894259d53cf4087f1bb08d7be951799dc7ebcfc479cdb95ce7a5549282b9357ab128c0d14c0c66125d853a5d254390805d9e1087 (by decide +kernel)
  have h := advance (base := 3067) (i := 575) hp h 0x7882cb9a72bc2adc22ce5b5f3e17765f810526e3c374ca21c4a52e6057961077cbe09e1a54328a2f76131fe642ce75398ea8ee19a4920f47da9be15c280ae63cfa27b94ba89e1bc390840e203723 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section576 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 576, Sat v (unpack (saved i))) :
    ∀ i < 600, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 576) hp h 0xc40ce5a08b8999a86074c8b93e05c27aa2fa6e427a2b289766e06d03f74025e23b5d8e3b4253cf963ae62850f45ef52e5395206130d3154 (by decide +kernel)
  have h := advance (base := 3067) (i := 577) hp h 0xc40ce5a08821b8999a99b86074c8b93e02fa2b2e3c5c66d96e3285ae63cf4253f089897a7875f952a5445216410de19b (by decide +kernel)
  have h := advance (base := 3067) (i := 578) hp h 0xe1a52a71dc13c40a0851e5f9cc2ce0b895c6776c3bb949208b9cbf2af15a7aa6e90ac60560b2d18c42f4308302bbabd4bac (by decide +kernel)
  have h := advance (base := 3067) (i := 579) hp h 0x5235210e00d896acd797b (by decide +kernel)
  have h := advance (base := 3067) (i := 580) hp h 0xc40ce5821a08b5fc2274cb89860ce08b97aa2fae3d7be8ce6b531c61357d86b61d57f27aacbe3e54452e632c0dcb0813182c3bb94add476099e3f28304b5c27b16f26f76e42f4887c065fd2d1308302bbabd4bac (by decide +kernel)
  have h := advance (base := 3067) (i := 581) hp h 0x5c25c45c5b9d8668731de1e49b738aa3215a33e61d61721536014c5d0a4fbc0ce1c537018d7 (by decide +kernel)
  have h := advance (base := 3067) (i := 582) hp h 0x51d536e09e3ab9c5e3ce97404b98b9621c39a3725e7aa2fa7f252e9d4e416f76d76eb302a6e8a6e4011e822603c9d2ed54aae6bb0155285b805ef3420fe399877 (by decide +kernel)
  have h := advance (base := 3067) (i := 583) hp h 0x51a51c0025206d77075610d31c88ea68496328138a86b360 (by decide +kernel)
  have h := advance (base := 3067) (i := 584) hp h 0x2856d91ce87338a360a4f12552d5f0762399 (by decide +kernel)
  have h := advance (base := 3067) (i := 585) hp h 0xe09e3ade1b9cb99e40c5199999dca9c87c36ce18534a2bc196e4bace992f8b9a09c39a37c1fc987aa2fac2d822c113e3b69e425536591b7e435c65ce70f8fe9d4e4470bae62129b775252a5ff60b7963021e22ed6f0 (by decide +kernel)
  have h := advance (base := 3067) (i := 586) hp h 0x6f060312351a08ecac7a17a08a38a41e2550c3bc1f0625d98448494d7cdd44e9b8b89ce08ab6d992f6af79dce591db41b433c986071dc5774bb4fb535f6becbf2bc6b2f84a2a72e5 (by decide +kernel)
  have h := advance (base := 3067) (i := 587) hp h 0x1b255006217a8469b57dc050540 (by decide +kernel)
  have h := advance (base := 3067) (i := 588) hp h 0x6d86e08b1c5cde12a344abf62f72cc4afbc35fae45c85bcdc252fc5ff6076767960a67a655b73f96d56e07f8bbe4649d8af06ce471318c1b8f448c40c5a88bccf6e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 589) hp h 0x52a5347520f5c39cc0cc1cd81fe0c15ce5db0a10b11fb246 (by decide +kernel)
  have h := advance (base := 3067) (i := 590) hp h 0xc395ecde14833afcc1c40c5a762ccf6e388bc855fa2cc2ec2a36f06e08a41ce796c1f04768d079 (by decide +kernel)
  have h := advance (base := 3067) (i := 591) hp h 0x51aa8a3afb18e49e4a8666e02a32fc8bae48 (by decide +kernel)
  have h := advance (base := 3067) (i := 592) hp h 0x52e52bde10a77aa128c850a2ae45a8c0dd0bc9802200761d15ac3bccfcc26e3cf188b821 (by decide +kernel)
  have h := advance (base := 3067) (i := 593) hp h 0x6d85c26e035fb2abd6c2251d5252a34834abce0c982f7e45b47bc3b752e92cc12154e64b0ea1aa45f460aa1185113546c9d6329229fdcf12c1190 (by decide +kernel)
  have h := advance (base := 3067) (i := 594) hp h 0xc22de1e3ae45c5ce0934cce04fbbf3b75bcdbda506b8cae6b2ea8dc7ab4c8bc3af8b1bb42f96fd98d3148cce4be4c610e4d866881d0bc39c0b5f5cd3a08cc1caf5380f5bc36280c1720c1f1ce6a29ea08205854619c173 (by decide +kernel)
  have h := advance (base := 3067) (i := 595) hp h 0xde1e09e45b9cbf3b75bcdb2e3afe4e9b775686b5ec76e74d74c0f1d0b284338c01ce5c2ccd2cd36036f085496ebc3a1ec4cb559c7351a4211e1e20d8c1f7200b270b21725f0da5e458c51a01755401406557f099 (by decide +kernel)
  have h := advance (base := 3067) (i := 596) hp h 0xe45de1e09bf3b75bb0483e4f9c235e6d9338861 (by decide +kernel)
  have h := advance (base := 3067) (i := 597) hp h 0x7520f50fe74c75f761de1c39c0bc11ce3ce5b18ceacc1c5acaf0f363649ac6f0c179305890c7208a6563c1f06b1ce55b (by decide +kernel)
  have h := advance (base := 3067) (i := 598) hp h 0xe09de1e3abc8e506d76f25c60a76f41c928ace7e45bcdbf3b262fcbb0a8d9933a448387c2ec29038135e86b34c8776f8a72b2e2866ff26ac6b3af2a35a366c02455f1d35d6567e515f552e52800d0ec0ee6531b81b565abc33831011a7124550649c397078ea8f4352460 (by decide +kernel)
  have h := advance (base := 3067) (i := 599) hp h 0xcd8ca2a5ece0b416492d66af046 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section600 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 600, Sat v (unpack (saved i))) :
    ∀ i < 624, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 600) hp h 0x6d7c22de1e3ae09c5ce52991bad6f75c66f26f4446bf69c2a6e52851c51e28aa6034cae60ecce7877bb4ce61a5e53c397078ea8ee2819b59bec2dba82bdbb7e1a8ce3cd3cf3f93e7722bd0203b979089e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 601) hp h 0xb76ba88989f96e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 602) hp h 0x2819b5c2dc5ab97c39b8b8c69e3866a0b0ac7fb6d8ce515ac2261d7e46135957be01d9fd0256e35a5 (by decide +kernel)
  have h := advance (base := 3067) (i := 603) hp h 0xc40ce5a08c395f98666d899a3e0787e55bb7306e56c3bad4ccfc476e388f89a78142b40a (by decide +kernel)
  have h := advance (base := 3067) (i := 604) hp h 0x2fc7aa4b7605bd028ace7492e57b63a09bdbc2dcec281c3b (by decide +kernel)
  have h := advance (base := 3067) (i := 605) hp h 0xc399c21c96dc6e09b42a3b8e8bfe588b96078ba676b890a6130b8b55b73f1b1bdfb79550c7b4d04218b12cc2f77a65fa4a496dc85bc656e07f06284384accfc4f6e33e788b (by decide +kernel)
  have h := advance (base := 3067) (i := 606) hp h 0xc22de1c5ce3ae52e09ce0be2b2bbf6bad4461c9ba5e546e02a3e59ceace9c40c5a2fcc50cecccf9b56078b1bdb6e3ad47a688b4a3c854be5fab792cc421 (by decide +kernel)
  have h := advance (base := 3067) (i := 607) hp h 0xccfcc2cb0cf182188b7206e35d8519 (by decide +kernel)
  have h := advance (base := 3067) (i := 608) hp h 0xe3ae52de1bf6bad9c2e5a52e52b7aa0a7c850a28ba8b9c985a802200761de5bc5ac3bb8b15abdf128c7b8b1 (by decide +kernel)
  have h := advance (base := 3067) (i := 609) hp h 0xbd0bd41c9bdf4b79dcc7b4d52fc3066766f466c6675c20ac6d88c2de1bd6be2b2b4abc6f38476ee5cb0652a8bc52160a0d87a496f2f7 (by decide +kernel)
  have h := advance (base := 3067) (i := 610) hp h 0xc855f8499ce0c6e49a26d9f99fdc3ba0b9c2ba86b5ce5bb757d30657f09904b7b3 (by decide +kernel)
  have h := advance (base := 3067) (i := 611) hp h 0xe5e96b9c285fc060d8de15215135c2ae66e48878973cd3cf78878a4253fabb73f9 (by decide +kernel)
  have h := advance (base := 3067) (i := 612) hp h 0xc5ac3b1c98bc4ac9c2ce060ac3975252a5f52a39b8b9f2810f853a61d15ac118263e09b4b8ec2de5db97e5fc7ace728a9cf6f2c575c23c9e3fae115b (by decide +kernel)
  have h := advance (base := 3067) (i := 613) hp h 0x77b77a10ac4777e3e0c40544b8b6417ac83a2fc2cc97478a73f42b52140a5c28926e6 (by decide +kernel)
  have h := advance (base := 3067) (i := 614) hp h 0xccfc6e8bc60a5f8b1675f52ae61cd2a084a3b634be2fc7ac (by decide +kernel)
  have h := advance (base := 3067) (i := 615) hp h 0xcdbbf385fce0de1b47be2a8bc6fe62b79a88bd04212e9cc298f6104b81212fc6f46d95c29b5e4951d54e52571d64b3cfc57bc6ad81ab0eb (by decide +kernel)
  have h := advance (base := 3067) (i := 616) hp h 0xc22de1e09c5ce3ae52b8cbadbf6b2b9c2ae6e5c34c877e60ceccb09b5bdbad4e632a32ec5f56030fe74c793c11ce58a663605806b66c (by decide +kernel)
  have h := advance (base := 3067) (i := 617) hp h 0x54619d538174628 (by decide +kernel)
  have h := advance (base := 3067) (i := 618) hp h 0x5f58660f5c39c0bcc1caf0c1720c1f1ce6a29eb082058e6551ae49 (by decide +kernel)
  have h := advance (base := 3067) (i := 619) hp h 0xe09e52b9cde1bf6b2ba8bbad9c2e648668606d7d0b881c39cc0ce3ce5cd2ce9c5abc64a28e84ba34bad44a32846f08a4796cea4beb79421cc1e665ee04707968dc1f1ce762 (by decide +kernel)
  have h := advance (base := 3067) (i := 620) hp h 0x75a75575687035e38137ab63769ba887d356 (by decide +kernel)
  have h := advance (base := 3067) (i := 621) hp h 0xbdb4ba5ec74c6d7cecce5a3b92fc1fc981e25c50a451d52d (by decide +kernel)
  have h := advance (base := 3067) (i := 622) hp h 0xaa9b659317acc51a63cccc1fc9899d506de11e2c364fbbe2b60c6fe67824c1111e5a06d7e685c55ec51d52d (by decide +kernel)
  have h := advance (base := 3067) (i := 623) hp h 0xc5ac3ba3bde199926bbf3b635a452eb2ba8bbe288b5efcd276e96d5a36d7e6ab8bc01b7942133835e61d15a0f30d80a45211e25ccc1f1fb72025f0da58c55406509957f017014 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section624 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 624, Sat v (unpack (saved i))) :
    ∀ i < 648, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 624) hp h 0x536bf3b63457de1ccd9b7621853a8b15754c64be6b8e87da1a861d35e3383819452420cac1f51d5c55d01e2710a414a34c97f92211fb5cc (by decide +kernel)
  have h := advance (base := 3067) (i := 625) hp h 0x6d7d0b861860e67c5ce09e3ab9ce529b7de1bc8cd1cd2cd4a08ca9c87b8c8bc85496e4a2bf6a8bbadbe2bb3af1bc659fe685ec60ae69b63e6c53451a55352d1405ce1b870f65a0b11fb25f5e40d815a11e539a41a444a33524c938390562216d (by decide +kernel)
  have h := advance (base := 3067) (i := 626) hp h 0xc51aa8c45cccde1bd6be2b41b5ec6f9bd8b87aae6d1c66d96676f755fa6e5614b76d4c04076908b63ba8bdb356cec9e176a94f5f20ff52e0ce520 (by decide +kernel)
  have h := advance (base := 3067) (i := 627) hp h 0xc5cc22de1446e67e09ba5e3ae6d1c61c96d986b6f46f26f70a75c631c28a5d0ce7bb4e52a6ebf6991bad35e8167e33cd6671c871037a38187c4b7bd055f561e6ece567c99a74c3e05ef52e5285205435390ec7366139637cb3cf9a742519cbb76443f93fa42b99db978d772b40a955 (by decide +kernel)
  have h := advance (base := 3067) (i := 628) hp h 0xce9de1e6fc39cb1c4ac6f5433e1b18a79981636a09c51c0fc2cc8899d553c2bc366591b71340e15305245ec5c375a6f39d58b937d2fa34d29b7536dc866 (by decide +kernel)
  have h := advance (base := 3067) (i := 629) hp h 0xce9e70c22de1e6fc39b88ce0cedc4ac6fb433e1b18a79be2a09c5199992fc88c8599dc87c1dc9852bc36536c1e51d6215e37f274037d25e34d2261f161b5d35c87076d76ea6e68ee8677e17525f229b2fa2cab72be8b802d32878f548f47da65 (by decide +kernel)
  have h := advance (base := 3067) (i := 630) hp h 0x86f86775b34d37d (by decide +kernel)
  have h := advance (base := 3067) (i := 631) hp h 0x37db00c6f34dbe261bb7515e19c379b06546c9d826 (by decide +kernel)
  have h := advance (base := 3067) (i := 632) hp h 0x7d8b89bf3be8b687d9b8c7f59db (by decide +kernel)
  have h := advance (base := 3067) (i := 633) hp h 0xf174c0efe6fe71ccdc22de1536ca9ce3ce577acedc49c6fcc3ce0bc88d6c51c2cbe2a794e25d8b41c36a1e72272044b621c1ec1f5e374de726d75c85c51f11e225e243a420dac92c4cb5516480722a9c7e73870e7461b8e8da55d0414b7071ab75be63aab773524bca444a9 (by decide +kernel)
  have h := advance (base := 3067) (i := 634) hp h 0xc22de1e6fce0bc8c4ab413e144b999ca9e757535ef8e834d52e52b5d07aac857022bb335a21 (by decide +kernel)
  have h := advance (base := 3067) (i := 635) hp h 0xccde6fe71de1cedc49c4ac6fbc8c483e1be2999c87536e7651d519525c986d9242940861335abf34d61b7d8b89bf3be8b5398b9c50e815c (by decide +kernel)
  have h := advance (base := 3067) (i := 636) hp h 0x41419c66a28024518086a866c283c6c39c3226cc40ca2ca9ce3de16d7d0bc5168de6f8d5ae4c85c98243cedc49c6fc3652b51d58bc48be25f25c8b51754addbf3be8b53b68ad0cebb064c58724a95b7a7f02d1f401873625a (by decide +kernel)
  have h := advance (base := 3067) (i := 637) hp h 0xd0b860e6fe71e77c22de16d7c2ca0ac85cd1ca9cb1c49c6fcc3497866ce0bc8b18be4be2a79a1652b8d6c48b41876c365f27540f50c151d7227205c8c831f125e66686ac1e254243ae43cc5e33e9b51be60da0d958cb6a0d0ad154ec821a4e78b77b75adfb007338705b702d018 (by decide +kernel)
  have h := advance (base := 3067) (i := 638) hp h 0xa21b70c5034b497b89a632bb115be6cedbdbc2cc8852bb77c2b6ea5f24bc60629b4a92e7ad81297b86edc127926012e52d3312b80b72be8 (by decide +kernel)
  have h := advance (base := 3067) (i := 639) hp h 0xe7a7262452265d30b410852b7885f22ca29b (by decide +kernel)
  have h := advance (base := 3067) (i := 640) hp h 0xb004bab89a634f9ca9ce3cbe75b1674a29b26f4cc0e7bac3a284257026e6c4f5d3c88ad822677a4a94e81ec5f8a6b531ad0cebb064c516aa8213b (by decide +kernel)
  have h := advance (base := 3067) (i := 641) hp h 0x52b52900352e5310f426c9ffc857750a713bde126e57517115ca810891598f331db4105034b32fc4ac6fcc31a9c364e2be25d8849621ae61087bbbca98be713e15e9999e7ca8513d0ae1f82525df0d39611b165254c15716ab06cebad0a6b1ec2265d30b4 (by decide +kernel)
  have h := advance (base := 3067) (i := 642) hp h 0x5d85c2bed53a61b34be7cbf3b754fbbe8414a83b53e7d5f877ac886e62ca29b2852e029435f601b06883ceb5f2752c39ad0792b68c1266a06b05863618f103 (by decide +kernel)
  have h := advance (base := 3067) (i := 643) hp h 0xe6fc22de1cb1cedc49c4ac6fcc3ce0bc8be2b18c483e1b41999c5144bc8799dccf536c36621e7986fe779b6e71be4ce3e7e51d519525c986e36dc24288b89129b940c85c2b2c02ca52b606898932a6912d0e898a4c54a9ad8c4f41d42598bbf3be8 (by decide +kernel)
  have h := advance (base := 3067) (i := 644) hp h 0x52a5300aa1f12450f55db0c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 645) hp h 0xde1b6fb5ee6fe805ee5fa75a2ca29b2852e06dc6ec8665a1c398a3cac04758e35f7710790151d424568dc9858b (by decide +kernel)
  have h := advance (base := 3067) (i := 646) hp h 0x414c22de1cb1cedc49c6fc51999ce0be2543c48b18a7999dca9b41636c365ce44bc0fccf5536e388bc85cc3d8dac3335bf334dbe8708b53338e81ccd9bb9c535ea4d8e7b8c7535ec52d53012518fb68ceea7f1381bb65b (by decide +kernel)
  have h := advance (base := 3067) (i := 647) hp h 0xccd6d9c22de1c49c6f67b51abe28d6a795ceb75c36b00b8987075a7d85398e670834d335b70be6b774bc4a95ec52d530795134a4417535262f3aa (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section648 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 648, Sat v (unpack (saved i))) :
    ∀ i < 672, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 648) hp h 0x52a53075b1341ad754add64f00c5b702d (by decide +kernel)
  have h := advance (base := 3067) (i := 649) hp h 0xc22de1999cb1cedc49c6fc51ce0ca9543b18be2a7999db415ce636c3644b70fcb5ccf6e389188bc2bc856f3e828dc788b75b00a63b8968221d21e912e839b61e9e845fe6078ca5ee75a8706dc59329b2cab70be62e7b774bc4a9ad8592cac8a36ec2e52d3b80be8312b72 (by decide +kernel)
  have h := advance (base := 3067) (i := 650) hp h 0xa63b896362bb9b2bfca218cb6aac0bd70089a82be605053ca874bc4a9ad8c4f42559d19a171 (by decide +kernel)
  have h := advance (base := 3067) (i := 651) hp h 0x9b6bebcb1cedc6fc3b708543ccfe86bf3a854fbbe8a83d707e72171f8 (by decide +kernel)
  have h := advance (base := 3067) (i := 652) hp h 0xc22de1cb1c6fb5ece0543b18be2b4163644bcb5ccfe856d75c35c6c888888b8b55999ca95ce5c92bba21e87867db734d335 (by decide +kernel)
  have h := advance (base := 3067) (i := 653) hp h 0x86786fc6f7db539da5414b75b0028e6229ec16b1759d962f3aa3529584a94c5b70 (by decide +kernel)
  have h := advance (base := 3067) (i := 654) hp h 0xb89b007109b2cc05ac709add02764f00c (by decide +kernel)
  have h := advance (base := 3067) (i := 655) hp h 0x707b6fc39ccdc32ce9c40cd8ca226cca9c50ce0e7fe6f5ce7029cab41cedc6f52451aabfb18be29810e11ade8abf3be8a8367d15dd70c886e62caad0cebb06294 (by decide +kernel)
  have h := advance (base := 3067) (i := 656) hp h 0x1c78ea7088ecc3bbf6cdccedc49c6fc4fccfc47c6cce0be8c489814313ed26c99dbd6b41b532640e19ac328c365e71adce55c5b5ee7fe70e8ab75414cc08f32852ca6e6c889b3b8ca0d (by decide +kernel)
  have h := advance (base := 3067) (i := 657) hp h 0xc22de1ce0bc8b41e7fe6f44bcedc4ac6fcb1ccfc473e14e2be298154399d636c36cb5e70b18e8851c52051a00252471572b6d70e195686f18f99aca97025641adc92e899b6e8ab75bf3414be8b68e8ce8b (by decide +kernel)
  have h := advance (base := 3067) (i := 658) hp h 0xbcd4b9c3bbf6be2bad4b7ccfbd0c6f9c2ad472ebc224fae71eb3d05c642b6e389a (by decide +kernel)
  have h := advance (base := 3067) (i := 659) hp h 0x34b7dc9b772ec3ba6336e24fcdbcecccfc47c6cce71ebce0bdb26c4945c6de1e8dbc36e3bd6b99971b5e89689888fce52bc4253c6a1e74cc4fadd403ad815b89c0db52152a5f978178e40841b4e8bca (by decide +kernel)
  have h := advance (base := 3067) (i := 660) hp h 0x898c3b425427c47c4f88fad8785412 (by decide +kernel)
  have h := advance (base := 3067) (i := 661) hp h 0x27f752c3b7079cb52acecccf51c70f5f92107877765dd732e8eb14e8fc6fbe6bcfe906e35c61eb214add7e025561a1ed53c60b16f12b (by decide +kernel)
  have h := advance (base := 3067) (i := 662) hp h 0xc3bcdbcecccfc47c6cb146e35190a174bde1e8dbd6bc9a215d32241eb0a752e5f877e788425c4f895892408ad84124e8433bca78c41b89f (by decide +kernel)
  have h := advance (base := 3067) (i := 663) hp h 0xc3bcdbc6c85fde1e8dbd6b5e2bce926e45a58985c20223c6521007add0db61b15b (by decide +kernel)
  have h := advance (base := 3067) (i := 664) hp h 0xc22de1e8dc3bce0b6f971a5dafbb5ecec75cce5bdb27099bc25e93a282ca897787a246e410a109bca5c254411c52164154c0db19b1a80de64b97aced2e03f04e8a44c4f (by decide +kernel)
  have h := advance (base := 3067) (i := 665) hp h 0xc22de1e8dc3bce01feb6fbc9a5dafb4abb5ec47c6ccb0b418d5ce5493c36c3270186074c86f270e91ccfe94bcd4b9b2bbf6be2bad4b7bd0c6f9c2ad4bc2ae77dc61a61262314815754454c63264164b3d083a1a842b12b52e5f55f82a378a2cc (by decide +kernel)
  have h := advance (base := 3067) (i := 666) hp h 0xbcdaff4b9c3bbf6be24b7c6cc6ebd0c6f44db1634b7162241dc6e466f5c255b5d95690ca07d1a816f64b6bf09a7e061a62353c15754c (by decide +kernel)
  have h := advance (base := 3067) (i := 667) hp h 0x51952151bc3b708cdbcecc471feb14bdb8d5874c361c66d870fe95e8d8fd00762361b15715b54caddada64e1ae41c0de3f097a (by decide +kernel)
  have h := advance (base := 3067) (i := 668) hp h 0x6e4866c3b5c21c4cec5d95ceb1466f5a56dc0ca1a870855b569022e9754d16f53c61a7e08ef84d06307d (by decide +kernel)
  have h := advance (base := 3067) (i := 669) hp h 0xc3bc22de1e8dcecc6cce01febd6b5e4abb41ce5c3270199b86020127f202270c25e95a21940e96bdbb14e986e76eb1dc214224716adabca41c3f0bd4be8ced9e78a6280 (by decide +kernel)
  have h := advance (base := 3067) (i := 670) hp h 0x1e8a59a55c54ce73c39cdba2c56a5d3c71ebadd214 (by decide +kernel)
  have h := advance (base := 3067) (i := 671) hp h 0x7fb7fd14abda4f9856bb35957bece75979cf9cd165c57c7ec5680ae0cbca (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section672 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 672, Sat v (unpack (saved i))) :
    ∀ i < 696, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 672) hp h 0xc3628a86e70e6f26d8c2270020421a67455d56d (by decide +kernel)
  have h := advance (base := 3067) (i := 673) hp h 0x539cecc22de1e8d971bc94ab4ad613ce01fe1437be9f92015439fdba84837e42158bc7c02b73004af5957cb9a783b060bafbdd4273d47e821801d080e9cce7bb3b91266bcabb0bd4bd0263b9756f697011 (by decide +kernel)
  have h := advance (base := 3067) (i := 674) hp h 0x52ac22e8d8efa5dc326e96e76e3b94476a21e9d61a15b15a61212b0ac60b6058c42f4133bb3049b91661bcb1bd153acc2d1302308bd4bbabac (by decide +kernel)
  have h := advance (base := 3067) (i := 675) hp h 0x212211c22e8d9715c6b941da9096e7a15a21c38e9be9e53b5215236120db15014814cac35440d864196a19bce70e49cd984c7e (by decide +kernel)
  have h := advance (base := 3067) (i := 676) hp h 0x52153b9be2839714f9afbba80db61229115b15061d9c2285483ac38982ca418c569cdce7bb3b91bca41cbb03f0bd4 (by decide +kernel)
  have h := advance (base := 3067) (i := 677) hp h 0x3f5834a2154763c82b99d14b61353915b115 (by decide +kernel)
  have h := advance (base := 3067) (i := 678) hp h 0xcd7b92e8dcbfb94bb8bcc776ea17878983f64279353d01d8ae78c4285304 (by decide +kernel)
  have h := advance (base := 3067) (i := 679) hp h 0xcbf88d88bc22de1e8d9be28326e856a5dce5a4974c2829ecea052a5f9776ea2bb3ce72f49cf9cd605c57c7ec5612be0c15bbca53980a620165 (by decide +kernel)
  have h := advance (base := 3067) (i := 680) hp h 0x7fb856bb3ce7c369cf9cd16014ac57c7ec561657bee0c80abca (by decide +kernel)
  have h := advance (base := 3067) (i := 681) hp h 0xba8a49b48c22de1e8de998e9212b5eafb2829b5211b99ce59ec28fb9490974cea4270e9aadd283ea3e9f (by decide +kernel)
  have h := advance (base := 3067) (i := 682) hp h 0xe998e9212c22de1e8d9b5b99c1fce0ba2b945d9b5ece5c3274c27f270e9a5c6ea58ef3c63c79f9c566e39cd898ce7bb396a7e015a0d80c752193952a3f55f9787 (by decide +kernel)
  have h := advance (base := 3067) (i := 683) hp h 0x61cc22c32860c7e613ce03438719cd14b318ce799d9a07cf40e3fb3c9bbaae1 (by decide +kernel)
  have h := advance (base := 3067) (i := 684) hp h 0xd80c7cbf88b496755521936ce526c52ac38860de15f99a01c478b7874108d63f542abb3ae1bec3c9bc340e (by decide +kernel)
  have h := advance (base := 3067) (i := 685) hp h 0xc22de1e99e8dce09b58e9212211ca2b94b99c1f90d909b895d992fce5c3299b74c27f270e9a5c6ea63c3b41b439f79bcc54b6fbeebec6e39cb49e96dbbebc4896ce7bf0bc5ea815aea77ffbbaae13c93f0bd4bf2bc0805 (by decide +kernel)
  have h := advance (base := 3067) (i := 686) hp h 0xc47b94bb8adf3c69f95f878889789b3f53fbbb3bbabeeae1bc43c940e (by decide +kernel)
  have h := advance (base := 3067) (i := 687) hp h 0xc0677e82b8665c210c6e47b18873043d0285ae7 (by decide +kernel)
  have h := advance (base := 3067) (i := 688) hp h 0x1dececab3ce01fec7e9f7cd09fb26dc88c3bc5120b8d6205ba544bb9fce5279b99bda201e8d9a026ee9a8f9bcb6f7ce7bb8bb4eaab929bebccbabbc5410215ae73d06b557d57f099acc2d1302bd4bacbba04b7b1308 (by decide +kernel)
  have h := advance (base := 3067) (i := 689) hp h 0xc22de1e99e8dce01fe9b68e8212ca2b99b94c1fb8992fce5c3270186027f270ea951ce9a5c26e46f20a76f71da28a52ece7494bb8490bbea15c388d69a0eaa9bc9beba3ba8babbb3bc3bc5b91b9240e410bcabccb9ceab5f85fdeac2667460410a97b08c41f230b302bd4bb04833cf9c26b557d57f099 (by decide +kernel)
  have h := advance (base := 3067) (i := 690) hp h 0x5f52a3e5e (by decide +kernel)
  have h := advance (base := 3067) (i := 691) hp h 0xc06cbf9fd1fec6e74bce07be701c3bde1e8d6134fab7c61d85615a9fb6b557dae157f2141eb15b12b0db09a06703ee9cce7bb7eae52e51c5c60ac6e98c62cf306 (by decide +kernel)
  have h := advance (base := 3067) (i := 692) hp h 0xc857767fede14d73cd4fa4e2c569cdce7bb7bb33f990899da1714b78110d6139397b061d2038c615a67c0ac67e6e42121da (by decide +kernel)
  have h := advance (base := 3067) (i := 693) hp h 0xbb7499bbac6e1cf77ac065f95069e3ce53902b632085fde1e8d74c4fabadbf65efbb39c2bc6b92bccae73068c60ac6e48873d04137841da (by decide +kernel)
  have h := advance (base := 3067) (i := 694) hp h 0xc22de1e8dce01feeadb474fa4f64699718564aba5db5ebca4b0bcdce54afbadbf6c3274c8602019c2bd027f270e999b5211212b9790b4d7b2b355ea4eafeb00f05f961361d15a5f552a2a3eb1ce79cf9cd161c57c56552424e0c0672cc6a708c (by decide +kernel)
  have h := advance (base := 3067) (i := 695) hp h 0x9c23cd70b8ce701 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section696 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 696, Sat v (unpack (saved i))) :
    ∀ i < 720, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 696) hp h 0xce7cd1c50c06c22de1eb2e8d26e9cf9cd9cb759ce5ce01c7c57c7ec56c540f03c9eb33c36138ad9feba2282e0c9714189ecbcaa2491511421c0db70e5d00b3521539 (by decide +kernel)
  have h := advance (base := 3067) (i := 697) hp h 0xcec304b917b1bca4b010cbb04af82bbd4bd03f0b973fc (by decide +kernel)
  have h := advance (base := 3067) (i := 698) hp h 0x99b74cc22de1eb2e8d0f04abce0483bad1c7613bcdb418aa4682824789ec8f435b285eb4bb3eb5b949b561b8ea8ec0b3cedc4f7014253f0788bd42cabe8940bca207915 (by decide +kernel)
  have h := advance (base := 3067) (i := 699) hp h 0xc50aa7820b5eba2989bd6490ca9c87cccc11cb49bcc6ceb270ac3b5ce9b615ab9961cbbe536bf0520526bc50ce0e795715d4559c2 (by decide +kernel)
  have h := advance (base := 3067) (i := 700) hp h 0xc22de1eb2e8dce0ba24f8becbd61c7eb73c3c6c8a5ce5c54c3b28099b9bc70a7019b6b999e58f13c93f0bd4bf2bc0409910939203 (by decide +kernel)
  have h := advance (base := 3067) (i := 701) hp h 0xbb31c7200c32ce0c7ace7866b41c369cd9cf85f8aac7ec56c57e8d282eb34188569ec923e0cbca80a91516521c62070e6125d00b314c539e3f150abf (by decide +kernel)
  have h := advance (base := 3067) (i := 702) hp h 0x56168067e31c67b8d68d5205c49c51c471e8ce56f78bf8d46fa6fc0ac6fb3f0c44c0d14c2df3cfb8e61211ea7c62953b9ea54352d0fe60b74b7a6e8dde19a4860b996d996d287eb82f8a73b9182bbca05dbb007fbc656f4112637d620e (by decide +kernel)
  have h := advance (base := 3067) (i := 703) hp h 0xc22eb8eb2e8dde1eb79714aba5d200483baebadb50ce5bcec3299bb9427f9e1eb99087fbcd7493b92b912f2851bccbca4b0488bb04a04afbd4bd0bc63f0b973fcc389359a24133d0ae7eb68f52873022853048c6eba67c7005d25d80c612860b52c07606555812f (by decide +kernel)
  have h := advance (base := 3067) (i := 704) hp h 0xc4fc22eb8eb2e8dde1eb7ce09714abb411c7ce58ee8a8c329be28027f8ec9b544b200eb9cd7b92b91494bccbcab9c408ebbeb39c270b7018d799d9353f9bb89e1bab908bc55d25d8723410ae73d08ce (by decide +kernel)
  have h := advance (base := 3067) (i := 705) hp h 0xcedc6fbe8be2bd4 (by decide +kernel)
  have h := advance (base := 3067) (i := 706) hp h 0x512c22ebceb8eb2e8deb7ce0c574abb411c7ce5bcd8eeba5c3299b9be27f3f04769cfebdbd4ce78ea8a6bb0bacbb49b5280483bbab949c23fd9369e1ab39087fb14b20361370161d0b3 (by decide +kernel)
  have h := advance (base := 3067) (i := 707) hp h 0xc22ebceb8eb2e8dde1eb7ce03e7c57b41ce5ba5c3299b27f3f09cfebdce7bb4ebebadbf6bd01c78a62808ee8ea9b5b979e39087fbeb39c29beba8bb73f9ab414b61361d0b37010b2203722 (by decide +kernel)
  have h := advance (base := 3067) (i := 708) hp h 0xc22e8dde1ce0eb7ce5c3299a27fc42b8c4aaebf513bcabcdebcc5742541d9cf9a7ce7eb8bb3b41b91a46eb29409b52829ec80a91514f61361b0b3701207 (by decide +kernel)
  have h := advance (base := 3067) (i := 709) hp h 0xcdbcecc6c520ce0c7abd6b41a5db5e84c1eb2f2ce56f367c5c185fec074c0f453961320914f1511a854d06307891280a (by decide +kernel)
  have h := advance (base := 3067) (i := 710) hp h 0xa5db5ebb3c13ce5ce770175986e9cd28a74bc56c2bec026b418c29d7b5ef6d91c68375746005d0578107519091543060 (by decide +kernel)
  have h := advance (base := 3067) (i := 711) hp h 0x3c93fc4ae3f6c3bb90a989f7c7bb97b98424a5442a5091e86f31e73f12128c73052c1a09ce50726c17df6912531ec2fda6aa6fbf0433b0f9dd6da85fec09acd7b20c57470157a5d00905195396131541ac54f062844 (by decide +kernel)
  have h := advance (base := 3067) (i := 712) hp h 0x86069999a99b74c70120167cec0c22e8dde16d91c6083c420f45d02028fdce0bca4fbb8c5c651903d75c539613071561ec1b91b9472cec2ba2b6f3c39a5c54bc08f7ce7a541e8205c387cf56993607cec33ed431a6b9ac1ec1542511ac84854f062 (by decide +kernel)
  have h := advance (base := 3067) (i := 713) hp h 0x5ef60686f869ccd325c5a76a75d75e76112dccc880347875e8dde1b8c820b5e18fbeeb674fe2fda6f38a35a392448b97b6550f382b8f9de (by decide +kernel)
  have h := advance (base := 3067) (i := 714) hp h 0xec0e8dde1b5e6d2820ca2bd6ba2b22c04c11b89c6ca54c3b6f31e815a6d721286986f9d58bea09c88c855c35d0df2718916ec552b5200ce731951bbb49b9604c435a9d9388 (by decide +kernel)
  have h := advance (base := 3067) (i := 715) hp h 0xce731951960bbb (by decide +kernel)
  have h := advance (base := 3067) (i := 716) hp h 0x6d986986fcefc5a6e45c32709d9b92ce5388bb335a4fe448ec752052b5ef0fe875392b97b6550fb8f9de382880768 (by decide +kernel)
  have h := advance (base := 3067) (i := 717) hp h 0xe8dde1b5eb60ca24fbbd6b89c6c92f451b97a3dc1fc981e25c551dcf675a76db28448b8f9deb65382 (by decide +kernel)
  have h := advance (base := 3067) (i := 718) hp h 0x51ae8dce75cebba70f902388392760cf62dba4b35a70a (by decide +kernel)
  have h := advance (base := 3067) (i := 719) hp h 0xec64c1ec0e8db5e8204aabd6ba2b22c1182892f8b9c6cc1fc982bdc3b212c88c8515ab67ec86d71ce87bec9bbaeca51d5365c56218a97f5a4b38835a61c (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section720 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 720, Sat v (unpack (saved i))) :
    ∀ i < 744, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 720) hp h 0xec0e8dde1ccdca2bca4fbb89ec4c87ce5c50c5149099dbc0c36b5ebd6b6fc6c3de92fc1fc98b68ec6ecbb8c4c434749ba3d1e2a696f56d95c587251d75acf6 (by decide +kernel)
  have h := advance (base := 3067) (i := 721) hp h 0xb91451b97450c7bec0c22e8dde1ca9700aecbb386099aaa774c86fba2b6f6d9c425efb8c9d99519a58df42a3e63fbbd099dba18d993e20390c9df0ff0ce73525320c2209ac5d143352052e0a71eca6a (by decide +kernel)
  have h := advance (base := 3067) (i := 722) hp h 0x51b52e0a712b1eb0d124f5df (by decide +kernel)
  have h := advance (base := 3067) (i := 723) hp h 0xceec0c22e8dde1a5dbc95efc87954ce0860699c6f8e9b416d908398195a44b03d0d15d0151eceabc52441d0e1c4f1549589ac412433 (by decide +kernel)
  have h := advance (base := 3067) (i := 724) hp h 0xec026bc22e8dde1ca9700ce086069974c8676d90830f45ef0471074d2ecdc47c6c99dbd6b41a5d95a84cece54353961314d8d9ecf5205d49159ec08806006383754dabc1a8151 (by decide +kernel)
  have h := advance (base := 3067) (i := 725) hp h 0xbb3b21ec026be8dc6c8878866e3ce7c50cd5a5d6eb7599cd9cf28ace58a55efc7ec56c576056f2d7b600e0c41812b1eb574107b249438372375780c90915d8060519543 (by decide +kernel)
  have h := advance (base := 3067) (i := 726) hp h 0x520eccc22e8dde1ca9700ce0bca86069999a5d15d25d4ed01c4c42c6ec88b8cb9172c26e9d9220251b99915ed1ba22533c30cfc5454fbc08489100629e5087 (by decide +kernel)
  have h := advance (base := 3067) (i := 727) hp h 0x253ec0c22de1ca970020cce086099a74c9ac3c31c4c425ef431c54c88b8c52e3fc26e9d9c389cb220ce70b6a5653a12861214c (by decide +kernel)
  have h := advance (base := 3067) (i := 728) hp h 0xeccec0c22e8dde1ca91ffbca86074ced06d91c45efc6ec88b9126eed251952e5e05d8ed3ba2a5dbb312bce70c99cd943c56418 (by decide +kernel)
  have h := advance (base := 3067) (i := 729) hp h 0xd173112bba2a5d (by decide +kernel)
  have h := advance (base := 3067) (i := 730) hp h 0x52e52b00bec026be8dde1c6e4fbc8577564a26eed595a95d3c3b413c7c54beec569cbbc4ce7bbaa5695f1283c90ce3f0956a6f1aa130 (by decide +kernel)
  have h := advance (base := 3067) (i := 731) hp h 0x95ac870f10f0ec026bde199ac85775c4226e3c3b41b8cc549899d936d0e7ce7154bba95f3c94319ac (by decide +kernel)
  have h := advance (base := 3067) (i := 732) hp h 0xec0e8dde1bcaed4eccca98606995b299b74c1c408302e0f45efc8803d26e9d3ed0c6eb91ed6526539613ed70d1731168ba2620bb3ce7 (by decide +kernel)
  have h := advance (base := 3067) (i := 733) hp h 0xd1731ed8ec026be8dde1c6eba5b60afda5d24ece512b0ce860d7b74c0ff87186b6a70f45ef9e352e60517053928a054613ce7662151bb41bd9a7b920d3bcc96196535e3d0390427bb8 (by decide +kernel)
  have h := advance (base := 3067) (i := 734) hp h 0x5ce03a5d15d251bec0c22083ca91ff61390803d0c09e354308705d82bab47c740a3f29de222267745040 (by decide +kernel)
  have h := advance (base := 3067) (i := 735) hp h 0x520ed8ec026bc22e8dde186069999b74c99cc6ecd74cf843afdcf58716d90830f45efced5c6047539b991e8107613543eda70070f2025d9205c387c73fc93b40140a3f06453f20cb0c514b7fb9e30870625500d27452671eea71bf6bb0a6d4831ed258 (by decide +kernel)
  have h := advance (base := 3067) (i := 736) hp h 0xed8ec0c22e8dde1c6ea56bb4b60b92ce5bcc8605b299b74cb9e6d91c65efed999cedb51952e5d05e11287011ff5d80c62039353fcab43f08d740a3f20a79089e303100e6601c0131a71bf6bb04832581eda6d (by decide +kernel)
  have h := advance (base := 3067) (i := 737) hp h 0x9cf9cdc57c7ec56e0c (by decide +kernel)
  have h := advance (base := 3067) (i := 738) hp h 0xc6eed8ec026be8dde144bba5b60afdba2ce5860d7b8716a7eddce7edc (by decide +kernel)
  have h := advance (base := 3067) (i := 739) hp h 0xc4f3cfbb0bd0bc6b9784a9581a872b12b52052e (by decide +kernel)
  have h := advance (base := 3067) (i := 740) hp h 0x520528ed8ec026bde186099b74c3f00d11c50f45efebdc125395ffb9c613107ab714d1515430ce95540a9a7425bcd991bf60ecbd019c42b644 (by decide +kernel)
  have h := advance (base := 3067) (i := 741) hp h 0xed8ec026bc22e8dde1860d7b5b299b74c99ac7b6a702e5efc42cf5490b8d75a4a01c65d07011ff5d8edf3fd3f0ebd9dc72299d2038d790cee052e00b12b64b0d11a85e1b97b98bd0bf6bb0bcd483b945092587fca6f2211300b61be53a663055 (by decide +kernel)
  have h := advance (base := 3067) (i := 742) hp h 0x3f0ed8ec0e8dde1520c870f1bd6ebd6997564ab72e24fb97b98843bd0bf6bb0993bcd4833605ebb945093939e1a6f0870625500d22581ed (by decide +kernel)
  have h := advance (base := 3067) (i := 743) hp h 0xed8ec0c22e8dde1ba5ba24b0afd4aba5d4afedec7b4d04904a0b60ce586069999b74c6d986b0830f45ef31cee151903d5c65391eb613ee2c4f3cf963bb0bd0bc6b9784ac471a812b16860b6258c0ebdbd4b9cbad4082587c72218d55d1700 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section744 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 744, Sat v (unpack (saved i))) :
    ∀ i < 768, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 744) hp h 0x5205395d16137005cd7d61fd20e (by decide +kernel)
  have h := advance (base := 3067) (i := 745) hp h 0xed8ec0c22de1ee3731253ce03c3b43b413c9c54bd8501bf2bec9c084ec6cb97bd47df1ac3fc15dc51c3831cce586074c99b99a6d95efa10c4226eb8db8c9d9edd4a0220ce7bc6a5491da8e9a49a241193fee451952e5d81280c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 746) hp h 0x544c6ec80148c3b49acccce5931c1f54a52b5efc98155342352392a441e20fe8756d75c551d (by decide +kernel)
  have h := advance (base := 3067) (i := 747) hp h 0xed8ec0c22e8dde1ce0ca2ee5c57ee3b41b43731bd6bec501bf2c6cb80b97b8bbd4bc6c3b3f099bc87ce5820a0bc11c9dc88c8515aee65395205c36d9931c1f6181ce342352392a44760cf6 (by decide +kernel)
  have h := advance (base := 3067) (i := 748) hp h 0x52072cee7ed8ec0c22e8dde1c5ac3b732734ce0b41b43813beca81501bf254395fb8bb97bd43c99203f0c5723699b638bc6ce5c11cb2a0bcf549bc884c40cf54fca95ce70f9026d4242c1f15a5395c36d9c0407e06256a84a56221207335238a62587316b75a13acf6532794047 (by decide +kernel)
  have h := advance (base := 3067) (i := 749) hp h 0x3d5ddee7ed8ec0c22e8dde1cc8ccdce0cf508321070f69a699ce5b6295bb41b43becbf2b805ce8e4 (by decide +kernel)
  have h := advance (base := 3067) (i := 750) hp h 0xc87cccce5c6ecad536ee8de1b62c50820ce0ee995bcf549bc1151a526b41b43ec74c46d7bec989bf235a86f0e7bd49d916b38a625 (by decide +kernel)
  have h := advance (base := 3067) (i := 751) hp h 0xc6eee7ed8ec026bc22e8dde1ce0ee8ee951a52651e51c6d786b8691c5c128a531ccf65ef5ff1075430f4539eea99a701613c421c4b8cc884aa26eed7eddce7bbb499494bb4960b9294f3c9bcc0ce14d0ffab49e393582b7fb72305c62b40e662bc31bdbf60d3bc69653a3361 (by decide +kernel)
  have h := advance (base := 3067) (i := 752) hp h 0xcbd451ee7ed8ec0c22e8dde1c870f1c7bcecc6ccb0ce07be99b5ef490bd8bd6b4c3c9b43a5dbe03f0732bd4ebdee972bbad991bdb955736bc29653d042b97f0df12b15152eac25435286440ec19c (by decide +kernel)
  have h := advance (base := 3067) (i := 753) hp h 0xc870f10f0eebee7ed8ec026bc22e8dde15e052852499a7761430bfc42543236b8c4aaeec95f501bd04d0bf6bb0993bcd3cf0ee9463fd64219dac41510df97ececab394f14d0ce (by decide +kernel)
  have h := advance (base := 3067) (i := 754) hp h 0xeebee7ed8c22de1732ce0b41b43bd6501c6cb97 (by decide +kernel)
  have h := advance (base := 3067) (i := 755) hp h 0xc87eeeed8e8dee999ac42b8d4afeed (by decide +kernel)
  have h := advance (base := 3067) (i := 756) hp h 0x95f960cad501ce04b0bcbb434af502959bd0b62bc7bb0ce54836137e3539 (by decide +kernel)
  have h := advance (base := 3067) (i := 757) hp h 0xee7ed8ec0c22e8dce0eebeefeeeee951a6d786b867ef0451c6c7dabd8539b4361395bce5b62 (by decide +kernel)
  have h := advance (base := 3067) (i := 758) hp h 0xc7b451ef1ee7ed8ec0c22e8dde1cf5c6cccdce0621bd8bd63c9157b43a5d54c95bb62ce574c99b5ef3f052eebd64b1a812b (by decide +kernel)
  have h := advance (base := 3067) (i := 759) hp h 0x74c99bc6eef1ee7ed8ec0c22de17555efce021352e8606d95195d05e07011c4c8826e9cfce7a56bba12895f0ce3c994f3f0bb4bb3bf2becbd4 (by decide +kernel)
  have h := advance (base := 3067) (i := 760) hp h 0xcadef1ed8ec0e8dde1ce0536ca2b4c3c9b8bc57ef2c6eef3ce5b62c50b93bb4bb3bf2becbc6820c11a0bc85b80c9dee6 (by decide +kernel)
  have h := advance (base := 3067) (i := 761) hp h 0xcadef1ee7ed8ec0e8dde1ce0536ef495f9c05014f8afdb434b04ab62395b4afbd0b7fbf6bb07d2bcd95d7e1ccd15754c64e1aeb6261d96031e3cf509ce599b3f074ca6f13052e5ef (by decide +kernel)
  have h := advance (base := 3067) (i := 762) hp h 0xef5ef1ee7ed80f10f0c85ec026b776c2261253ae8dde1c8726e9d3168d0b6d95195e05b299ac42b8c9d916b0d39619633cd3cfc56c579cd1630ce99b3f0ebd9dc16def302e00b64b1aa1a89569504d5 (by decide +kernel)
  have h := advance (base := 3067) (i := 763) hp h 0xef6ccc95fce7501bd0bb4b7fbf6be8bcdced95d44d73225751f24a5dcc97921a9974b61214553a0391630f767c0ce2915cf94f2dd0b6cec8a621fa760a51ef5c8 (by decide +kernel)
  have h := advance (base := 3067) (i := 764) hp h 0xef6cccc7b4abafbbb3369bd84b04afef7451cdbce074b612145b41b4c52953a0057329bda771680f72912dd6011228aa0a521357d09303d5c85d01ef0b621f (by decide +kernel)
  have h := advance (base := 3067) (i := 765) hp h 0xbd64f8c6c501b97 (by decide +kernel)
  have h := advance (base := 3067) (i := 766) hp h 0xef6ccc5e05e15df5207f3623259258bcd03953f67c5cf0b60bd22121f22fb0c23723a3cfa9eb533f074bcf452977ccd1a122c23692ed16360311e1e11efa76ceca3bbb4ba5bf2253b10220387 (by decide +kernel)
  have h := advance (base := 3067) (i := 767) hp h 0x5290f76032982ed (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section768 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 768, Sat v (unpack (saved i))) :
    ∀ i < 792, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 768) hp h 0xef6ccc53b53acecb917ff1681637f1b989090d1c0d11e4b08154af4bfab1efa51b70f001562077906efb74bc33a9eab363282d05d (by decide +kernel)
  have h := advance (base := 3067) (i := 769) hp h 0xa3db97451ef9c7bbd0bb3b7fbf6bb042ebcd483b9496aef7efc61761233e6bdc33a9e39304cab39e17fc632938a18057c0d07b08b0d868a6a7521c1cc2acbf1cf28c5c46da (by decide +kernel)
  have h := advance (base := 3067) (i := 770) hp h 0xef6ccccdbcecc6c7f362316852074b53d0391a80f767c2915cf2dd0bc0b621f5df03c64bc6f25122a1e11efa76a74bcdb21be2 (by decide +kernel)
  have h := advance (base := 3067) (i := 771) hp h 0xef6cccc32c7bcf5ef9bb3afb4abbd84ad4b04afefdcdb5b174b9956125b452953a1680f71a82912dd601ef80d1efe51b70070f8d45aa90216b125a4f3cf3f0ebd9b764b8e800b028 (by decide +kernel)
  have h := advance (base := 3067) (i := 772) hp h 0xef6cdbc6c168ce074bbd65290f7b41291a462dd122601 (by decide +kernel)
  have h := advance (base := 3067) (i := 773) hp h 0xef6cccc7b36970f163c0df00a3d451b9111e815bb379dba22e6a9874b7000f78d3295c42902b8c (by decide +kernel)
  have h := advance (base := 3067) (i := 774) hp h 0x8fdafb70fbd6aec (by decide +kernel)
  have h := advance (base := 3067) (i := 775) hp h 0x52151bc7beff490bcaf02f0153a612cdbcdc451b91b99bb3969bbeba30d8a98c0d815 (by decide +kernel)
  have h := advance (base := 3067) (i := 776) hp h 0xef6cccc32612ce7cecbb74d5496ce8c13cdea98b97b934605cfb488156cc9fcbb3491707c0dc03c2acbf8f412805728c5c435752e7fa6da5ed9e475276a7617639c08803583ac3973a0bbebc5bf0 (by decide +kernel)
  have h := advance (base := 3067) (i := 777) hp h 0xc8889f77bc42b8cb0743378c (by decide +kernel)
  have h := advance (base := 3067) (i := 778) hp h 0xef6cccc6cc7ba3db97451450b94369bb3a54ba2f0453a03916367cc0d11eec75cf81579d5e00b6a988a92e625374bcf45c527b2200f710eaca9d89d0a18bd0ab2ba19a34124a9f056e46e82c0a2eaaaac84c5 (by decide +kernel)
  have h := advance (base := 3067) (i := 779) hp h 0xef64fbf06b91bd6cdbce074b612b4152953aa460f71682911222dd601 (by decide +kernel)
  have h := advance (base := 3067) (i := 780) hp h 0xef6cccca2aa7c7bf03effbca4fbb89f073249d37f08feafbbd6c6caeca3db98b9721b16375ab04ac4c1c1e2529a0c5d85c50c66e493889bd03 (by decide +kernel)
  have h := advance (base := 3067) (i := 781) hp h 0xef6cccc6c324c7ba3db98b97aecb04ac470f21b16375aa0c51bc1c1e25295d85c50c66e493889bd03 (by decide +kernel)
  have h := advance (base := 3067) (i := 782) hp h 0xef6c88890894c064c1c2577b5f910a6e3dae3ea3ed3ee6eb403c4f40d8a7a1ab9fbebbf5b2aba14129a3ab27c6b90cdb79361252d53f54417963f195 (by decide +kernel)
  have h := advance (base := 3067) (i := 783) hp h 0xef6c2588c6e4109cdbc474e911cdae3ed51a5c599677ea1c54c64c3d28a411da4240d4ef9a1bb2a517c6b2d1266123ae53f179 (by decide +kernel)
  have h := advance (base := 3067) (i := 784) hp h 0xef6cccafbafd3788fdafeaa77f09d3c7b201490bbdf09b904cdbd84d3cdbc47b08cf470077e51bbd9b0bf0af0ba0aaffbdbbf5be0b03a0c (by decide +kernel)
  have h := advance (base := 3067) (i := 785) hp h 0xef6ccccdbcecc6c2dd145612a7460153a168122132a4560eb432e1bd8dae8d370051b0b621f1ef5c80a58ad8acb4cb47be0bdbbf5 (by decide +kernel)
  have h := advance (base := 3067) (i := 786) hp h 0xef6cccc2c270a0a5eda182919d8c45f0da3db98b97b90bd0ab2c3314d61211e53f6044bfab11022c22efbb2bd1b2abcda0e2a4b948d33052067008c71e251b0ab5c5 (by decide +kernel)
  have h := advance (base := 3067) (i := 787) hp h 0xb94451450c064d53f8460a18a011d910e21b0d816352153a612c133205cf386711 (by decide +kernel)
  have h := advance (base := 3067) (i := 788) hp h 0xbd1bebc7bb90451369cbf3ebbb59fcf0fbcd7f338153a612a98320471a0148c (by decide +kernel)
  have h := advance (base := 3067) (i := 789) hp h 0xaa0c6c4d0c2ccd8cad537c7b2b38887776a8b8888c96908bf08f0c057f107faa34393341 (by decide +kernel)
  have h := advance (base := 3067) (i := 790) hp h 0x612619c6c4d0cbfc33cd8cd9b97b88ab2b8ef0ca18f11bb2b56bd03204b7381 (by decide +kernel)
  have h := advance (base := 3067) (i := 791) hp h 0xef6cccc5ab90a3db97451c7bcbf0f0325b874d09699fc490369529501f0ebc088d10ac44544f10b8ef1253a7f31681630f74b718211ebd0633604bb23d22ef3ed30cb0829516b3031347b4 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section792 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 792, Sat v (unpack (saved i))) :
    ∀ i < 816, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 792) hp h 0xf0529f0ec2588c10911c54cf13cdbc6cce061253a1680f71a829164c2dddae601bd8122b43a45 (by decide +kernel)
  have h := advance (base := 3067) (i := 793) hp h 0xef6cbff14cf45f8c33cdb52fb907b4ab28c29381d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 794) hp h 0xef653a53f53bcf4c7bb974517f37ffc33aec907ab216393882dc0d0c6c0e815544633634320aa0322383bd0bb2bd1b2abcd386179b941be66300e0295ad70f21f51b2375d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 795) hp h 0xef6cccc32be1bd1bf5cdb5edc7bcbe45175275dbb59699c038632035892681a3d1c1cc0db5a0d85215c46da1cf761b5786d36739bbc2ba7a98b4850b505 (by decide +kernel)
  have h := advance (base := 3067) (i := 796) hp h 0xef64d0cd95ed50175df17b8eb56bb2320bd33864c0 (by decide +kernel)
  have h := advance (base := 3067) (i := 797) hp h 0xef6cccc325ed5f8623cf4c7b7520efc2a1467e9c3396928c544ab2938f18aa0633c0d0d85215c46da86c3653937fa9df0571cf07bc1c68b (by decide +kernel)
  have h := advance (base := 3067) (i := 798) hp h 0xef6cf4c7bb97369c33a54ab282dc0e544f16938f1952952e75a128c0d0c6633634320aa03223933839dfbd0bb2bd13868726d81cf519c1c5d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 799) hp h 0xc33cdbcd8cad3224d0ce7c06ab2b97393b88bb3c51a1882d7faf0810e10cf0c163f1538353a888bd0057320aa006f381bb28c7bcd7b1b94 (by decide +kernel)
  have h := advance (base := 3067) (i := 800) hp h 0xef6b98b90c88c7b369bb6f1ac0677b6e366e889502f1b85f6126da53a16816311410e0ab899a188c7303295b05b0a3eb3ed3f8424b94 (by decide +kernel)
  have h := advance (base := 3067) (i := 801) hp h 0xef6cccaa7f08bc7f0cf15c88c25f1ccdb74b995145cf4612529b4fc0677b10953a6e311c0f71680a554c2911a88ae2dd64c601c4d1253eb16bb05 (by decide +kernel)
  have h := advance (base := 3067) (i := 802) hp h 0xef6c88c0677a77b887b5f3e13e0b4fb21beb4f9c4a897175aff45578a1173e5b9f89d4303e73fdb0377e42b894432ab9b9a99f404 (by decide +kernel)
  have h := advance (base := 3067) (i := 803) hp h 0xef6ccc6e46e60a53e0cd2cd3a08a0ea228aebbdaa94c21254beaae6014a72c12e02e2b9aba0bef (by decide +kernel)
  have h := advance (base := 3067) (i := 804) hp h 0xef6cccaa97c28d26d8cf487f9efb8b4be61270077a500c5a53d51b0bccd25c85c522a4a38a41f1a41a7bced (by decide +kernel)
  have h := advance (base := 3067) (i := 805) hp h 0xef6ccc4f9b214f6b97be04decf474b9951001752a0bf1c47f1e529b4f77ec2b80c60612da6caacf1ff20c403e1a08b8bc4a10b9000b751b0bc5c522a8a41e4a3fa4e4e4 (by decide +kernel)
  have h := advance (base := 3067) (i := 806) hp h 0x8a48a3ca2a43c4d419abeac1bd84b6b2d4cb17ba3a1a6 (by decide +kernel)
  have h := advance (base := 3067) (i := 807) hp h 0xef6cccb97be032474bcf4cecc6cbf5529f1ebdbac2f21b87b5f41788baa95be8d2cd34be0347004a700b51bc82f22c125c57926e86e66012d0a222e2abeb9f4b24a6 (by decide +kernel)
  have h := advance (base := 3067) (i := 808) hp h 0xef6cccb87b5f4acc1274b79288b8d2a0e529601cd3cd470032851bac65c56e86e62d02cea222e22e5ac0abe4b44b24a94a6ba1b9fbf5 (by decide +kernel)
  have h := advance (base := 3067) (i := 809) hp h 0x6e66e42cecd2cd330dbbdaf51630ab8c813460e (by decide +kernel)
  have h := advance (base := 3067) (i := 810) hp h 0xef6ccc74b995cf49aa0f7529b4f8aef24bebb211751256011002a02e0455b9ff255c551b7008d22013e78f640d9cc1639a1bbd10e8d6a1a (by decide +kernel)
  have h := advance (base := 3067) (i := 811) hp h 0x3e78253d2430544bb2bf1b28a311771a0646 (by decide +kernel)
  have h := advance (base := 3067) (i := 812) hp h 0xef6ccc4f9bebcf4b219964f6c0662e1756e353a1177f1324abef2788b5be8d2cd20347001ffbbd00b51b0bc5c85d822a7201f1c1f1e2a3fceda7bdb61a964c (by decide +kernel)
  have h := advance (base := 3067) (i := 813) hp h 0xb24be8b283a6 (by decide +kernel)
  have h := advance (base := 3067) (i := 814) hp h 0xef6cccc7b492cf47f1324f1ef23ac4b03f260a5f28b87b90b5f4ac4ce8088a38a45be8d277aa0ecbe0347001ffcd3cd4aac4a100b51bf29c825c85d84b25017214a6a42db6ac04b44a9c8368eac12484b61f4a7fb2d17b1a6a3a4cb (by decide +kernel)
  have h := advance (base := 3067) (i := 815) hp h 0xef6cccb91b884b1a2441dcf485fc40c4f77a8d2c88cd47006e651b0bc5c51d08a38a49efa44b234a94c5aaac42a39 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section816 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 816, Sat v (unpack (saved i))) :
    ∀ i < 840, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 816) hp h 0xbe0b8b4bd4be8a34a3a3aa41c6fbe2b2f17d1a6 (by decide +kernel)
  have h := advance (base := 3067) (i := 817) hp h 0xbf1bc6b28a441771ab64bcedf29a7b22a1f1 (by decide +kernel)
  have h := advance (base := 3067) (i := 818) hp h 0xa4064b4a21aa4ba176b26 (by decide +kernel)
  have h := advance (base := 3067) (i := 819) hp h 0x5c51e2c825c8f2cf2dbf6bc3a42f2ecedc6ff29a7922a1f1 (by decide +kernel)
  have h := advance (base := 3067) (i := 820) hp h 0xef6cccc288a58a76016ec8a6c125f8cdbc6cc4dcedc6f995bd63e5be2325aa977a324c88abc6e6a24792b89b8bbf3f29be8175b531258b0 (by decide +kernel)
  have h := advance (base := 3067) (i := 821) hp h 0xef6cccbb0ba1274c6fbbebc04a98c94c54bc7b5aaa4aa3e078710c8314043e577ab9d30a2cc2c12a183caafb276414ca6364c8828 (by decide +kernel)
  have h := advance (base := 3067) (i := 822) hp h 0xbe0ac42ce2e52edf31 (by decide +kernel)
  have h := advance (base := 3067) (i := 823) hp h 0xef6cccaa9aa88d2cf474b7001ff77a52951b5d8c88cd2cd3cd4720c1f5be03400b0bcf2f0a56e6f302ca2e0b99af116311e0ab603f32bf1b9c4a24baac2bf32ccbad2ec (by decide +kernel)
  have h := advance (base := 3067) (i := 824) hp h 0x3e5c403cdb89badbf3 (by decide +kernel)
  have h := advance (base := 3067) (i := 825) hp h 0xef6cccb76bdbbf4ba8c7bcec4d5497b97451b9faa8bd0cd0cdd8254b73e69fcb8e9aa813c447cc638543f1dcf4a0877c (by decide +kernel)
  have h := advance (base := 3067) (i := 826) hp h 0xef6ccca0892e995cf4324abebf110b77cf34affb028fe2010b71ff51b5d80c274025ef35bd4b2f3f017d3cf11aa4f1e45c56e48a189743a788428 (by decide +kernel)
  have h := advance (base := 3067) (i := 827) hp h 0x89789f434427788 (by decide +kernel)
  have h := advance (base := 3067) (i := 828) hp h 0xef6cccce9aa8b0137f8fe997cf410b77cafdbb0b8b92e37e2010b7b24bd71ff51b175cd75d8117bba0c2740261f376e45c51e6a533d43f1b0fbdececaeda3d21b1e2 (by decide +kernel)
  have h := advance (base := 3067) (i := 829) hp h 0xef6ccc74b995145cf4612c7bf1d53a53d53f5414920f77f1324f2abd6abcf2bf33c40a088213e110b544c4ab99f36bf6be0b033e7c4f3cfba1bb0b24175117a2ef38b893e5b263cd404176a4d7c719eaba64763faca4344073273e8bc09019cc0b7220aef51b1e44005c56e419589477e (by decide +kernel)
  have h := advance (base := 3067) (i := 830) hp h 0xef678e6aba2e77aa3137f77b5f908a3ea19e3e55ed4aa1761b875b3e153d554c4a053b997e94049ccbc0853a1c06508b (by decide +kernel)
  have h := advance (base := 3067) (i := 831) hp h 0x1de1d922721bb1aaf1c7d (by decide +kernel)
  have h := advance (base := 3067) (i := 832) hp h 0x7e9af80538b706d (by decide +kernel)
  have h := advance (base := 3067) (i := 833) hp h 0xef6cccc32c13c33cdccd8752c0610910ab99492bc8b88aba9c59ff7a4544ab53a498b31a31faca38e37d647f3a1171b70e817555452553d5cf71071363f10c2c57b5f3b66ef3c36fbc085306506f8c9 (by decide +kernel)
  have h := advance (base := 3067) (i := 834) hp h 0xef6b534895ed9952b02b19fe453cde603bbcaef45a11ea4cbc0be71632ae79b9cc53aa9a75b617bacacabbaa3245248a48547dbf6a2ebb933cb94381bcd (by decide +kernel)
  have h := advance (base := 3067) (i := 835) hp h 0x62e61204ec00c13cdd04c0440f075b9ce16655406508ba1cab5b99bebb9fbb2ab996faa02ef894633069c0d6730d81e252121b5cf710 (by decide +kernel)
  have h := advance (base := 3067) (i := 836) hp h 0x2d20f05296abf3f53a16311e10e604a1c2efab5bb2b99beb (by decide +kernel)
  have h := advance (base := 3067) (i := 837) hp h 0xc13c33cdccdecd80f0c06b88b87ba19ffb2450098b31b31faca37d36f75bbc09d0855f401171750e880b5253a95cf71021b1e25c56e8c88888aa0bb2bebf3d (by decide +kernel)
  have h := advance (base := 3067) (i := 838) hp h 0x623621053cdccdecd8c0610910b9ffb87ba136b8f6af808a7a40b7a9c6a88b751b713aa006dbb266ebeb6e4b99a4d5c5af11e4c7d227b1a (by decide +kernel)
  have h := advance (base := 3067) (i := 839) hp h 0xef6c06cdbcdecd80f0b88b87ba126c9fc529b24a9bf3e9c59ff31aacaf417e9af8cb5544cd4647f4253d175183633aa0bb2bebb2617619ea2e117 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section840 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 840, Sat v (unpack (saved i))) :
    ∀ i < 864, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 840) hp h 0xef674b5ed75a0fa38b36ecdb003b91cc5b240c47695736a28746d81cb519c175d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 841) hp h 0xb99bf6af1b26c7d176b1a1b1b50f4452975f5f829c2b2 (by decide +kernel)
  have h := advance (base := 3067) (i := 842) hp h 0x9caaef8f6cdbcdccdec85453ba1c25489af8652cb5544044f45bebbb2aa06a8633cbfc0c1830fa0b76ce52951bc025c40486eb7a48b02f81252ef604 (by decide +kernel)
  have h := advance (base := 3067) (i := 843) hp h 0x5290f75f828cc2a (by decide +kernel)
  have h := advance (base := 3067) (i := 844) hp h 0xef653a53d53bc13c33cdbcdccd8b88b87842c7b4d07f17fbb2454c94f175f467eb163bc00cef4775a8706d85195cf71021bc1c5d80c693cab5b99bebbb2aa05e223d (by decide +kernel)
  have h := advance (base := 3067) (i := 845) hp h 0xef67a6128c33cdbcdccad4f6bc0c0dbd7bcaa404cf633634543cd77aab98451aa0322a67bb238339abebf43b99f48af1ab59e562193c0f90c68706d81cf519c1c5d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 846) hp h 0xef6a577a4cdbcdecd8b894ab4530f6ba18424895ed54c652531a5c376322341634b81183bebb501b1a8513d (by decide +kernel)
  have h := advance (base := 3067) (i := 847) hp h 0xf49 (by decide +kernel)
  have h := advance (base := 3067) (i := 848) hp h 0x28bf4a (by decide +kernel)
  have h := advance (base := 3067) (i := 849) hp h 0xef65edcdccdecd8b89c7b53152e042ba113bf4bf4caf89ca36acc70fac0c0c4633aa0bb2bebb99af1c7db1a6a28746d81cb519c175d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 850) hp h 0xa56a557a4a57c00cdbcdccdecd8c06c2a52cb88b87b940f6048453ba1f48b249d428cc0248904c36baf86ce75fcc72b207a29c2a0b1ac7daf18b2b99bebbb2aa063368bc0cc170a81cb6dd (by decide +kernel)
  have h := advance (base := 3067) (i := 851) hp h 0xef6cccaedaf8369aec7e9aef8f6cbfb94cb58b72f8b90147053453aff05a2b74ab537c024896346cec0c2b20b72fa51b6f45c4 (by decide +kernel)
  have h := advance (base := 3067) (i := 852) hp h 0x86b9c56da4895c445352196c0d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 853) hp h 0xef6cccc32be0f39c7bf1dcdbcdecd8b88b87a3d451ba1b89f43a83c00f4861904cf4d7525295f8c2acbff4ef4f28c75b38137d32031f633c0df5035eb50923bebc1cb8134138339397675f73f1cf5216da5c4 (by decide +kernel)
  have h := advance (base := 3067) (i := 854) hp h 0xf775bf39f1d53a381cdb61733cb9745233e42e38339348597675f9239fe73fc1ccbf5211cf5c46da (by decide +kernel)
  have h := advance (base := 3067) (i := 855) hp h 0xef6995c7bf1dc13cdbcdc4979cab98950f527505ed52e7aaa6733e3838706d85195cf7108f821bc1c923457a591280ce5e123a (by decide +kernel)
  have h := advance (base := 3067) (i := 856) hp h 0x75a0faaf8c0ccb5632544 (by decide +kernel)
  have h := advance (base := 3067) (i := 857) hp h 0xef60f611b04860a99552d603c02cdccde2b1c5cba12b0c2acbf28caf8cc7cb5c6107a54468a632c17c0c1cb2926ce44a9030b751b5c46dd6cd4852ecbf62a1b26 (by decide +kernel)
  have h := advance (base := 3067) (i := 858) hp h 0xef6ccc3697e9aeeaefaf8529995c48aff147cb5c61cdb407f51544453af2bb0632cd2f557a42f82ed6035912d1590c069fe6a748508abf6053b2648c53da01185176 (by decide +kernel)
  have h := advance (base := 3067) (i := 859) hp h 0xf39f1dc7bc13cdbcdecd8a37a3dba1b89f51be8b7fbb0a9ef539d6f54529f5628c9ccc2a96e8872b02b160311e1630d853a52104e5cf06971067221b1e2 (by decide +kernel)
  have h := advance (base := 3067) (i := 860) hp h 0xbf6b814853419239fe393c1ccbf75f5c41cf6da (by decide +kernel)
  have h := advance (base := 3067) (i := 861) hp h 0xef6cccc3285f880752cdbcd886bb96b8988376a37f3aa28f360759b54ce73b0bb83ab (by decide +kernel)
  have h := advance (base := 3067) (i := 862) hp h 0xef6cccc32ce7f39f1d521f57be0492c13c33cdbcde5cfaa8494b90451452821544632c0d16353a7f261961737a9d474025e4ad70762ef58bc3bcdbd1460b94b50bb8bb9ab3a1880b8f435d76ef596da5c4cbf1dea006a79fc08ba9905747dbab7fc48bbc59e4a337633403a0 (by decide +kernel)
  have h := advance (base := 3067) (i := 863) hp h 0x73f0d897596ab95 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section864 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 864, Sat v (unpack (saved i))) :
    ∀ i < 888, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 864) hp h 0x369aedaffb94 (by decide +kernel)
  have h := advance (base := 3067) (i := 865) hp h 0xef6ccc995c7bf1df57cdbaa8821544632c0d12852e5edf5cf5bf5a (by decide +kernel)
  have h := advance (base := 3067) (i := 866) hp h 0xf57c7bf39f1d492a55aedc33ab3935f5d31f37d8fe7f221b70f163c1c51b0c65d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 867) hp h 0xef6f39f1dcdb452b98f57f5eb94aff4b9bcd97437d7f19d44b7bf6b8173f31f53aa674855216197aa9fe92334152ecbfc1c3935ed5c475f6da1cf (by decide +kernel)
  have h := advance (base := 3067) (i := 868) hp h 0xef6cccc32ce9aa84b7995b54b8b8214b9bba544b94f5f451632a55bb996aaedc0d1280d816352e5217f25ed9d838375236032286b6da5c4cbf9fca02a9948f47d (by decide +kernel)
  have h := advance (base := 3067) (i := 869) hp h 0xef6cccc323833817f336053a61733cb7c4859c36517521b25ed13f531 (by decide +kernel)
  have h := advance (base := 3067) (i := 870) hp h 0xef675a37374b5ed8709d5498a5b4a5c13cdb52e6d89501289dc519c0d0ce5cf8177102212585e1 (by decide +kernel)
  have h := advance (base := 3067) (i := 871) hp h 0xef675074b5edcdc53113f1b2651457485b7c33cf62af19cacb30fa544c0c632 (by decide +kernel)
  have h := advance (base := 3067) (i := 872) hp h 0xef6cccc3204860a608995c022ffa6bcdccd82a2b9c2d72d511b52d6032b12b0c2acbf0f628f28c343af2cc5cb307a54468a632c17c0c1cb87d6dd37f3565c4b896cb52351b1820e00b797d8f6c7a (by decide +kernel)
  have h := advance (base := 3067) (i := 873) hp h 0xef6ccc76c2745f387d6dd1470f79955c45c528fc13cdbcd8cbf88b37f2905cf5f86a78232d70b611408a5442db0536321e253d53b21b177170186391a02c7bf5f48faf0454 (by decide +kernel)
  have h := advance (base := 3067) (i := 874) hp h 0xc0208a6a72b76cf (by decide +kernel)
  have h := advance (base := 3067) (i := 875) hp h 0x759af2aee8f67e9af5529be9cd2cb3cb645254454c632c0c0b751baf0f647a48b32f745448f1c9f652a22ed603f6605353d5911771b2186651a02485c06b7c5902cf (by decide +kernel)
  have h := advance (base := 3067) (i := 876) hp h 0xef6995be7a37842c13b5454cf60b89bf3b9ff61f6352975bf679cc28c96ec2a8872b02b160311e0d816352153a5cf04e71006921b6721e2 (by decide +kernel)
  have h := advance (base := 3067) (i := 877) hp h 0x53a7ea7f27f4bf10f0612ce7497b9c75bcdbcd8b9496e86fb8bbf3b28badbbda1a9e610e80490f0d80bb05752171021b1d95c466e6dd06f2a230b8c8 (by decide +kernel)
  have h := advance (base := 3067) (i := 878) hp h 0xce79cc9d0f39f1df5f9d4bc6c33cdbcdccddcdecd8b88a44b97452c5cbf1a88b03b28b9cb8df68ab7a9cf6916310ea18a1aab3bbdb94badbf3 (by decide +kernel)
  have h := advance (base := 3067) (i := 879) hp h 0x5f89e4c7bf39f1df5f9d4cdbcdccddcd8b88b97452a3dc5cbf1a88b03b28b9cb8df68a9cf6aaf28f67e9aedcbecd2b9410910bbf37a40b7bad8b351bb1777a3e73cfa4f7132271e45c56e466e06d053f1e53d (by decide +kernel)
  have h := advance (base := 3067) (i := 880) hp h 0x529c7bf39f1df5fcdbcdccddcd8b88492b97452a3dc5cbf1a88bd0b28b9cb8df6831fa9c38e37d75b75ff6bc2a2b228c29caf2aedcbeb94b17bf3bad (by decide +kernel)
  have h := advance (base := 3067) (i := 881) hp h 0xef6cbecc536faed9cab940fabf30c4badb176a28746d81cb519c175d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 882) hp h 0xef6c7bf39c13c33cdbcdccddcd8a3d452b97c5cf1db88492f5fbd0b28bf1b9cb8dab7f6c5ed76d00353152ea8884254c57313ff68a9c31f65137d38e1b2488f6daf275a8709d56d8b89519bf35cfb9fbad710bbd21b93a82fc1cc0e5d89285440c6186633128320a5b373 (by decide +kernel)
  have h := advance (base := 3067) (i := 883) hp h 0xef6544c2cf6e456953b99c0ec11cb4cb214610aa17bf582f82c0cebbb0f7cf4c51c38b9fab7bb774ec1318b4a5b9cba883f9dcbd33393888726d85195cf5e0711255221 (by decide +kernel)
  have h := advance (base := 3067) (i := 884) hp h 0xef674b5ed0f0f6ebbaa56c33cdbcdccd852eab4b8b457b9a12877f9d7c0d81731f37dbc9b90bb4f6f633634631320322a99a98ba8ba5bb7bd39373903880c69e38726d81cf519c1c5d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 885) hp h 0x322365a0286ccbf6da5c4 (by decide +kernel)
  have h := advance (base := 3067) (i := 886) hp h 0xef6cccc3275286c366b588828847703b23b1 (by decide +kernel)
  have h := advance (base := 3067) (i := 887) hp h 0xef6cccc327619e3765c7a7520f775dcdccddcdecdfcadba13973a314645744f4643205449c39c9b56633c0d0d8521395361f7138839abd3bc1364772f726da5c4cbfa009fa31fa9838eba5bb4 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section888 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 888, Sat v (unpack (saved i))) :
    ∀ i < 912, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 888) hp h 0xc6ebbd96b499cdccddcad0f775d49abc645744f14653a9d7544f739e27fe39139205776c388bd3c036cba98ba5bb4b90bc7b2137d87c31f6da6329fec0dcbf0d85c4521 (by decide +kernel)
  have h := advance (base := 3067) (i := 889) hp h 0xbbdf6e96bf700f775d14653a544612615c33cdcf74bb7ba8b76a99337631397386c0d7614c10d8bd3521b9c804ab7057a1a93a08b07b6a6689cbfc1c5c41cf6da (by decide +kernel)
  have h := advance (base := 3067) (i := 890) hp h 0xef6cccc327520f776cf6ec7a14653a28ec6ebba544612b96b94a9ac955066319fa91f9bfc0dcbfc1c35a0d85215c46da1cf87c7619e337a39a38c490bc0bb44fbbf2f75 (by decide +kernel)
  have h := advance (base := 3067) (i := 891) hp h 0xef6bf4f6ebba96ba56bb7c6ebacb96c95b29f7674b5eda9a52e814128c0d (by decide +kernel)
  have h := advance (base := 3067) (i := 892) hp h 0xef674b5edc33a9c52eab412882bc0dc0e632544 (by decide +kernel)
  have h := advance (base := 3067) (i := 893) hp h 0x9e37fe05708b07b6a7cbf5c46da1cfc1c68a (by decide +kernel)
  have h := advance (base := 3067) (i := 894) hp h 0xef6cccc32f6ea5696b499bbaf77bc6f75be2becb7cbadc6fbb344df787520f714653a54461761233cc33cdfa9cab4464632a149359c9c0d0d8521f799e038c390bb7ba88139f8b4dcbf3595c476c6db87c (by decide +kernel)
  have h := advance (base := 3067) (i := 895) hp h 0xba8bf4c13c33cdccddcdecdf9ce28c289ce72e8a99bc65cfb9fbc4c2a9f88866a6464a4444d069a02bb3671322bee1e2bbd21b9e6711388bd3b9c804ab7057a1a08b (by decide +kernel)
  have h := advance (base := 3067) (i := 896) hp h 0x16314dc13cdbcddcd9ce7f6e53ab8ef7aab496b499bba04e7f928c28986f0d849a297c2a5217f45cf9d4f7bbb79e244f3f9a163927fe9fa057a98a9a08bbac6a73cdbadbc7b90bb4ba5bd3b2d38871121b1d966e66b06f2a58c5307 (by decide +kernel)
  have h := advance (base := 3067) (i := 897) hp h 0xc33cdccddcadce7b9ff6ef7aab49ce28c75abc4c2a5295f8f7c10ea14a16bb3bb7beeba8bbda99a3f2ae11e602 (by decide +kernel)
  have h := advance (base := 3067) (i := 898) hp h 0xef60a58a511e6022e82e627b295ac6b052d03eb6e877bc88 (by decide +kernel)
  have h := advance (base := 3067) (i := 899) hp h 0xef6ccc4f903953a53fce728c75a46a67c163c2a5295cf5f80b60bd21b30ef7e5ca5c51f71f51e222e220a3eb2a3aeb0549cbf4b2d3eb4c7aac (by decide +kernel)
  have h := advance (base := 3067) (i := 900) hp h 0xef6ccc6e4cd1a082c1a0abb6aae4b94c9bdb4b3cecb92 (by decide +kernel)
  have h := advance (base := 3067) (i := 901) hp h 0xef6ccc039bf4a86ba8bdbf6ece73c753a67ca99cec4971631ff700cf4aa85d80b60c6f7f21bbecbb3b41b93b92a3b93511e1e23fa79a5c578a2e80ab8c3307298b10f80c8889777d41e3f2 (by decide +kernel)
  have h := advance (base := 3067) (i := 902) hp h 0xef6cccbf4ba8bdbce7f7dcecf7ace074b612145c3b3c752953a163f8151b70070f8d48d35aac443ebb8e4c0902905bd316b2972e830560211ea3bbb3becbbda3fced8e9a7b02813401a594 (by decide +kernel)
  have h := advance (base := 3067) (i := 903) hp h 0xef6ccc70f147c57ce074b700ce7c3bb94f6e49ab470f78d35aa211bba9003ed0289d490300bbc716b650b901acbb4ba546dbd3bac (by decide +kernel)
  have h := advance (base := 3067) (i := 904) hp h 0xef6cccaac32877bc88a0a6e84bb2d24c7aca (by decide +kernel)
  have h := advance (base := 3067) (i := 905) hp h 0xa082c0bc7303b90 (by decide +kernel)
  have h := advance (base := 3067) (i := 906) hp h 0xef6cccc7ac6ecf453a53b9d0a3cb951637fd49a10e90baa9a163fcab43faf8370151b2061e25c50ab8c530778a298f843edf8577d6e48973e0bc7b90bb4303295b08bf2b103f2426899 (by decide +kernel)
  have h := advance (base := 3067) (i := 907) hp h 0xef6cccf6ece7c6e49949aaa9f7a75a9ce28c529c2a5f8f824d7bb74a5a3caaef7d99561253a16310e11ea16603ab43fa99f423f86bf6be2becbadf34c6fbb32ecaffb9227d2c19d4bcc8e377db9e70020640a51b1e23f25c5b106e40ab16e8c511a3078a127eacf (by decide +kernel)
  have h := advance (base := 3067) (i := 908) hp h 0x3fc3c963bbacb2fbc617da20197 (by decide +kernel)
  have h := advance (base := 3067) (i := 909) hp h 0x1637edce7529c0d10ebc3499bba6314d70f7621541f883f0bd4b0cbac29716d4762e81aa602a4211e (by decide +kernel)
  have h := advance (base := 3067) (i := 910) hp h 0xbacb7acad615a9a3392ae9f86a646e575bf2577bc008e39a057802 (by decide +kernel)
  have h := advance (base := 3067) (i := 911) hp h 0x2ae6a6577575 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section912 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 912, Sat v (unpack (saved i))) :
    ∀ i < 936, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 912) hp h 0x9ce28975acdbcdd853bbe53ace7bc3529a42461bba4d75f8b94f8abd49dd16c55806508ef8ba98ba3bb38c3a149e006f90966e1d921b7120bb10e (by decide +kernel)
  have h := advance (base := 3067) (i := 913) hp h 0xbac47ebd4a0238a322 (by decide +kernel)
  have h := advance (base := 3067) (i := 914) hp h 0xc060f077c109f87ce7f6e96bbbac6e506c5ab89b94494bc310a544c2511c54c64af8953a615612c13c33cdccddab4b99461ab563b10c7b1f8c75ef8da9a9f88862ad6a663144d46e6e4a2cc0dbb33390d8a8139e38a521bd45cf5cabf27171f5bc0227a1c80208b057 (by decide +kernel)
  have h := advance (base := 3067) (i := 915) hp h 0xef6615612f6e28a7754d7339c33cdbcdccddcd8ce7cbfb89b9442239eb9f4614999d5337bc6623146544631c0d1280d852e5215ed5c475d7636da386875bd17fc391b9976cab587c37a4901cfc1c91e68946ebf2bc093c05707b (by decide +kernel)
  have h := advance (base := 3067) (i := 916) hp h 0xef6f6ef87ce7cf496ba56bbacddcdecd8506b7abacba1b89a9a494775bc3c2a46128cf8f53a163c0d63181254446ec0ebf2831bc0 (by decide +kernel)
  have h := advance (base := 3067) (i := 917) hp h 0xef6ccc1471637ed7ebce0ce7f6ec0d4a5f87c13cdccddcd8bba631812814956c5cb8b5440ce9d782962332b53f8736d85195cf5e00b62552532209d9b8cb2a22e0bd (by decide +kernel)
  have h := advance (base := 3067) (i := 918) hp h 0xef6cccc32775f6ece7c2acbf96ba56bba28cb4df91146544631c0d1280d852e5215ed5c475275e6da38a35a869 (by decide +kernel)
  have h := advance (base := 3067) (i := 919) hp h 0xef6cccc320d8128cf452152e5ed5f8752cbf5c46da86b75e38a39236038eb5431f (by decide +kernel)
  have h := advance (base := 3067) (i := 920) hp h 0xef6f9328acf4c0dc13c33ab482b935c0e54463432238a8736d85195cf71221bc1c5d80c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 921) hp h 0xef6f87f6ece796ba56f8ecf4c33cdcb99ab5f90bd4f92a98ba2bb34cfbc0f9428c75ac2a5295f8 (by decide +kernel)
  have h := advance (base := 3067) (i := 922) hp h 0x28c9ce75abd1ce7bbabc3506bf5512c2a5299da96bbac5f8b0847677b3ebdae8283c7a42544ce02ae886631c136026e4c0d0a40d81e252121b5cf711 (by decide +kernel)
  have h := advance (base := 3067) (i := 923) hp h 0xef6ccc759f6ece7bba49b4c475d3293863eb3378626151ca53a7eb0b6f87703b75bf5c13bacce04763c7 (by decide +kernel)
  have h := advance (base := 3067) (i := 924) hp h 0xef6f87f6ece7bbaa56506f95bbdbf5bd1bacb7a476422f96f9774e74b5ed0f08de337cdca9a52e3869531288720ce6d85195cf711f92b0c2212555e0 (by decide +kernel)
  have h := advance (base := 3067) (i := 925) hp h 0xef6cccce0f87f6ef98ce7c13c33cdccddc2cc88c85cd396bab4cbf0f0bc3a142ae529a42bb460211e1630d853a5215cf27004e0696711e221b7129ddbd4bf2bc0a1cab5b99bd19da711 (by decide +kernel)
  have h := advance (base := 3067) (i := 926) hp h 0xc33a9aa98bbaab4baca14bf5bb3ba2 (by decide +kernel)
  have h := advance (base := 3067) (i := 927) hp h 0xef6cccbf5b2fbd4541c6ea10cd153a74b17d2a78d45bf49949b163529307700034bc64c451b0b600baaa21b64a2c01aba4411e1e26025c52e6ba2bb38c30ab (by decide +kernel)
  have h := advance (base := 3067) (i := 928) hp h 0xef6cccbf246d147aac4b1bc0b082e637836d602168ce77ed11e1a8a3c8a5a40a3b2dcbb8bb7cdcc6fbb3a4abf4ce01453c7bc33c90a53eba426fabd11aaa79bee16d1f1b0d2203f00b68d4700 (by decide +kernel)
  have h := advance (base := 3067) (i := 929) hp h 0xef6ccc8d432baa953a4763c9cd1a0869874b70032a71269f1633c752951bacd21b5bfc88f7f4c4aaa3ed03400b64a2c0f9cbcabb4bb0a3b11e1e26035c52ed2d36ea (by decide +kernel)
  have h := advance (base := 3067) (i := 930) hp h 0xef6cccce7f6ef9949bbbac6e499c3b49aaa9f98c2cc85cd3a0a0f0529f87bcdbc32bca283c4f9a14561254153a163b55104f9ba89bac3c9475313f9d3f02c1b0c2e816d60211e8a5a42a3b0a51aabb464abf2bc08488e900b0285aa70051b0b65ca2211f7 (by decide +kernel)
  have h := advance (base := 3067) (i := 931) hp h 0xef6a9aa98cd7ce7cd1cc4cde5edbacba7af236dba1761b15b0b4d1af8299a462af5f810910b7a50b78b751b7152251e32375c55d86e472166e3ee06d42a05389b53b114170 (by decide +kernel)
  have h := advance (base := 3067) (i := 932) hp h 0x8159fc921c6ec7acd7ce7cd5cb1cbfc174509cbaf1af2b995c41cbba14d16eb6dfaf8b448ad7996046ccc020487a52f82efbb2bdab2ab482a42e8 (by decide +kernel)
  have h := advance (base := 3067) (i := 933) hp h 0x2ae2ebcc7cb5ce0c062f8cad52c7a58b2f9e5440489cb631c0207ac0c6890a8c171cb6df6cba482e8bf42a4b2a (by decide +kernel)
  have h := advance (base := 3067) (i := 934) hp h 0xcdccdecd88f7af2af1af3aee36e7ea45bb99b9e45cba14cf4d1cd1cb2cd5af8b88544bccf9f631c0c0b751bfa047fb7afa160211b7a52f82cd5fbc069fa6a647908abf405348cb2a53fa01185179 (by decide +kernel)
  have h := advance (base := 3067) (i := 935) hp h 0xef6cccce0996612cf4f6ef9e8f736daf2af1af353baeec36201be8c7acd1cc4ab47001ffb0851b5d80c272173a3ed25b3c93d2bacbb2b15bda1701144dd4e5b073eb3c7a491e35c56e489078040b42a89b (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section936 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 936, Sat v (unpack (saved i))) :
    ∀ i < 960, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 936) hp h 0xef6f9ef6e9cb36eaeecc4cb2544fa3fa25290fac0c0c4631a9abacb157608766d81cb519c175d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 937) hp h 0xef65290fa75a76036acc40c48766d81cb519c175d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 938) hp h 0xef6cdccddcada99f9ec7acd1b9cb99b2dbf5ba8b9fb13af5321fa55edacf7612992af5f810b1090b77a551b8b57152251e35c56e466e8a106d11a05317b53f (by decide +kernel)
  have h := advance (base := 3067) (i := 939) hp h 0xef6cccc32f6ef9efa4c369cbaee7eaaf2af1af48f736ebdfab427fcd1cc4201a4b47e9c9fa6612cf470053f51b1ff5d80c273a25b1e35c56e4890780c4940cb9c43ab2d17b8a111a (by decide +kernel)
  have h := advance (base := 3067) (i := 940) hp h 0xef6cccfa4f6efa7a9a3c9cf4f9eaee36daf2af18f7c7acd1cc420177c7003f051bbd4be2b059205d87213ed3ebb08b0ac4d3c74ea4ebb9f4d8af5babc7f4f3 (by decide +kernel)
  have h := advance (base := 3067) (i := 941) hp h 0xef6ccc2ae2eb147ce0c2acbf2a5f6ecdf28c5c46dfaee1cbcb2c1754471c91e6896310c42e607a0fa05353f53b17b0fc14118629c29f928464b1ffa4a8dc7db1a (by decide +kernel)
  have h := advance (base := 3067) (i := 942) hp h 0x6e46eb8868acc064795fbb762cb (by decide +kernel)
  have h := advance (base := 3067) (i := 943) hp h 0xf6efa8ce0cdccddf999cb8f7af4af1af27eaaeeb99b9c45bcd1cc4cb2cd5544631c0c0fa0b752951bfa4b2dbf5bdfb9fb4daf545d48fa8c611fa960211b7a52f7faa5c4cbf6a6a0208a18605317b53f (by decide +kernel)
  have h := advance (base := 3067) (i := 944) hp h 0xb9fc36c81c0d14aaf50bb143c56cde418becb171721831999fe9ff2b054748548451bc61aa0af9af8466465487bf0a3048e9499275dccab (by decide +kernel)
  have h := advance (base := 3067) (i := 945) hp h 0xef6cccb2fbe9bd4bf3bf5107c81c0ccb0cb1c7e461b94105b997ec8f9aedaf11470b7c7bcd1c7d143bdf77cbe73f017d186a026a908a8896e447ea9a9f846ea844883cf2b0a311a054951b5ca03f1f573c25d (by decide +kernel)
  have h := advance (base := 3067) (i := 946) hp h 0x53bcb0b925410b8facbe1fadba1af8c5741cbf2b1a38b1722271701831f51829ffa819f848946c462c5eaf6 (by decide +kernel)
  have h := advance (base := 3067) (i := 947) hp h 0xb8ca817f51f5220 (by decide +kernel)
  have h := advance (base := 3067) (i := 948) hp h 0x5cfcb1fab70ec5cc7dcbe5cafae615053ac2abcfafbe1b8ea867f92211f7 (by decide +kernel)
  have h := advance (base := 3067) (i := 949) hp h 0x48fa029861860e6 (by decide +kernel)
  have h := advance (base := 3067) (i := 950) hp h 0x7759f89face0fabcefc95c13cdbcddcdecd9cd2cb3b9210b544491631ce76a608a2ada2ace8a26fb052351b0b77038fa8f9ac2c80c7e8fcc638fbc62fb1bf498448c0e4a01185 (by decide +kernel)
  have h := advance (base := 3067) (i := 951) hp h 0xbdabe1b48b8c9022952c9b6f46c64e1ae9840e4 (by decide +kernel)
  have h := advance (base := 3067) (i := 952) hp h 0xef66d8fabf6ece0cbecb3c52cb6cd9544c4254c631c0cfb2cbf5c46e96e752351b5210b773b96bc7acd7ce78fa8f986ec61c7ec5efb3b8e9052972cb2cfb76b7c479980bd56500e2b421ac (by decide +kernel)
  have h := advance (base := 3067) (i := 953) hp h 0xef6cccc32ce0519c135cf70e0b6710ce79cc53a852490bbaa566da1b437ab4d7a687c52e5ed75286b15c61f35976c (by decide +kernel)
  have h := advance (base := 3067) (i := 954) hp h 0x9f8b44b4281291e6cac5dbb4b8ecbfbd5c0ccabc17c02cd55c4bf6b7c6ebbdf8aa5dcb4d2eb1dd2cf2f72492219dc0fa1cb5296db04829fb1fc807a8 (by decide +kernel)
  have h := advance (base := 3067) (i := 955) hp h 0xef6ccc0faaac3e05294af5fb2c929c0fc6db53b1cb871c177f468905307a (by decide +kernel)
  have h := advance (base := 3067) (i := 956) hp h 0xef6bf2b73c0cc4236eb8dcb654c651fb77599cf5edc8052f135a7e183b541391b2 (by decide +kernel)
  have h := advance (base := 3067) (i := 957) hp h 0xef646eaf2775cd6cd06ebb9faf5c5e46cbec485fb8be7bf447991f6508acc171ac2e629c6db1cb7595ed52f135 (by decide +kernel)
  have h := advance (base := 3067) (i := 958) hp h 0xaeece0519c0ccd7cddb9faf5c5efb646cbeca78b17fb9c613759cf0fa5297655fb29c2e62c98ac415b71c94be5b78 (by decide +kernel)
  have h := advance (base := 3067) (i := 959) hp h 0xef6b6f3c25ed46c995b50c5ecdc4577ecaf6af5371c5caf1462461763446c7d46eafbb73623b1a48962929c1722e66021258b0 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section960 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 960, Sat v (unpack (saved i))) :
    ∀ i < 984, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 960) hp h 0xef6ccc3719cd7ec7a7cedaf276314711b048c5ccc529c52d07ab1afb4689b8dbf2c17b2f1cb60a2ff2a76e1 (by decide +kernel)
  have h := advance (base := 3067) (i := 961) hp h 0xef6ce0c7dcbecd2cc5cb3c52cd6cddbe16e4544c426ebb8c886631c06c0c0fa5295fb276fbbabe2c92f62957f5fbcc7ebe9bf2b1a29c6db0fc1cb53bc1705307a689 (by decide +kernel)
  have h := advance (base := 3067) (i := 962) hp h 0xef68f8cbecb3c52cb6be1544c4254cb8c631fbd7599cf9d19cd9d95edc61c62c7e22052f46e48ca7cbe9bf213748918592623bb501b1652 (by decide +kernel)
  have h := advance (base := 3067) (i := 963) hp h 0x52952f0fa9cdc7e137a7c (by decide +kernel)
  have h := advance (base := 3067) (i := 964) hp h 0xef6fabf6ec7dcbecd2cc5cb3c52544fb46e4886c06cd6cb654c631c0c6ebfb58f8aeec7acd7fbabdab48fbeb443c191e64e8aabd7b54c171ae2e879b6cac02fbf5ed6037592ed1cb2976dbb0c29e302b1c6f7c7e8b37a7048 (by decide +kernel)
  have h := advance (base := 3067) (i := 965) hp h 0x89711417053b05366e06d (by decide +kernel)
  have h := advance (base := 3067) (i := 966) hp h 0xef6cccba514723758941cfabcc5cb35d9544641fc16e41db5c5a281e31e483ca4aa4f8133cf632 (by decide +kernel)
  have h := advance (base := 3067) (i := 967) hp h 0xef6ccc4083c9a73b11147c40a767c7ab3fc2bd7be7b88a46bacafb1e31685c51146e4a24890abc7829aa41042a (by decide +kernel)
  have h := advance (base := 3067) (i := 968) hp h 0xef6c36af6af53717ec8f93705edaeeab4c7dcbecd2cc5c544e1cd7c503c3ba2b114d77632992af5f810b0b771722523777c1097a751b5d88b30c258a73c25dfc340e3f0782b0d890ba94f16e44d45c5a478ab (by decide +kernel)
  have h := advance (base := 3067) (i := 969) hp h 0xc062b0a0048ba33 (by decide +kernel)
  have h := advance (base := 3067) (i := 970) hp h 0xef6cccc32ce7f6efab5edfc0491bba96b499bbbc6ea56cbecb3c539cc36f7ebb9173b54499f500521ab4935a1475253a612617a9aa9931fbac482632bc6c0df799e07653a3340fc55f8cbf5c46daf93bd4ba8bb739032086b35eb52be5b5836686c (by decide +kernel)
  have h := advance (base := 3067) (i := 971) hp h 0xef6995632887289288cada98c0c1822aff6e0fa291aee58d765c50375c610e05235c46f26db1cbc175b092302a46b48501bafbe108b8 (by decide +kernel)
  have h := advance (base := 3067) (i := 972) hp h 0xef697db13bda28b291cdd5ed299b9faf5c56765375c570fc53bfc73cdbadbd5b877f0afd8fd053ba5be7bb23d2633c0c0b703a5c46db1cbc1707a68b (by decide +kernel)
  have h := advance (base := 3067) (i := 973) hp h 0xef63c75edc7ac7bcd7ce7cf4a9a5f8cbf2af2912f4fc8ba84eebe9be1af8bacba2c57b15afb299b88bd7e0c632c0d182e3f58d5c46db6f21cb8b8c175b002a01be10 (by decide +kernel)
  have h := advance (base := 3067) (i := 974) hp h 0xb89a497f21e321f (by decide +kernel)
  have h := advance (base := 3067) (i := 975) hp h 0xef69952b09fe887632aecc13a9a2b16e4c0d182c7b6f06a708a46bbd5b1117053b053e3f5cf70efcabdabf6bdfb8ba4b7f41e321f (by decide +kernel)
  have h := advance (base := 3067) (i := 976) hp h 0xef60e297cc0611013a199c6ca81415a22b71c5a1145fab875ed748bbebe1b17c7dcd2491b7638b10bce71b37590d70db972974b7341d9d6be78fdbb20b73d28886a81db08a22503f5d2 (by decide +kernel)
  have h := advance (base := 3067) (i := 977) hp h 0xbdaac2c067ea7ee597160bad643c7dc57161bd5980552b5fa4597d1107f09d628f9edfcc8590675235cf70e21f1e35c56e48883d2bb2be7ba5abe8097baa2201e6b208c013574 (by decide +kernel)
  have h := advance (base := 3067) (i := 978) hp h 0x7e97ec7ea6207ee146597c06fc0544c7acd7cd1c50c7fcbec54c573c7c403c3fcb3cd160161612c1331f615806552fcdb89a49ba87f2be137d87128fe0cba2971856bd7418a249ef1148070db01e5215cf70e21f1e35c56db29e30f6b301357406708c (by decide +kernel)
  have h := advance (base := 3067) (i := 979) hp h 0xbd5418c40bad483be9bb0bd7b88a24afb114168 (by decide +kernel)
  have h := advance (base := 3067) (i := 980) hp h 0x424426c573f2af8374b104f5 (by decide +kernel)
  have h := advance (base := 3067) (i := 981) hp h 0x16862353b172199a22114 (by decide +kernel)
  have h := advance (base := 3067) (i := 982) hp h 0xef6fabf6efc0c7dcbecd2cc5cb3c54c53c6e3c354499fc5aab4c515edfc6aeec7acd7c52759fc4c7ec563c7fc9c06fce77dfcb3cdfcfba3b5fba4ba2be54e6be1b17babba838bfd0643fd1afd378ba5be7b08bb23ed3d26331821706a853b08a053 (by decide +kernel)
  have h := advance (base := 3067) (i := 983) hp h 0xef6cccb5fba4ba246abbf74e74b147490be1fd2c7aba852ea757a6133182633aa0bb2be7ba5afdabe85875c94116586e0c98086d89ee6f251928d5d81eb237 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section984 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 984, Sat v (unpack (saved i))) :
    ∀ i < 1008, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 984) hp h 0xef69cd86e9cf9d9c7ec566d8c577f8e0c6f2519bd7a6b9431ec0c923b5d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 985) hp h 0xef6a5674e74bc40cd7ce7cc4fd3bd5abcb11a73b8c133182632a9c483bad760fd40fa63432275cafbb88bd7bb0be939e8786d81cb519c170c45d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 986) hp h 0xba29cd9cfabcc7ec56c57e0cbd7943 (by decide +kernel)
  have h := advance (base := 3067) (i := 987) hp h 0xef6ccc1822011ca7ea7ee5cf85fc7dc5716721f237597632633aa00165890c9fd6be1bd5bb2be7ba541c941 (by decide +kernel)
  have h := advance (base := 3067) (i := 988) hp h 0xef6fabc7dcbecd2cb3c54c53ced544c5cfd25f9781f6ea17c51fc03c352974e74bc13a9952f52e7a6a56c7acd7ce7fd50f986e6d85195cf70efd7133a75ba8be1ba2a73 (by decide +kernel)
  have h := advance (base := 3067) (i := 989) hp h 0xef6cccfd8cad1477c27ca14e5b19967e97ea7eec405b6c7bcd7c7dcbec57bd5be13d2bb2bdfbe7b8bb737f480928f9ed (by decide +kernel)
  have h := advance (base := 3067) (i := 990) hp h 0xef6cccfd8cad1477c27ca14e5b19957e97ec7eec403c25b6c7acd7c7ec56c573cdfd9badba2e0cbda807bd7b899ef7f228f (by decide +kernel)
  have h := advance (base := 3067) (i := 991) hp h 0xef6cccfd8cad147ce07ec7eac56c543c73c37efc587eec573c9fda9aa9a89a642a424418bacba8ba2bf5 (by decide +kernel)
  have h := advance (base := 3067) (i := 992) hp h 0xef6cccbd1512bf5b75fdbfd89dab94ce7cad7c3b08ce03eb3ed3f83c93fbbacbba (by decide +kernel)
  have h := advance (base := 3067) (i := 993) hp h 0xef6cccc6cfdbfd82dbce775a289cad6131487c37cc0efbb469804254446dba5fdcba8bb74249e23f73ed907782bd3b08a16bacbb229582a42930305e7d527e2ef60411e0bb70120a1e38c506f673 (by decide +kernel)
  have h := advance (base := 3067) (i := 994) hp h 0x6af5762dbc6c6addaebd880901e0137ba6b2 (by decide +kernel)
  have h := advance (base := 3067) (i := 995) hp h 0xb904cd46aa4584b2dd60111ffde08f06183c83a4d94f7ba84efba5a42dae (by decide +kernel)
  have h := advance (base := 3067) (i := 996) hp h 0xbd1bf5b753ebbacb94bba3fb3f8 (by decide +kernel)
  have h := advance (base := 3067) (i := 997) hp h 0xef6cccb21fdbfd87caa4546aba3ce7cad6131487c25967c374e8626980425443e4b5f0ef490bbefdfc6cbb42dbba546dfe0ba8bb74249743f73ed782bd3272bb2bac9e24299077d527e2ef60412211e0db0bb52170120a1e35c56dafdd (by decide +kernel)
  have h := advance (base := 3067) (i := 998) hp h 0xef6cccbaccad1477c3ce0996995b41b433c33d23c2bf2c547cabc07ea9aa9a820a409ce77c6206474478b754fabb7daeb9f4297d527e2ef30d6047998ad06b1e2a3cc6ca741ef67a (by decide +kernel)
  have h := advance (base := 3067) (i := 999) hp h 0xef6cccc32bb2fd8c33613147148ce05b169885f996042157544b435b481954cbf2058b089bf6501ac9790dd5218ed5d0701206fe2b4cbe0c6ea3c1e28ac5c52e66da295 (by decide +kernel)
  have h := advance (base := 3067) (i := 1000) hp h 0xef6cccfdbfd874e9a8ce7cad6137c30efbb7ce06980423f7b43b47782272a169e27c54243edfe3bd3bd8c6c907a3cb954264357d227b2e66028ac11e1e20bb206701 (by decide +kernel)
  have h := advance (base := 3067) (i := 1001) hp h 0xef68a92e6fd827b295cad15385f6da5c55210dd (by decide +kernel)
  have h := advance (base := 3067) (i := 1002) hp h 0xef6ccca3da3e8a5a3ffd8c3b3fc3ff06bcdcced8e97c45963f043567874ba7b019ebd7d21f15943279ad22020c1349492027010cc5d05d9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1003) hp h 0xef6cccfdbfd82778629aa9a89a6ce7cad6131487c27c3ce06989950425443e63e0b4fbc7490bbd2762749edfe1fe4bdbba8bf4cec4cd8133c7bd00583eb405b97b054c1bd3977fe52dc6027c6c3882aa1705e2729e6fe679511e08eb9c9536b040690f07e7d20bb70120c2531e456a67155a (by decide +kernel)
  have h := advance (base := 3067) (i := 1004) hp h 0xef6ccc3242779aa9a8fdbfd83253e4ce7cad7c3494ce0fe7bd1512b75bc33ebdae3c7a424762ddfe0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1005) hp h 0xef6ccc2e6fd87ce27b147862fe87d07f5431fe52956da8a95c55210d814cc383fcb9742a433978 (by decide +kernel)
  have h := advance (base := 3067) (i := 1006) hp h 0xef6ccc79511e08e04ab999546af80290d07e0bb701577004fd8cad14a85f99f2064011e27d020c25367155a56a (by decide +kernel)
  have h := advance (base := 3067) (i := 1007) hp h 0xef6cccc32ab3fd85133f6c3bc339a16131471487c45967c37cc69874bb6c0421575449a60ef60254c3e0782bca272b919e882a05e2dc01959464afeaa3d8a5a40a423fc06bc6f8e91aa3f0431a7997a7d00de5215d070120c1f1678 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1008 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1008, Sat v (unpack (saved i))) :
    ∀ i < 1032, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1008) hp h 0xef6ccc513fdbfd87cece7cad1487c39a8ce0544c423e0b75b8c490bcab94bc0b9196abb3ba2fe9a49813058febc383fbbbaa4b3c94314097d0330 (by decide +kernel)
  have h := advance (base := 3067) (i := 1009) hp h 0xef6cccc38cad7c47c37ca3e0ce09aa4903fbbbaa4b3c93f03febbca4c3ca4357d29ad3304023f5bbdbb4bb3bf2becbd4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1010) hp h 0xb43b41bf2becbd4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1011) hp h 0x83040805e3f0fee6afba208ebb3a3b (by decide +kernel)
  have h := advance (base := 3067) (i := 1012) hp h 0xef6ccccad6137c4ce0698042602fed7c599ffefb9c4e8ebd7953f0a44c4f (by decide +kernel)
  have h := advance (base := 3067) (i := 1013) hp h 0xef6cccc7db9cbe84e8cad6131477c47c3c3bc4944b7dbebdbd0ce085f9957eac423c25393f0b97ce7b8c7cac4f3c93fc96b7f5a44a4bc382e014c8d62950d820a6da5211e35c5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1014) hp h 0xef6cccbd4bd0cad613148c6f2db513becbad43842bb9785fb9cb117ce7fe90b94f9a653c3f554483005e07e7d427d2ec60311e0bb70120a1e367220d25856b55a (by decide +kernel)
  have h := advance (base := 3067) (i := 1015) hp h 0xef6ccc7c5c3b7cc1477c4ff1c3699f9a174e862cedce74084060efb993f07d278227b2722e6ba2834bb35479e0b9241e6d68307f9b93ff2bf6bb0b75b9490905b05e42043b97a2116607d51be27e2ed0de5215d070120a1e35c56da2973058c367206f (by decide +kernel)
  have h := advance (base := 3067) (i := 1016) hp h 0xef6cccfdbfd8ce7cad6131471487c27c36980425443e6c423e0b8c490fecff07f5ff196e854ff3c3814a14cab78040d83f5bb4ba52e629c0860655560dcfe5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1017) hp h 0xef6ccc3249a6325a212746acc4a3e16aec4f3f0ebdbca9ef8075766b301e013 (by decide +kernel)
  have h := advance (base := 3067) (i := 1018) hp h 0xef6cccc323248629aa9a89a6fd8325866cad6131477c47c3ce06983e00422779abfe83e6ff4cecc6cc6ecb02ddbd6b4197183414859615760154454c06105864e11f7b8ff508fa468aa41cbca3f0ebd9b72df8e806b64b1a80db5216795d070120a1efa76a77b75bd0bf6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1019) hp h 0xef6cccb9cb99cdbc47ff6fd885f7c57cc7ce1477c215099f4084043e74253e57f4bcdbf6bd042b40aa412dd8a42916da5c55210db974 (by decide +kernel)
  have h := advance (base := 3067) (i := 1020) hp h 0xef6ccccdbc6cff7bd8ff6fd885fcedc4aebd7c47c21504e83e13f0972afdc4f0dba445212dd8a42915c56da (by decide +kernel)
  have h := advance (base := 3067) (i := 1021) hp h 0xef64b9ff6fd8cd7b91b947cccadbf17fc96a3f642569885f9959e0c383cf6db08614ca4f0d85215c50411e4266746 (by decide +kernel)
  have h := advance (base := 3067) (i := 1022) hp h 0xef6cccff6fdbfd87ccce7cad7c27ca995b733c23cfbb4bb0ff844bb9c40899f14a7c5f34ff9bd4b76badbb73cd3f9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1023) hp h 0xbd0bd4b97bad3fa3cd3f9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1024) hp h 0xef6cccff6fdbfd87ce7ccce7cad7c47c2995ffa3f03e7425ebdbb7ff7ffbbf6bb0bcd4833e53cd (by decide +kernel)
  have h := advance (base := 3067) (i := 1025) hp h 0xef6cccc32be8ffcbb0b7fff6fdbfd87d21507cece7cad1477c25b38649adb7a9955b4430bbab4f9c33e73fd3609767f47c53930db25e9d499f8745216dab6b5c59e61e21e490f2066b067c08e077 (by decide +kernel)
  have h := advance (base := 3067) (i := 1026) hp h 0xef6cccc32ff6fdbfd8c5ab887cece7cad1477c2bf15b185f3e75b4bd026db9742b96b7f49d46da6e33fac3814c0d85217415c525e1de1e4a31a4e7d24329ad (by decide +kernel)
  have h := advance (base := 3067) (i := 1027) hp h 0x5726da5746e308b1de06508403f85473925d (by decide +kernel)
  have h := advance (base := 3067) (i := 1028) hp h 0xef6cccc32ff6fdbfd8ffc7ca7ccce7cad512b73ce05b169885f995b76b43bb45b4b4fbb744ba3bb9026db9cbc7988ffdffe40843099f9ad14a7c57d2153804a16a311b70e8554525fff2899cc9e6bbd (by decide +kernel)
  have h := advance (base := 3067) (i := 1029) hp h 0xc4f408a44b9c2e0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1030) hp h 0xef6ffc001000ff6fd8bc7cdbc47c6c1507ca7cc14e41741985f7c5bd89adc4d9a18097d29ed4356dd40fa438a45c55210db972 (by decide +kernel)
  have h := advance (base := 3067) (i := 1031) hp h 0xef6cccff6fd8150cad7c285fffc001000c477c599f9a1b6b003000b5f3e1c4ab9a456a3fb9cbef8a4408ba03e740f7ce42bb039769d40db6da5215c5 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1032 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1032, Sat v (unpack (saved i))) :
    ∀ i < 1056, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1032) hp h 0xef6ccc004000ff6fdbfd8150ce7cad7c274b85f996995c40b5f3e10efb4fb88bebc4abf1500bb2bba3d23e73fdb037c59d499f9a16dab6b782a3f2729e69760db25e5215c51e21e420667c22607708e6b0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1033) hp h 0xef6005000004000ff6fdbfd8bcabc71507cace7cad41ddb685fc4f3f37c59a19a340db9fa42bf5ba141241fbb5afeb902dd8a42916da5c55210db973 (by decide +kernel)
  have h := advance (base := 3067) (i := 1034) hp h 0xa53bacbba2681e6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1035) hp h 0xef6cccc32006000005000004000ff6fdbfd899fbca7cace7cad14c7c5a2441dce09975b169885f996c472c33c93d25b46dab9126dbb596985041f0d83d45215c557257408b0650415567440dc007000bf5bd3a514c11e5262 (by decide +kernel)
  have h := advance (base := 3067) (i := 1036) hp h 0xef6004000ff6fdbfd87ccce7cadce03c600600099f14a7c5c470080002899ccbc04093c9005000bcab917fa9e2bb7ba8bf5bacbba9e4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1037) hp h 0xef6cccc328779e8009000004000fdbfd8866982bc0ce7cad26d9cc4916986da9e0a146e38004004349af1537d00e21b4a2e653fff1de5e7266 (by decide +kernel)
  have h := advance (base := 3067) (i := 1038) hp h 0xef6cccc32009000004000ff6fdbfd87cace7cad7d0153b6f5b169885fa2ebb35b426d85d4039a114a7c580200a000c47a142896db086b916e3bca1de1b7266554065853c7dfff5e70e2982 (by decide +kernel)
  have h := advance (base := 3067) (i := 1039) hp h 0xef6cccc32009000004000ff6fdbfd8c51c38bc0b1a7ccce7cad14a4909cc5b185f99500a0006da5b4b538749c585e00b0009af4343e8400427bb839035ea4d96c0d85217425c525e1e4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1040) hp h 0xef6c4999f009000fd8b997c5cad14a80214c69800a00000c000c7d4079af0868531531b7065554 (by decide +kernel)
  have h := advance (base := 3067) (i := 1041) hp h 0xef6ccc009000004000ff6fd8513150cad1477c285f995c403e1b53b88c4abf1459b99ba100d000c53ab5404bc0c389a33e5a40412bcd7f29d46da7cc3f6427b948a45c55210db975 (by decide +kernel)
  have h := advance (base := 3067) (i := 1042) hp h 0xef600e000009000004000bcaff6fdbce7fd8cad85f1507ca41db6f41bc4fbb3971bc99afb910db7d0c4743314e8079ef6dd5217c59a3412a448a45c5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1043) hp h 0xef6cccc3200f000b7ca2e431b8c61ac4f3c94aa53e537bcdcad14774b7f20f30ef5fc0045706e851a03a9bb7da9c07df7e1ba2a49bc98071224333d40b39719c92180db5e6263bd4bb0bcab919efbb328fce769b (by decide +kernel)
  have h := advance (base := 3067) (i := 1044) hp h 0xef6cccc3200f00061a9af5370efa315fc0045704353ca9c17dfba58093349ed41928fc4d69b9b9ce77dabb4b90 (by decide +kernel)
  have h := advance (base := 3067) (i := 1045) hp h 0xc7dcbebe7be1bb2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1046) hp h 0xef6cccc3200f000c7a9e21bf5b4c6c850492bb4491aec030272289b9455300f4fb658662bbd1b8b973931c24b9bcd6644b7bd0bb2b813653417571568650efcad6dac069966e33d2891409 (by decide +kernel)
  have h := advance (base := 3067) (i := 1047) hp h 0xef6cccc3200f0003ca3d33d461a511c6cbd79c15377e1cad74b0f39c87dfa462db11e15e7e60130000120007eace7969bb8bb70d8babba8bd2bf5a0ea536e42ee51a0a41e55e5262 (by decide +kernel)
  have h := advance (base := 3067) (i := 1048) hp h 0xbd1b753eb3c7476fe0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1049) hp h 0xef6cccc3200f000cad6131477c27d0ce09975b174b85f99600853e53c5395b402126d5a47c3c427d254200657c0946c53ce010000bc7011000bcadae9b97dab917fa014000c583ee6c4ce7490bb5850bc041f5536bb9aa9a865d3e4494015000438b9f8a0bc427c9f417c1bbbd3bb2bf43d2bb74099e2891272 (by decide +kernel)
  have h := advance (base := 3067) (i := 1050) hp h 0xef640bbc2ba7a989963d2409 (by decide +kernel)
  have h := advance (base := 3067) (i := 1051) hp h 0xef600f000996c33ab2a1682c89163c888543c06c2ac0d52c28c0ff5f0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1052) hp h 0xef6ccc04a60d07767c2061e26f130c2ef (by decide +kernel)
  have h := advance (base := 3067) (i := 1053) hp h 0xef600f000c6cacabc0537a3c9500170003316277fd9df9072800180003d2aa081974b85f26d54363c82cab214d0ce11e52052d5c15f00190006e37b23038c22956fcb0830d3ed88cc855fc2d2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1054) hp h 0xef6ccc00f000c339a114da3c74b40d11e3e73ed52dbd06b95f4b970962a504a3077b2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1055) hp h 0xf000513b47aecbb5bb7c6c53744eb9f01a000bb2b56bd3b2d4c1516bc240b01b000ab282c63c543c0d143163320624386 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1056 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1056, Sat v (unpack (saved i))) :
    ∀ i < 1080, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1056) hp h 0xf00013c1ae53254f5f40470622a57942e584a (by decide +kernel)
  have h := advance (base := 3067) (i := 1057) hp h 0xef6ccc00f000aecc40c6c01c000b89ba8bf4a86494813a993c7bd3b2d54374b4c13ae3eb3296b963757c093c11cb5582bc609b01d000191aae4c94a549cb9fa3e2e211e2a452d5f4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1058) hp h 0xef600f000624c7ac6c86f28c163bb4950b95c2a0ce5205c16e36fc4269a88c27b204a09b0776c568321b21f1d91dba16a24ab26bb096 (by decide +kernel)
  have h := advance (base := 3067) (i := 1059) hp h 0xef62e2aecbb3bec51160028c289b9fc2a30d79e2eb2e8ba8bb79e290701f0009da4c1bd2bd3ba0bb2bac40fb159a1ab2a163fdc2c3d25f9777 (by decide +kernel)
  have h := advance (base := 3067) (i := 1060) hp h 0x2dba3ea4cbbc (by decide +kernel)
  have h := advance (base := 3067) (i := 1061) hp h 0x5f05f4c6c0210002a52a4020000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1062) hp h 0xef6cccc3200f00053cc6cbe9c7abdb369c9174b61abb6bb349175a44fc33cdc4fabbdab282c7fd9df0ff0fbc0d7b27b654381430730b05da98b97b9c087473bd0bd369e48f3834c13867e8320287b56757365 (by decide +kernel)
  have h := advance (base := 3067) (i := 1063) hp h 0xef674b28775702300062739739a320365b56 (by decide +kernel)
  have h := advance (base := 3067) (i := 1064) hp h 0xef6cccc3200f000be7bd3b2daec490a545373ca3aebbd61abb64c102200074b75ac33cdccdda99a989d3ab2953b9fba8bb782c47348f7e8024000300609128c0d0ce54352005d09057a57069e388386322320928b56c1c3651e87575c68666d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 1065) hp h 0xef6ccc00f00074bc1baeca54613aa0a9a75a0f0777baccbfbba7513413939079df0ffc0d0ce54352005d5da07771ec1c21b1e85625c655d6d8668 (by decide +kernel)
  have h := advance (base := 3067) (i := 1066) hp h 0xef600f000bca3caaec537c6c021000600025000518bf4bb2b81b47bb744e79cba040f9a1ab282c937a16c2c5f9c0e0260005f028cc2a1077775433d263705d3ed3fd09b6c8bba295bac2e646d (by decide +kernel)
  have h := advance (base := 3067) (i := 1067) hp h 0xef600f000bb2b813cac6caec02100011e5187a2a523d3888996c13a9abacbbaa181d96e521b51a5d17060bb341907393 (by decide +kernel)
  have h := advance (base := 3067) (i := 1068) hp h 0xef600f0003d2996888c131c46da51a5d12b3706341a34 (by decide +kernel)
  have h := advance (base := 3067) (i := 1069) hp h 0xef6ccc00f000aecaa7016000490c6c53785055365801e0003ca02700052c52dc0626c02100011e16314d62462532932bc44b8e9c1ab2028000bd34c03883ed3869da358ba8bb790482c029000a01a513201261431b81bf5434b705cbd0662b97 (by decide +kernel)
  have h := advance (base := 3067) (i := 1070) hp h 0xef6ccc00f00087269e3279d985f6d8081570c33cdbcdccad578579c5c53728ab8c624ce77eb163bbdc0d953b9a5430ce5205c603b8b81e8bc99d3c1cb907f371c71ebb4a98a9a320ba539702a000627bf5bcdbacb94bbaab382d7ff05d9e1087 (by decide +kernel)
  have h := advance (base := 3067) (i := 1071) hp h 0xf000bb2b56ce0be7bd3320c13cdccd9954b8e4c0386624163c0d11e0ce18152d52054f06209002b00086f28c5c1c2a2ae7756ee0451e207021b683 (by decide +kernel)
  have h := advance (base := 3067) (i := 1072) hp h 0xef600f00086f9cc28c9d0996bc0c2ac13cdccdf9549fa2ae775479bf4bd3bc6464a0232238862416311e0ce52d5200455c10706ee6831e221b (by decide +kernel)
  have h := advance (base := 3067) (i := 1073) hp h 0xf00062402b000163090c0d062184551 (by decide +kernel)
  have h := advance (base := 3067) (i := 1074) hp h 0xef600f000c0d11e81418081552d479cbd5f0bf483f74ebd3339388 (by decide +kernel)
  have h := advance (base := 3067) (i := 1075) hp h 0xef6cccc3200f000814180815ce0812347329513c94447479cbdc13cdbcdccdfcd9cad446511b95494bf483fb8e537490bbeaeda554a4bd3847a3fbc63883ed02c0004643223393d292886270302d000cab1ca5d151e (by decide +kernel)
  have h := advance (base := 3067) (i := 1076) hp h 0xef6cccc3200f0007f834732953946e620b8d4463edce7511ca24903d2bbe996cdbcdca98b91a3f030000a5402d000c8154738836515f19bb764799fa91fc06cabc1c52c51e1e85f05c67576d8866 (by decide +kernel)
  have h := advance (base := 3067) (i := 1077) hp h 0xef6cccc3200f000aecbb4a54491016000bbdbc053761a02a000ce0b44cdccdd847457a3f45bb9f7e435402c000aa002d00002e00002f000031000bd3bf4bb74799fa91fc06cabc1c52c51e1e85f05c60ff6d89e987b38f76b (by decide +kernel)
  have h := advance (base := 3067) (i := 1078) hp h 0xef600f00074b85f5f01ca6da53051a1325d11517008da (by decide +kernel)
  have h := advance (base := 3067) (i := 1079) hp h 0xef6cccc3200f000cdb5b11455b49b98e80330002912dd7978a70a551a2e16fc1ef21f5d170067c8da073151047132530 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1080 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1080, Sat v (unpack (saved i))) :
    ∀ i < 1104, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1080) hp h 0xef6ccc00f000378bcacdbcb074b99654363a329daeb9f03400041d3d240da5119612652d7975f02dd291 (by decide +kernel)
  have h := advance (base := 3067) (i := 1081) hp h 0xef6ccc8d38d53eddae9a1b9f40d (by decide +kernel)
  have h := advance (base := 3067) (i := 1082) hp h 0xef6ccc00f000bf1b2daa7be9a14b91bdbcdbcb04f6996543a7463a2a530d6fc1ef21faff823a0a6373ed3d240da5119612652d5f9783 (by decide +kernel)
  have h := advance (base := 3067) (i := 1083) hp h 0xf0003ed4f6cb054363718b823835aff034000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1084) hp h 0xef6cccc3200f000b9f537c404fb4f6cdbcecc6ccb0b884ce5b174b85f996bd85430350005b463a62426d82f0360007000b60380003d2bb240d966a511961260d552d5205f45c16e3891037000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1085) hp h 0xef6ccc00f000bca511016000aa7490bc7bbe5370320004cdb90a74bdbcdbc47cb0035000ce085f543872b08624b47039000c91c4ddae9853e58d36376b9aff4b970018d093291aae0b61322dd19121f5300e304752479c5c11e36ec (by decide +kernel)
  have h := advance (base := 3067) (i := 1086) hp h 0xef600f0004b04c7b8dcd0cddbd8c4285fc6c49ca3e7952e252d2d05fcc8588c6e35c152072d952 (by decide +kernel)
  have h := advance (base := 3067) (i := 1087) hp h 0xef6ccc00f000492ced74bc3b016000a7b5f08e914560d2953032e05947948a501a0a502851a6fa5aa1f17002205d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1088) hp h 0xf000c5ab9044e44bcddcedc49b87bb4c94ce0a7bbe8016000501b9514503c00052d5307997951367b1a4ba3e8a51563c90a543151a6fabf51f12205d17008d68e3c384383ff (by decide +kernel)
  have h := advance (base := 3067) (i := 1089) hp h 0xef6ccc00f000cddc91c4dbc703a000ac6016000ce074b85f9954e3a7d4193ccb9c33403b000aac3ebb0503d000c6ca74bd8b43abe914959a4584b1511a81320d112254d5305207a00635f05c107829567c2e07006ec5d11e4220 (by decide +kernel)
  have h := advance (base := 3067) (i := 1090) hp h 0x793a431264f3a52 (by decide +kernel)
  have h := advance (base := 3067) (i := 1091) hp h 0xef600f000cdcced74b996be8bd042b4eb3d303f00052d7975f02e0295 (by decide +kernel)
  have h := advance (base := 3067) (i := 1092) hp h 0xef600f000cdbc6ccb074ba74bd8543bcbafd4b04af03400083506064405f09c6656c81c3040000a3f7932dd52d2915f0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1093) hp h 0xef6cccc3200f000ce074b85fced52d11d3475f05f19534462959e60160002e690f79c3c712054f06207767c405ab714d2060ce1e25206ee5c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1094) hp h 0xef600f000cbebc0bb4a54a98b9f501b97bbb9e99e774e62d80d397337b76bb744f38f91f76bcabc1c87f51e1e86d85c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1095) hp h 0xef600f000b9c847953bb4a5452dba5b73334042000c33a98ab782fa1a93ac2cc1d5f9775c2acbf28c5f00430009e60ff90fc0d0ce54352005d5d907771cc1c21b1e85625c655d6d8668 (by decide +kernel)
  have h := advance (base := 3067) (i := 1096) hp h 0xef600f00052d044000cdc2e074b2955f0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1097) hp h 0xef6ccc00f000b473c7a99cedc5ac3b44bb94c563eb85fbe87db9f7b41aedaac3288d3637539b874c77008291916134a74c3bd414603e00098e0b6a430e921b1e25265c16e36ee2e82c188c (by decide +kernel)
  have h := advance (base := 3067) (i := 1098) hp h 0xb8d4c7c426378234bb (by decide +kernel)
  have h := advance (base := 3067) (i := 1099) hp h 0xef6ccc00f000cdccedc6f44b9f7c3b327aecbb4b9f85f995a7bbe23c27dbac6501872640539b979ce624bbb4a516383faae046000ba8bb7423950a3cb950ce79552052d5c16e38a060d7b28c61d8047000aaca0e5f988e0a278d72489e78fb0a3f240fba0436439 (by decide +kernel)
  have h := advance (base := 3067) (i := 1100) hp h 0xef6ccc00f000c5c953b9cb8d0ceaac520a0e5c15f96e378d90321b1d9a1a89e406 (by decide +kernel)
  have h := advance (base := 3067) (i := 1101) hp h 0xf0005f45f0bb4c0d86f28cbf2543c2a9f2049000cdcce0387048000b10 (by decide +kernel)
  have h := advance (base := 3067) (i := 1102) hp h 0xef600f00052dac6bbdbb4a54ba5045000b05624163c0d04a00074b75acdca9802b00084718109054f062 (by decide +kernel)
  have h := advance (base := 3067) (i := 1103) hp h 0xef600f00013ccef799b9fa86b92bb7aecbb3492491a3c44fbecbbd11e7959fa457b9aa989fe4323c29ad01600014d145ab93f79a88da7008ac1e20a521b51a5d1 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1104 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1104, Sat v (unpack (saved i))) :
    ∀ i < 1128, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1104) hp h 0xf000bb4bbd537a84501bf2ba5b97499bc604b00079511e600b9c14d52c532ab7c0613a82fa1ac2c78441304c0001c266405417290f0bb05c543143a988866e41d951a21b5d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1105) hp h 0xef6ccc00f000490aa7016000bc7bbd03a000cf503e000041000c3bb9004d000c29794a3fa438a7a3c2dba1acdcced8e9bb8bb7496ce0145a7ba4aa864a70a53c74c751aaac3ebb052e33056fa1f12205d170067c07304753213c1568e343840f9a18d6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1106) hp h 0xef6ccc00f000b9c4e8c7dc42327ceccdcc49c6fcb144bce085f9955439f74463c2aa764018c5556544ea4ed4ef4e204e000ce7cd11b3c36ab34d895e0d15205c16e389177f5f952d799a4a (by decide +kernel)
  have h := advance (base := 3067) (i := 1107) hp h 0xef600f000cdccedc49cb1ba8814c6cc36af6aecab4bdc85f996c7d54344bca136d0596379f76541b31b504f000b083ed3c93d2bb2967bdf0d5a4b5201225c152d6e35f989177f (by decide +kernel)
  have h := advance (base := 3067) (i := 1108) hp h 0xf000af29cb8f7c7fc56c3636a36e3c7c7ac7bcd7627050000ba8ab3170b9c18254305905a6376540750851b56866a12258752992372afaf43ed3c9bdc714cf03d2bb2967b2dbdf0d5a4b5201225d55c152d6e35f977f89140c43a7901e022f (by decide +kernel)
  have h := advance (base := 3067) (i := 1109) hp h 0xef600f0005d974b520cdb0d124e168c219d30cd0fa (by decide +kernel)
  have h := advance (base := 3067) (i := 1110) hp h 0xef600f0005f9777cbf2b229c5f105200051e71e23b2271f25c76d866987b55d76d563918078 (by decide +kernel)
  have h := advance (base := 3067) (i := 1111) hp h 0xf000c8181718455106305300052c52dc0610b1228881686e48fd51a0a40b75d21e3225 (by decide +kernel)
  have h := advance (base := 3067) (i := 1112) hp h 0xef6cccc3200f00037bb08bc7c7fc56b2461a62036a38c3c7c7ac7b050000c5c44a7e5459ae3051000c7dcbec54b1abe7a783c3bb2b81ba195984ba4546daf8bacc573d205400054354bc0c1821a2168b039d30fa1b965800dbfd0335c05bac062b252c29c5f1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1113) hp h 0xef600f000bca36abc7620c7acec05500036d3787f8c54168bd3a6b3c3182bb2959a450d112252052d5d95f946d450ba1af8c57c613d248577771e8172b223b2952f61ec86e6f26d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 1114) hp h 0xef600f000bc7620b9faf5c563c7ba8b13056000c7f050000b9caf2cbec543c3959ba4ba3ba54e6be5bab858afd1681820d1543520639fd09a8abea2216583506080891407868121f1db9ee08869b8712915c12af6e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1115) hp h 0xf000c91c4d4e34e1c7d45636dcb1b055433eb637 (by decide +kernel)
  have h := advance (base := 3067) (i := 1116) hp h 0xf000af1af29cb8f7654180ce08141b5be2075cdcc9545bb9c83d479bf4a8698eb2d13c0e93ae5325265f95d977571ccbfc171cb5c16e72cb2a41d166b56655d (by decide +kernel)
  have h := advance (base := 3067) (i := 1117) hp h 0xbf4ba1479af8c61 (by decide +kernel)
  have h := advance (base := 3067) (i := 1118) hp h 0xef600f000ac2479b4736ecde543862c61cd2cc5cb305a86e8fabc6375af90850754654666a568829c227477aa081b48ebf048781723b2b271c8865d96e451a (by decide +kernel)
  have h := advance (base := 3067) (i := 1119) hp h 0xf0008fa3759cf6560750851b40e713a5265325f978d6882271de6a529c8772c95c16e7 (by decide +kernel)
  have h := advance (base := 3067) (i := 1120) hp h 0xef6cccc32c2acbf2b26d827f28c6e729529c26d36e2cbb08669cd9cbe29751255da78b8e6fb9051cd075563 (by decide +kernel)
  have h := advance (base := 3067) (i := 1121) hp h 0xef600f0005d9ce036e71cc13cd9cbe23bbe12271f2b8e5d25c77036d8ac286e05d0007755f910b5320b790516da8613c (by decide +kernel)
  have h := advance (base := 3067) (i := 1122) hp h 0xef600f000c8105a638637059636ce09ad058000b42814180c44c42b5fcdeb9fcefc9505a000839b8e04e000af5cc8059000c7dcbebe7b17a78b8d83d05b0004f7a8498c98e05c000c6148581705e00052652051a0cd6e4886c062b252c29c5f10fa9dc16d0e9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1123) hp h 0xef6cccc3200f00019b14736e3c1ce018016d537c7dcbe3c2cdccdecd9c0c61aa78199c5cb8e15f1723899dc36262b0fa83cb4a05a000be7aeab8d05e00051e51ac976e49288862b7c0629f52c5f1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1124) hp h 0xef600f000c0c36e620cbea783c13c2199172060000b7662b375c614799fa91fc062b2cab23b52c29c51e1f25f15c70fa6d886e (by decide +kernel)
  have h := advance (base := 3067) (i := 1125) hp h 0xef600f0009fac06c2852c60079c2e629c5f10fa86e6d87345c72531f2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1126) hp h 0xef600f000b47c954474794174facbecd2cc5b87ce0180bcdaffc619adb1704e000cdecadc0cc81ce75370099cfaf8585871465a44c02061000a4895ca2a947236cab51e5c10a86ee8b62f62c98fa0b721f5d21db2278871e4c0652c6007a0487b71 (by decide +kernel)
  have h := advance (base := 3067) (i := 1127) hp h 0xf00091fcabc1a51e5de062000 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1128 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1128, Sat v (unpack (saved i))) :
    ∀ i < 1152, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1128) hp h 0xb76063000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1129) hp h 0xef6cccc3200f00036ece061a620c0ccbecd9b8e061000b42a7806400006500019b16d9dc0fa41519917262915dae39fec0611252c2cb5f129e (by decide +kernel)
  have h := advance (base := 3067) (i := 1130) hp h 0xf000af1af2be2ce0cdccdeb9c05a00045bb2d4793aeb7619b1b565400d0335b8c0611252c2cb5f42a4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1131) hp h 0xf000016000ac6bc7ca253704e000c7ac7bcd7ce7cd1cc4cb2620058000b9faf5ca1057000ce0cdc05f000543547c0cc0d009585c02066000b17cbea3f9cb36d8f7af30850fa0756a1686067000b48b4a91fb13c9787522551e5c10a8b9e3c59fac0652c60079c1e36f1bddb588b2128b0b2f0609301 (by decide +kernel)
  have h := advance (base := 3067) (i := 1132) hp h 0xce0b48cdbbdab90c7aaec (by decide +kernel)
  have h := advance (base := 3067) (i := 1133) hp h 0xef6cccc3200f000bcd506bdaaa7c367f3c7aa0aafeb039d3aec4d3b923e727f4efcdbc47c4f26d956a4285fba172b793aba52052d5c15f96e378588f (by decide +kernel)
  have h := advance (base := 3067) (i := 1134) hp h 0xef6cccc3200f000bd6b91a74c1b51ecdbcecc47cb05b185f700bdb5435b45c15d15d55d4bd1bf526d6e322e1d01d888f2529f01ef44f21f47832445eba193e78538fb1ca428497931a852d5f95faa0ea22637ac0cb518d4a9aa74b4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1135) hp h 0xef6ccc00f0005d920172506b000aecc7bb1517018254364205aa280850756a18752995c12af6e31db225686 (by decide +kernel)
  have h := advance (base := 3067) (i := 1136) hp h 0xef6ccc00f000ca2aa7beb069000bf5b2a512be1c36bcacbe8f79cb36e18b05800006a000b8947647895dbac45eba1af8cc7aba06c0005200d1170168b15b03c7b4b7aec4944a5b9095672b (by decide +kernel)
  have h := advance (base := 3067) (i := 1137) hp h 0xf0000d14f9ce973353c1b318db87ba9ba8620aec49406d000bc4512b9054772b637956dae (by decide +kernel)
  have h := advance (base := 3067) (i := 1138) hp h 0xef6cccc3200f000aed9ca36949427f324affb03af6ac4b94bdb8254b7cdbcb085f70026d5435c15d56376386e31d1a108989f178b5125f9dae52da43793 (by decide +kernel)
  have h := advance (base := 3067) (i := 1139) hp h 0xef6ccc00f000b89ba8a494f995d476512c36b5f201547bacbca83783b06e00052006f000c7ac7bcd1cb2ab305a0851b312252d5f977fb156a12998752af5c16e389689178b42a40b (by decide +kernel)
  have h := advance (base := 3067) (i := 1140) hp h 0xef6cccc3200f000620bf5b2a512bebbe1ca2aa7bcacbeaf38f79cb06900036e62727f06d00018c837555654070000bcdb75506bda3e5a0a9d69a8c7ac4dafeac4aecb92cdb85f26d4d34efa4295679372b52d5205f95c178b6e3896 (by decide +kernel)
  have h := advance (base := 3067) (i := 1141) hp h 0xef6cccc3200f000cdbcecc6cc6e51e5373e0a0ebe05b185f70044fbd60710005b45c15d45d126d1d01ca6e39f09ce896b75bc39a8a42ac479378b52d5f9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1142) hp h 0xf00086f28c9da5c1c2a6246e316389611e78b52d5f9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1143) hp h 0xef6ccc00f00054783fce7537ca2aa7930b893e5a0ac81bbb5d94fac4d814512bca837ac08236378da072000a3d0730009d38ff3815d1700320a9881a47148c (by decide +kernel)
  have h := advance (base := 3067) (i := 1144) hp h 0xef600f000c81642ca251c4abb89c6c4d0452417bf3bda4fba3c4859ad81701600053707100070f64041f8fd9d63c247148c81a32099774b85f3d45f05c1a5352d11e0d85e425f2ee1e50a4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1145) hp h 0x45c48c7e739b36721770d (by decide +kernel)
  have h := advance (base := 3067) (i := 1146) hp h 0xef6cccc3200f000bb5c6cbb451cb26bcd506bda4fb61361a9504aabbac210710004515dda54969075000543c0dcb10c00d81630bbc1c5e46249071e89da3937ff5c66d814325f627322b5a076000bc2ba7a989fcc0652c5f076bb2587b (by decide +kernel)
  have h := advance (base := 3067) (i := 1147) hp h 0xef6ccc00f000aa7bcd5373e5c4d9d33818ff5d1077000b91cdbc4774b7005f08d552d793a429a1b6c (by decide +kernel)
  have h := advance (base := 3067) (i := 1148) hp h 0xef6ccc00f000b26bcdaa7537ce7bf23e5bc0c4db75506a0a9a8ac407400007800086f28c9ce9da5c1c2abc36246e345fa42163ba1c0d11e54352d5f978b8969d6afe6c509b05d83189178541241f (by decide +kernel)
  have h := advance (base := 3067) (i := 1149) hp h 0x9ce9dabc36249561630ce (by decide +kernel)
  have h := advance (base := 3067) (i := 1150) hp h 0xef6ccc00f000bcdaa7537ce73e5c4d07900052051e51a07a000c976da91f85fa98cdb95924eb900ce163624386320bb592648c471 (by decide +kernel)
  have h := advance (base := 3067) (i := 1151) hp h 0xef6cccc3200f00052051e51a6133257330d1c976dac4016885f624620cdb347386ce7b8c320b56927bf5be1beb512cbeb87bca07b000b94bb9bb847dbab48e (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1152 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1152, Sat v (unpack (saved i))) :
    ∀ i < 1176, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1152) hp h 0xef600f000386ce7624872bba16385fc0dc33cdb543b94a55ab302b00009005d82d (by decide +kernel)
  have h := advance (base := 3067) (i := 1153) hp h 0xef6cccc3200f000cdbcd8a99320b8995db9424e81aa01494bb8aeda55c21c0d182c06c2abab5dd52c28cbc50c05f0c1c0ff1e89e15c61706d86298663a03d1758b5a367 (by decide +kernel)
  have h := advance (base := 3067) (i := 1154) hp h 0xef6ccc00f000ca2bc7bf5512bd1613ce7b89bba9d507c000494bc307d00007e00099774b85f5f01ca52d5d11227001518d38dcdaea4211e7930bbb90b94907bb81704270543d4661a531271c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1155) hp h 0xef6ccc00f000291168cdb51a2dd1226ec7971e3dae21f8d35d1700 (by decide +kernel)
  have h := advance (base := 3067) (i := 1156) hp h 0xef6ccc00f000c47c6ecb0ca2aa7147ba8b89a4988fbe05435370710007ed16308000037f37eb03b01b0c8253e7bab638637c4fbc5b0fa10daeba1a433f111e41252d5f9785 (by decide +kernel)
  have h := advance (base := 3067) (i := 1157) hp h 0xef6ccc00f000b05bc7ce728c28975a9ce86f147163ba9476c2abc45c1537bac9ea6e3bba629081000b90b94a3d11e52d5f42a43057ff9077b404a07768321b1d910d5f9a0e6b9096ab3a18 (by decide +kernel)
  have h := advance (base := 3067) (i := 1158) hp h 0xef6ccc00f000bf5b2a512bebbd1be1537aa7bcacbe07100007b000b48a4995d476bac47807f0009da624163c0d5430820005200d107a00018ddae637 (by decide +kernel)
  have h := advance (base := 3067) (i := 1159) hp h 0xf000cdbceccb0ce044f543b47dae97e6370df18d (by decide +kernel)
  have h := advance (base := 3067) (i := 1160) hp h 0xef6cdd85f1456df0a52a48a52e2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1161) hp h 0xf00052452051e51ac40be1bd1b2a512537c94447bcd733c97cbe084000b9508500023607a000af3aedcd1cc86e40cd0fa946cc47213eb3c7ce0886cdcc0645c52c48c5f42a42cb112547c8181a2b5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1162) hp h 0xef685f86f1cbcdccddcdea98c1771c5d9cc5cc6cc7af1af5af8b99b9fba1bf5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1163) hp h 0xf0001d19d0ce05d5af136dcdc0b7b99b05c0c54305a637075a0e10b775cbf66b55d566 (by decide +kernel)
  have h := advance (base := 3067) (i := 1164) hp h 0xf000543814180815812ce0cc7cb5bb2636c94cbdcdbcdccadb95b9883fbda499422ce78f7af19cbb99b2a0860005d908700071c5c181a23e22e5d50b710b775cbf6e72cb (by decide +kernel)
  have h := advance (base := 3067) (i := 1165) hp h 0xf000af8af1c94c6c5c1a3fcb5b95aedcd18f7af3cc75d971c0880002a42e86ee45c48c089000c0c0b75d522e23ea01c0652c6007a31e5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1166) hp h 0xf000c13cdccdea980870009dacbea3fba15c108a00028c163c2a11e2ae77552d6ee0451e207021b683 (by decide +kernel)
  have h := advance (base := 3067) (i := 1167) hp h 0xef6ccc00f000b90c94537b959da62446a0870005c108b000ce03c78133ebc565438d36376b9bc3700cb20930b65d5aed03d1d121b2a42e86ee1e2a4222e25272c (by decide +kernel)
  have h := advance (base := 3067) (i := 1168) hp h 0xef6ccc00f000bd1bcdbf5be1512b2a08600008c000cdbcecc6ecb0ce085fa7644fbe0543daeb4c8d363770018d5d51321d15302a42e879d0470936b9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1169) hp h 0xef6ccc00f0003c7a9985f1ca6da51a5d17008d33eb (by decide +kernel)
  have h := advance (base := 3067) (i := 1170) hp h 0xef6cccc3200f00086687208e000386ce0358320755a015f0c0652c (by decide +kernel)
  have h := advance (base := 3067) (i := 1171) hp h 0xef6cccc3200f000b94bf4aeda55496bc33373c6425ce0c4f460358320a01c06c2a52c28c5f07558666d8422b7abba451921c1cc971e851e5c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1172) hp h 0xef6ccc00f000ca2aa7bc7016000537068000bf5be1cbe512bc0083000bd1c94447bcd08d0009cbce708e000ce0cdbcdccdeb95954a55496bc346008f0008626d80900003866241630ce5205c61e8c1c71c03b08169e (by decide +kernel)
  have h := advance (base := 3067) (i := 1173) hp h 0xef600f00018081586285f6d8c7d4e0a59af1cbdc13cdd95686f83f1c4339886c0652c5f039a9e50ff0ce5205d95c671c1e8c1c (by decide +kernel)
  have h := advance (base := 3067) (i := 1174) hp h 0xef600f000c6cbb3bb4c33cdcbf68626d8b6fbf2b99bc3bc0ab5a5993cc1d092000c0dc810ff5471999e517262939e339b7abba451921c1cc971e851e5c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1175) hp h 0xef600f000490a554966d8cdc09300044d91ec1cc971e851e5c6 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1176 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1176, Sat v (unpack (saved i))) :
    ∀ i < 1200, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1176) hp h 0xf000c81547549199b6f46cb44bcab7f1a0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1177) hp h 0xef600f0006d8c13cdccda1c4c5cb8f886b8cc069d952c5f0094000ce79cf69b28a6209cdc610816f216bc5e9de9d17f816ec6209500081246e46cbf29894890e781852603ba6b71c23b1ec (by decide +kernel)
  have h := advance (base := 3067) (i := 1178) hp h 0xef600f000812815ce0cbdcdccadc5cb99537b8c9d918018154fcef83f339839abcbec989bd4be938ac7e39e62569f9cd16b081570ce70e7004a55526045775cbf84906209057b8c05c66d86e71ca8782c968429c07790d (by decide +kernel)
  have h := advance (base := 3067) (i := 1179) hp h 0xf000490a55bb3c6c5face0bbf4febec77550fbd4b97499bc612860b3028c02b75c651ec97928cdf464 (by decide +kernel)
  have h := advance (base := 3067) (i := 1180) hp h 0xc6f44d098000ce79cf36d620c61c7d16b46ebe7199b73 (by decide +kernel)
  have h := advance (base := 3067) (i := 1181) hp h 0xef600f0008626d8c13cdccddcd91c4c5cb99886b8cc0652c096000097000c0dc815475499d911209900091eba2c1cc97a5d51e5c61e82f2ce79cd620c7ebe9b8eb7c19e16d9dc (by decide +kernel)
  have h := advance (base := 3067) (i := 1182) hp h 0xef6cccc3200f0009f8b4436a866c06c2abb49bd52c28c38c3565f076987d (by decide +kernel)
  have h := advance (base := 3067) (i := 1183) hp h 0xf0001ca86e6da44fce0ce751acdc96a5d1b99097000c0dc811630bb0d862590990d5475e609b00044dbb3b6fbecbd438a2633391991724fe1d662c50fb97a2c499896bc66e3c0652c5f07733a1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1184) hp h 0xf000c06c2cc29abc332ce0c7d4e09fc8862ae88b5f92dab5f091000cadaf145189652d532a81537ce7bba11e13aa2c0bb90d17262939e339 (by decide +kernel)
  have h := advance (base := 3067) (i := 1185) hp h 0xf0004e039e8789e80ff90dc0d07754305d (by decide +kernel)
  have h := advance (base := 3067) (i := 1186) hp h 0xef6cccc3200f00046e8661ca66886e6dac13c33cdbcdc4fbbf2b91ce751ab99b94bc0bb34965d1ab5bbea1c831b6fbf0703bc509d00052c7755f0cbf55d56275576d09e00035abac815c0d0ff8783a03ac (by decide +kernel)
  have h := advance (base := 3067) (i := 1187) hp h 0xef6cccc3200f000c13cdbcdccddcdea9961ab9944f09a0001ca86e6dace751a4904965d1bbf70309c000bf6bc34604617e735787d09f0009f8812ba2c06c0dbb352c0bb5f090976938c (by decide +kernel)
  have h := advance (base := 3067) (i := 1188) hp h 0xef600f0000910000160005370a0000ce05b174b85f3c6b475b65f01ca6dace752d53051a4905d17008e08dc4319aa1513c9122132a4ba76bba42aceca3d433bbeb99795 (by decide +kernel)
  have h := advance (base := 3067) (i := 1189) hp h 0xef6ccc3c7a99c569957002018e08f94313ccce79cc3c9468b41bd6c6c8d3c42b8c9022952e6a4bbba42aa3d4332e0bbeb99 (by decide +kernel)
  have h := advance (base := 3067) (i := 1190) hp h 0xec7369163 (by decide +kernel)
  have h := advance (base := 3067) (i := 1191) hp h 0xef6ccc00f000b412e6a987313259d8bd04504fa29595dba13c72e83c6c5629764218c5556550a3000ce7cb2cc8af86386375dd1b6c42cf2b8c3f1b07b0fbf0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1192) hp h 0xf00052452051a9d8182b477330a554395fbd00df97ecec450ba18ad2e82976250a4000ba295a41cc57af8ce7163bb30ce94f (by decide +kernel)
  have h := advance (base := 3067) (i := 1193) hp h 0xc7ace7cd1c36af65f9ab341077f893 (by decide +kernel)
  have h := advance (base := 3067) (i := 1194) hp h 0xef6ccc00f000bd042abc732ab94bf60a6000b0cacdaedbbabb309ba3d843b9106260041cbca5503f0bb012388d2edc852d35fe (by decide +kernel)
  have h := advance (base := 3067) (i := 1195) hp h 0xef6ccc00f000aedbb309100075a09bb928435f604a06241e4b37b05503073052a7b2f4c9bad438aae1b18a02c11195f9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1196) hp h 0xbc79d844bb990a7000b97bac0a8000ce7cd1c36af5af15f9ab3c7d77fbe7893ba540e41c (by decide +kernel)
  have h := advance (base := 3067) (i := 1197) hp h 0xef600f00052c52d530c81468c0681226ca999bd9957e1b4f539ba2625afb168122132a4ba46a76bd041ccecc57450ba1af8ce7163bb411ea3b (by decide +kernel)
  have h := advance (base := 3067) (i := 1198) hp h 0xef64680910000a100085f9955c1ba29d83cc6bd57c09303d7322552215830aa00004779a8ab6ec2ddb940a9000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1199) hp h 0x6383f1b0fbf0637b07b8cc42 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1200 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1200, Sat v (unpack (saved i))) :
    ∀ i < 1224, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1200) hp h 0xef6ccccb5cb3cb218faacaaa3284a14c54a94dc4cf49b4924c4091000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1201) hp h 0xb2fbd4bd0cbf2a7230b979fc3c3c54517b2c84e1ac7bc3071f96fe3090ad0006383f0a103fc5f977f1d989121bc49af1b99 (by decide +kernel)
  have h := advance (base := 3067) (i := 1202) hp h 0xef6ccc9d84f8bd6a81becc6c60f0ae000bf2bee450ba1bac42a0a6000369bba9d0a3d4a960079d2e82e629727b295b0d0ac000b0882982888daaac854c55fcac82d0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1203) hp h 0xef600f000b478130a10000160000910003c7a998712af5439d8537c569971450a50005c16e30a20005d55d15d71d50ab000b41989bd6a81c6c1d19f15e80af00052d532122a4bbd00af2eaa533d41f52203840ac000c11cb211ebbaa3d (by decide +kernel)
  have h := advance (base := 3067) (i := 1204) hp h 0xc11cb218f11e13aa3bbb4bb3a84a81511 (by decide +kernel)
  have h := advance (base := 3067) (i := 1205) hp h 0xbb3cec3f54cda3bab511e14d (by decide +kernel)
  have h := advance (base := 3067) (i := 1206) hp h 0xef6ccc49bcec4316454c4ac8aaa0b10006383f00b20004f8becbd4bf2aca1a1a8913e (by decide +kernel)
  have h := advance (base := 3067) (i := 1207) hp h 0xf00052d530532b473c7813122132c56543a76a770b3000cd7ce7cb2af53706383f0b0db0c4f1bec4d4b41a47 (by decide +kernel)
  have h := advance (base := 3067) (i := 1208) hp h 0xef6cccc3200f000c7acd7ce7cd1cb2a993c7813c365f95b185fc56543ab35b4370af563877f26d40e3f0893b0db0c6e34f1bec5c14d4b4152095b733 (by decide +kernel)
  have h := advance (base := 3067) (i := 1209) hp h 0xef6ccc00f000468ba279aaaea9c52d9fdbb32e874b85f3f527d2972c1b0c5f9bdbbe20efcecab584394fb9214d41e0ce4385206be5c10966e30628a054f1191ae (by decide +kernel)
  have h := advance (base := 3067) (i := 1210) hp h 0xef600f000b473c7813a993c952dc5654374b85f9954315f46388e07d09f13f00b6000b41b43bd6becc6cbc3b0cbd479440e297384bf263e2e82e2295bc09562e0831b99ab520614d1e20ce6ee5205c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1211) hp h 0xef6ccc00f000b41b43a9852dbd6989bec74b5f6c6c4517941e249b4c4aaa18f8280e75265c16ee2eb2e62a7295b2fb08bf2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1212) hp h 0xcecc6ebdbbe0b2f (by decide +kernel)
  have h := advance (base := 3067) (i := 1213) hp h 0xef6cccc3200f0003248629a60a1000016000091000b47a9986629115174b26d9aa0b00003c94316bd8e057c093700b4c33b0b40000475f60b50004903690b7000c111460b621b0b8000ba279abb32e829758309b2eb2a70b900084394fb920620ce4b354f5201ae5c11916e3aae88d4c9c85acd5fe2d3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1214) hp h 0xef6ccc00f000c11cb34cd9f80ce11eaf1a9952052d79a74b57c5c15f02e86e329789858378709b5f95fe04a2c17b0aae8c44c96fbacd30b2d3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1215) hp h 0xef69dd3f058340809b99f05dab382b (by decide +kernel)
  have h := advance (base := 3067) (i := 1216) hp h 0xef600f000a99b4746885f07e08e6906af8ab2e82972c1b0c7335205c16f0e5579f78752d5f9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1217) hp h 0xef600f000cd7b90b9194fb92a3b3c6a99b47813abcb41bca4b38dc6bc85f99557c145700b9454346844b9fdaedb9c3360bb0006380bc0000bd00009b5832972e88aa0a51e251a21b5d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1218) hp h 0xef6ccc00f000b11c6cbb3abcce7cd13707ec371af5b0db0c1474f1b9f5374d4cdd44e629ce085fb47170b41a4795b1220d152d5205f95c1787e55 (by decide +kernel)
  have h := advance (base := 3067) (i := 1219) hp h 0xef600f000bbd4e0ab5bc84fa831407a499af3c68130ba00054364263e40e3c979da4bac419d127a533d4410bc5bf0bbe (by decide +kernel)
  have h := advance (base := 3067) (i := 1220) hp h 0xef600f000c7da99b478133c7b6fba22e6997b94543c560c0000b992e0a3d794bba047a4b5323c90b3000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1221) hp h 0x3c93fc79da3d11e (by decide +kernel)
  have h := advance (base := 3067) (i := 1222) hp h 0xef600f00052d79da998133c7b41b433c33c974b85f543c56bc8bd6becc544310b80005f4016000c6cbc36bd6389f17940933f01e2b0cbd46ee297384bf25c12e2295bc05209560c10000ce14d (by decide +kernel)
  have h := advance (base := 3067) (i := 1223) hp h 0xf0003c6a99b478138dc6bcb945430934c33c7c560bf000b6f4f8ba2bec3c3b0cbd4c54370297bf2ce72e8b08bc02950c1000c3814d2060c20000c300004711e532a3dbba0b3000 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1224 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1224, Sat v (unpack (saved i))) :
    ∀ i < 1248, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1224) hp h 0xbb7aeda4916311ea3b492bb30ba0000a1000a810c400013aa3ea3dbbaa4b3c93f0431638ac80ad000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1225) hp h 0xef600f000abeabc5374fba46a81bec625a49a9813ab0c3c699716b6420c5000c7bcb26380ac0003f03d43c9a4bbdfac4a5319d127 (by decide +kernel)
  have h := advance (base := 3067) (i := 1226) hp h 0xf0000470910000160004b9a495320a10000be0000c6000b6f19a837bb3125bd7cb2a4f6383cf3f0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1227) hp h 0xef600f000ca20910000ba000016000a990a1000b473c68138dc0be00085f995700b94b895430c40006429dd7126bc0930c700052d79a79d3c93f00b5000638aed0b800021b (by decide +kernel)
  have h := advance (base := 3067) (i := 1228) hp h 0xef6ccc00f000c573f03e7431a99b479f7b41b4381352d7942959ddac874b85fb94bec5435f60b500032a7125f4aed638acd9f121b1630b8000ec75205c15d76e388d0ae000c85bf25feb082d38282e5aaaba14c54a9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1229) hp h 0xef6ccccbf6d89fc1cab4329582582988dc855fca2e0ae000bf2ba1b084a9828aaa4c5ac8 (by decide +kernel)
  have h := advance (base := 3067) (i := 1230) hp h 0xf000bcd642c4f9fc9ddb94b43712aed8379d016321bec75205c15d76e31d90ca000896638a105f977f78b3fcac4b97 (by decide +kernel)
  have h := advance (base := 3067) (i := 1231) hp h 0xef6ccc00f0009f7a987993c32e6b413c6b478138dc2e89dd74b85f52dc54295a81becb945437005f15f45f660f64229e9f1b1cc7e0c9000c4f3c918c5556550cb000ce7cd1cb2c36af15f9ab3b9977fc498916e35c1520731c7b0ac00072d958af81b6cf2bdf95f (by decide +kernel)
  have h := advance (base := 3067) (i := 1232) hp h 0xef6cccc3200f000c5aaa70910000ba0000a1000016000a993c6b47813b898dc5370be0005b185f9955437000c40005b46429dd26d6257120c80000cc000468ba2afbabcbb321f168837cd1cb2122bd763852d3f05f93cf7879631db7366e35205c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1233) hp h 0xc4f3cf798a4f79f (by decide +kernel)
  have h := advance (base := 3067) (i := 1234) hp h 0xef6cccc3200f0008669bd468c287e19f8539a991823c661374b995543b4f642ba21325305f004779a7968abc6f6ec9815c15240e115419aabc3240ba0009d4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1235) hp h 0xef600f0003c6b47a990a100001600009100085f9955370ba0008135436420cd000cecc6cc6ebdba76bd6afbabcb412918374682ddbca0ce0004316bd0930cf0001686259ddebdbd4796a8dbe0047ac453419d141 (by decide +kernel)
  have h := advance (base := 3067) (i := 1236) hp h 0xaf8ba1b2fb9faf52f78b6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1237) hp h 0xf000ba29f846891ece0812afbc06c28c2acd0922c97cdec0c87152c60028c51e0fa79a5c15f18ab2e80a86f0b44bcab542ed5f62a70d100029e29f2f88b4c7ec80b1fbf6b1c (by decide +kernel)
  have h := advance (base := 3067) (i := 1238) hp h 0xf00029590229c5f16db0fac0c54305a07538588129a6fb1cd56355d669 (by decide +kernel)
  have h := advance (base := 3067) (i := 1239) hp h 0xef600f000b6f4f8ba2989bec995887b502c99f7cdccadc2a4576e7c5c5376da5c128c52651eaf16200e7c97cc516b1b45af92402a00d655c7ebe9bf2b0844a (by decide +kernel)
  have h := advance (base := 3067) (i := 1240) hp h 0xf000c61cbf46ebf20d30002e62b20d400046cc5eaf68f94624897a1924818c97c0c51e0b75c15d26ee2271e4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1241) hp h 0xf000aedce0cd7cd1cb2cdccddcde5f9c5cb99ba1775b8caf1af8c7dcc8c6146ebf2b1a38b0d50000870008755205f10cd0fa (by decide +kernel)
  have h := advance (base := 3067) (i := 1242) hp h 0xce0c33cdc44db99ab50d6000ce79cc28cbb4c2abf2775bc05f9a1cc2c (by decide +kernel)
  have h := advance (base := 3067) (i := 1243) hp h 0xf000163ce028c0cec13c2a5207755c10450702ae6ee1e221b684 (by decide +kernel)
  have h := advance (base := 3067) (i := 1244) hp h 0xf0006e3c7dcbec54c53c06c28ced3f552c600c5c491c7ace7af58f986e4e16e7a21ba23c30d7000be7b8d2c92f66050a673b8b40a86f6c0c54305a0756942ff2a71d559801f010568 (by decide +kernel)
  have h := advance (base := 3067) (i := 1245) hp h 0xf0000d8000aedaf1cd1cb2c7dcc55f9be798cb73775cbf0d90005c152651e0e7c971b45af65502a00d (by decide +kernel)
  have h := advance (base := 3067) (i := 1246) hp h 0xf000ce0ceccdccdd794c5cb994460d7000be9bd4b2fc7e9564619dd46e6250da0001cb86f871c17af1afbcc59890870005260e71b465500d02a5af (by decide +kernel)
  have h := advance (base := 3067) (i := 1247) hp h 0xce0c33cddab30db000600c29a4277fbc35f9cd3 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1248 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1248, Sat v (unpack (saved i))) :
    ∀ i < 1272, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1248) hp h 0xf000bd49dd625163af1c7dcd2be703300da8413a1b4655 (by decide +kernel)
  have h := advance (base := 3067) (i := 1249) hp h 0xf000af5af1af653c9cd45fbf2ba14e1b9f460c7daf8475b1ac5744f1723c9cecce0c5ab880d20000dc00052c52dc06125a4da9c4624899ff (by decide +kernel)
  have h := advance (base := 3067) (i := 1250) hp h 0xef600f000bc3bdac6f799a42c5ca4911e4467a760052cc0646128846e9ea6290dd000bf20de0009ccbc04079e89af90d0d00000bb886a1c6e51d951a21b5d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1251) hp h 0xf0000dc000ce052c52d532c33cdccddc06799c5cb992d7b8cab56085b89fc8860df000c7ec5ecd3cc99ce4e0be946c10b6e4620a814f851a6ee13abf25ddb1a17262916b9020b75d22271e4a4d0d4258229 (by decide +kernel)
  have h := advance (base := 3067) (i := 1252) hp h 0xf000016000ca20910005370d0000ce0cdccdd44f0a10000d20000e000044dbecb9fbb346cce7c5eaf5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1253) hp h 0xef6ccc00f000cdbcecc6c5b185fc7a493bd65b67e98f6af136dafb4abbe232721f168291bcd0e10002dda4995d1e30d16ec5205c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1254) hp h 0xaed4900e2000b94af14fabe24abbcd (by decide +kernel)
  have h := advance (base := 3067) (i := 1255) hp h 0xef600f000a989f73c373179985fc5452052daf15c15f9b996e377fc49891 (by decide +kernel)
  have h := advance (base := 3067) (i := 1256) hp h 0xf000c368f97ec370af6af53710e10000910000e200044eba0b9fb0fb0c0e3000c7abdaab3b4895da499cdcd1cb20e4000ba244bafbb9987121f168291af11220d11822afc7d52d5205435f95c163805a6e33f13f00751db68778741cba5b1a43422778e1de (by decide +kernel)
  have h := advance (base := 3067) (i := 1257) hp h 0x82bc38c47935cd74cd05d63eab549740e3f53cf787a4fbb0898bd46701d807f6954288c47b043a01c7901e0261bd0b9726356f01155e1e4266697 (by decide +kernel)
  have h := advance (base := 3067) (i := 1258) hp h 0xef600f0001076e3ce752d54388dbb95f977658f0e6000ab3c3399f74b4014085f06bd3f0096b0c04a2977b0305 (by decide +kernel)
  have h := advance (base := 3067) (i := 1259) hp h 0xef6ccc00f000077039c06cd75d290952cbb7aeda5570f9e038e2025f15d974b31f71db54c1c3601e83aa5c66d887d76938c (by decide +kernel)
  have h := advance (base := 3067) (i := 1260) hp h 0xef6cccc3200f0006d852d8660e7000c2acbf26d28cc331ca5f0ab35d175682b66855d5620e800005d04a5437b0c0d0ac0bb8c690938e39331f360b54 (by decide +kernel)
  have h := advance (base := 3067) (i := 1261) hp h 0xef600f0005c65c1cd7cec4cd1e885f86f497b90c6fc1cc339d5bebc5cab3b8d82b9355da71da9c31f48337dbb04afbd0bd4b978c00c054305d09038e39257b57038a69f (by decide +kernel)
  have h := advance (base := 3067) (i := 1262) hp h 0xef6ccc00f000ce75dd52d4ce497aa80ea0000e9000c2cc85a08a14a1e5feafbab3403c336bd8e07000965d104a21f7b01ef3056fb27d30bacd2d3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1263) hp h 0xef60d3ce7c974cdc7e965238bb8c6f3d044d99577691ea99c2abab28cbc55f00ff94b3403a06297fb9e1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1264) hp h 0xf00052dcecce7ced537497c5cb8d851c215536590eb00052051e0d10cec9716814d625ab3a14935c2c7235f941040e0ec0001b71bd4af66100f0547fb0497b03052975f00ff9e3b97bd0bb03cf5b002b (by decide +kernel)
  have h := advance (base := 3067) (i := 1265) hp h 0xef600f0006da6e5cec4cdcd786485f887b9194fb92b90c6fbb8bb7496aed497a5596acada9c31f44d4f99d51e7537bada4d96146837d5c6bc36efbab95dbcabcc520c12bc5b9c0ed0000d35ff1bd0046615700547fb6a01cc (by decide +kernel)
  have h := advance (base := 3067) (i := 1266) hp h 0xef6ccc00f0006297fcc06cd76134cd9e0bb90f0c6f2725f144d78252d9f84100546611bd125a503d0995a9947d3a0fc5340 (by decide +kernel)
  have h := advance (base := 3067) (i := 1267) hp h 0xef600f0000ee00051a6d85d11ca (by decide +kernel)
  have h := advance (base := 3067) (i := 1268) hp h 0xf000bc3ce9bcdce7537a3b94fb9495da49bb82d5babbc50ed0005ff12211e52c53016814dc060ef000625ab37fba149090bb7b178240e8c30f00009ddbd4bb03cf8871d96e521b51a5d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1269) hp h 0xf000c29a173f93cd7768871d96e521b51a5d10bb11e52d5f9c2c (by decide +kernel)
  have h := advance (base := 3067) (i := 1270) hp h 0xef600f0009ce9d028c86f9ccbc3c914a544fc6e4cf49ac2aba8ced0f2000457a14bbdab4bf6c3314d09699511e0ce062ffb52d5205504235c11236e32ec8a02c15f91191b1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1271) hp h 0xef600f000a14ab4c3314d74b11e5f052d (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1272 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1272, Sat v (unpack (saved i))) :
    ∀ i < 1296, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1272) hp h 0xef6ccc00f000afbbc74aba5d0160000e10000e500044ece7bb34902f2a3bb9194fb92843bca4b34c74af46944bb9cb9996ebcc0f1000bf6ba8b7cbad4c9b9fbd0bb733c6bdaaeb973909e390b0f30000f4000a1782b9353f93cd0f2000c0652c5f00ffc0d0ce5995205da71dc1c1e85c66d80fb7b00205a18c6025 (by decide +kernel)
  have h := advance (base := 3067) (i := 1273) hp h 0x1d921b891902b8cc5cc49 (by decide +kernel)
  have h := advance (base := 3067) (i := 1274) hp h 0xef600f000c4727bc51890cbf2c32bf2fa0160000e100009100044e77f5fc5f90f0a2ecd35f05f48e00f50000e50002959d086f9f1a814fabecba238460fb48ba995da49bc3799b0da9873145f107a107005204605436385d15d75c14750ca0001d5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1275) hp h 0xf000c065fc5f9c81a30cd3a088e07d00f50000e50000e10000f0a814fabecba244e8145f05f4ba995dbc3a9829586f9d09f173145f7003845204605d15d7b0d5c14751d5a106e363860f0ca000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1276) hp h 0xef6ccc00f000aa70e100009100044e0f5000ba2bec4fabc3b48b9495da4945f9f72e60e5000ce7bb8babb6f79952d107543a9874b85f5f07315205c16e32958965f40f60009f1384b0cb0fb2c0f7000ab39a30f8000c8588d3f03f13fcb9778bac43249d8bd0ba1412 (by decide +kernel)
  have h := advance (base := 3067) (i := 1277) hp h 0xf000c2854387110579611dc6f54d981be2bcd84d063798c4f4256424316bd098abc19a7870e18985246e35c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1278) hp h 0xef600f000cdbc6ccb00e100009100074b85fbd65435f0afb4ab2912dd0fa0005fa5fca2e8e06bd70009304779679cc6f981be2bcd84da2864211d54d063098abc19a0e15245c15d16ec21f1e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1279) hp h 0x42564283719dbca141a8d (by decide +kernel)
  have h := advance (base := 3067) (i := 1280) hp h 0xef600f000afb4abbc9537bcda492db122cdbc6e151168997abc6259ddbd4be0ac40fc000c4f3cf2e4bb0a53bca3d441b4339af8e07008a80a51e351a21f5d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1281) hp h 0xef600f000afbbc70e10000160009951459d80fd000bf6be2b7cbd0c6f8e0a778a62df7000a56fb51a1ef5d121f (by decide +kernel)
  have h := advance (base := 3067) (i := 1282) hp h 0xef600f000cdbc47c6cc6ecb00e100001600009100099785fbd65430fb00052d5347934abbc90fe0001ca6da51a5d17008d58e0b7cbcda491221518dc425c4fa442e49a34333d4a53b6d (by decide +kernel)
  have h := advance (base := 3067) (i := 1283) hp h 0xef600f0009d586e4e262016885f6d8af1c549cfc5769b57028a86209a0001823c3543ba24185786f2a5d091060837bcae0c1eb23771d5d95285200d195dbdaac299119c0ec (by decide +kernel)
  have h := advance (base := 3067) (i := 1284) hp h 0xf0006da5c16db6ddc4dba26e45208875a40d13cd02195abad483a4d9614680080d395dbdabf3b269e2bb03a4626bca2a01729d4b1a622c7d6ef8a72e0b99954af10ce163 (by decide +kernel)
  have h := advance (base := 3067) (i := 1285) hp h 0xbad483afb418be9bb0bd7a249ef1db91221f837681078060 (by decide +kernel)
  have h := advance (base := 3067) (i := 1286) hp h 0xef600f000c814d58143c3ba2afb1682918712af28f1010006e31020003cd995776a9a5f952d122a4ba49bdfbdabf6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1287) hp h 0xf0009cec7ec5ecd3c564e246cc6f49ec5c493c54490b8cc7a4aaafb168103000543549c0c87118291e9f8c97c06cbf51e52c5c10a86e9b48bda4b9b7c2cf2f76058bf19e130 (by decide +kernel)
  have h := advance (base := 3067) (i := 1288) hp h 0xf0000e1000091000ca20ff0000160005370f9000c7ecc6c564e2c6f49ec5cc54490b8cc7ace74aa620100000104000ba2bec3c30e0000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1289) hp h 0xef6ccc00f000aa892e8215d971d2372255d20b70b5c0c73f54359905a01f075563010695 (by decide +kernel)
  have h := advance (base := 3067) (i := 1290) hp h 0xef6ccc00f000ce9aa851a6d8bcdbc8620b88a08821b947f1aed37fcd737eb11bd71060003cd483bb0be9c7e3726298781702991222af52d1076e35f954378705a1db075225687 (by decide +kernel)
  have h := advance (base := 3067) (i := 1291) hp h 0xef6ccc00f0009d4aa8bc8cec6c68fe7f23e1418147c4a537b9940499fab3107000ce709b163bb3c0d82b54305d (by decide +kernel)
  have h := advance (base := 3067) (i := 1292) hp h 0xf000ce728c09b163bb3c2ac0d11e6e354352d05d5f982b7873f6898 (by decide +kernel)
  have h := advance (base := 3067) (i := 1293) hp h 0xef6ccc00f0006d8cecaa89d4bc8a088213246c68fe37fabc37e108000c562db7f2147537372109000aedcd7b116298782992af6e317012252d1075f954378705a1db075225687 (by decide +kernel)
  have h := advance (base := 3067) (i := 1294) hp h 0xef6ccc00f0009d4aa837f3686d382137e05963805ab0c6593f00851b73cf963bb00d35205c18756a3be9c7e371 (by decide +kernel)
  have h := advance (base := 3067) (i := 1295) hp h 0xef6ccc00f0009d4ce9aa836bb87a37b88a08cd7beb4d06e48875a410b000543816483a4dbb0bdfb8b10712511b1b77ac65900d0248b8 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1296 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1296, Sat v (unpack (saved i))) :
    ∀ i < 1320, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1296) hp h 0xef6ccc00f000ce9aa894eb8892ebd7b1110c000c062af52c2995f16db0fa1cbc0c0cdc175435205d971d10b000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1297) hp h 0xf000cec9d4bc824e10a00010d000cd7aed36b86f7fc5c153c5206220ce163 (by decide +kernel)
  have h := advance (base := 3067) (i := 1298) hp h 0xef600f0000d3cdbceccb085f995c7a5430be72b9549559534e69623cdc56965bc2cc5cb34907205d96383e551a6da9d49ccb01aff3704d9bdbb0c4e93f09633cf (by decide +kernel)
  have h := advance (base := 3067) (i := 1299) hp h 0xf000acabf178e5f952d1a1a53127 (by decide +kernel)
  have h := advance (base := 3067) (i := 1300) hp h 0xef6cccc3200f000bcdce9aa8105000ba9a4995d6d3a08b888213e19d4c4ab01b99babb4a10e000b94cdbc47cb09975b185f9955435b405963826d6591b737f37eb0db0f3f03f13cf3d43d0b024da4db63a83210f0005205c16e388f40389c645110000b9ca4f40812578152d5f9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1301) hp h 0xef6ccc00f000c065f946826c9f852d9bdb47a993c679f7e185f995a4f539b4f8163cf613ba25433f01456426386ba88dc110936e311e5c10a55248a58a6cecceda769830cf0000e115119aabc (by decide +kernel)
  have h := advance (base := 3067) (i := 1302) hp h 0xef6cccc32a993c66d88988666e326d (by decide +kernel)
  have h := advance (base := 3067) (i := 1303) hp h 0xef6ccc00f000468ce9aa8a37a0811200052c7875ff79a113000ce0812a9cc0cb540a88b97aa8ab6f060b2ed302 (by decide +kernel)
  have h := advance (base := 3067) (i := 1304) hp h 0xef6ccc00f000ce0cd7147cdbcdc44d812c0dc81163549aed152b94105000aff9d4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1305) hp h 0xef6cccc3200f0006d8105000ce9aa89dd8669d43e1a08b88324343b01c4aabc3567e1c5c539446622468114000b24bd7aca8fe201115000a993c699526d7008166e371a54388d22a6421dea3250350cb0f3f19971983d4110000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1306) hp h 0xef6ccc00f000b43a993c646885f9955c18165205437366383f03cf963bf1642964500ac419d503cf250c3f1b0f (by decide +kernel)
  have h := advance (base := 3067) (i := 1307) hp h 0xef6cccc3200f000ce9aa8105000b88b5f8213e19d4c4a324343b01c5c44611100035637eb0c11600011700091ec17c971cb51e5c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1308) hp h 0xf000ce0bc89d4cdbcdccd8cadc5cb8994e537446bdab26bf36228129f891ec7a3a4c0cc0dc06cbfc17c970fa16352c1cb51eaef8f65f35c15dd4530b72a12a06e95d42b22cf22bb5042e258b7f738489 (by decide +kernel)
  have h := advance (base := 3067) (i := 1309) hp h 0xef6ccc00f00061362236bc0cc0dcb0cb1cafc81163626b99549af1aef8f69ca152c7dcd24904530b70faacab1ab884895d25d4172b2473822722b258a4db5012552d5f15f35f98772a078e5c12b21de6e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1310) hp h 0xef6ccc00f000cb1caf9d4b8894eb89b99bd75ddb26cd736b11a00053c537802cad14785f7e98749cc9e8bc0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1311) hp h 0xef6995cdb453489818 (by decide +kernel)
  have h := advance (base := 3067) (i := 1312) hp h 0xef6ccc00f000b9451a6d8c7a4fbbcd7e9b2414753762644bb99af1c7dcd2cb3b1a63605a1723e50753cd685a4d7162271255d452d1d05f92a078e2b21de6e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1313) hp h 0xef600f0003a422b9af51a6d81d07192a022a25810500086e9f05d11debad483a4db50118000bdabf378e1e4119000c7abb06ecb4136a11b0002e0543b9911d000af1793cd252d5f9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1314) hp h 0xef6cccc3200f00051a6d89af32436b543497aef8f69ca866105000abc201119000b416c209411c000b5311d000cdb26d7000936e35d403dc9973811e000b26b89c4088b636c85cd2cb536daf8b08828aaab8c24c22ab24a245fa89852d425793c4fa44 (by decide +kernel)
  have h := advance (base := 3067) (i := 1315) hp h 0xcd7c50bd7c40b88 (by decide +kernel)
  have h := advance (base := 3067) (i := 1316) hp h 0xef6ccc00f0001de513cd34989afb26105000b94a08cb054363624cb8caaaa328284c84c64ca4bcb27 (by decide +kernel)
  have h := advance (base := 3067) (i := 1317) hp h 0xef6ccc00f000b26b94b89cdbcb0c405433256b88d263688b37e093700cb3c85b0c03d5d4bc0a10c99aaf12100022ab23b24a245fa89852d530425793c4fa40c6fa7913418faaa4c54a9a44 (by decide +kernel)
  have h := advance (base := 3067) (i := 1318) hp h 0xef6ccc00f000325c50aa88d2636c7d36b497700c11c33cdbcdca3cb9911eaf1a59ab552d70f83168205d07007709004590dc859e82bd6a0579570 (by decide +kernel)
  have h := advance (base := 3067) (i := 1319) hp h 0x70f6821230003e53e1c4ab9940490d83107705d (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1320 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1320, Sat v (unpack (saved i))) :
    ∀ i < 1344, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1320) hp h 0xc33cdcb99ab5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1321) hp h 0xef6ccc00f00010500011800051a6d89d4bc8324abc11b00054312000049736b874aca42f11f00028c9d09ce9ccc2abc3bc06e39e812400071003a5d421b6221d01d9163a1e63e831c48125000b531220003a422b9f022a2a0bf31dea2e6bd09357c03d58109b7381df2d378e258a4d1e46ec11e2e02e552db9904a5fa7b7f311f1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1322) hp h 0xf0002511f19580aa530047cac8a36ec2e5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1323) hp h 0xef600f000b9cbe84e8a7bc8551a6d803dcb1bf3bd41d5c99543b89a10638c11b2f2302a724d12700022af292454bd247a3a8a36ec11e52d5faa2c (by decide +kernel)
  have h := advance (base := 3067) (i := 1324) hp h 0xef6cccc3200f000aa96b88d25b185f51a0937005b403d7105d75d426d1d06e388bcd2cd3bc3128000cedaf24a272e21b4babf3b26bb022b2a14832522eca426f01e2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1325) hp h 0xef6995129000c403e5b893cdbf3483bb0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1326) hp h 0xf00022bc17c1c52821d21b9caaef1cb4535c11d02a12cf6e9cbf23e48ca01 (by decide +kernel)
  have h := advance (base := 3067) (i := 1327) hp h 0xf00070f0b7af2c0c73b54359905a01f075565010692 (by decide +kernel)
  have h := advance (base := 3067) (i := 1328) hp h 0xf00092e8215287f15d971d12b00021e5d45e412c0008f668228c163070c2a11e77652d045 (by decide +kernel)
  have h := advance (base := 3067) (i := 1329) hp h 0xf0007108f668270028c9cc163070c2abbd11e48352da9c045776 (by decide +kernel)
  have h := advance (base := 3067) (i := 1330) hp h 0xef600f00051a9955d4cdecd8705105000b87beb118000b89bf3ba121e5e412e00070f12c000af8cb5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1331) hp h 0xef6ccc00f00051a6d8118000105000bc89d4324abc126000119000b41ba512a000c13cdbcdccd8cadb99b9cb89537b26bdabf3622c7aa3cbb0993b7f48342ea9c5eb12d00012f0001d012b0002a171d2ec7206f0c1f1e2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1332) hp h 0xef65d9b7b99571dcdbcadc17c1c12b0000cb152105000bc83a471971021b9ca1cb1300005c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1333) hp h 0xef600f000aefaf2995cc5cdbcde453ba1489af8b7f99342e13100052851e0eec971b65b065302a00d (by decide +kernel)
  have h := advance (base := 3067) (i := 1334) hp h 0xef600f000995497cdbcad94fb94537b26bf362213200086f1635c10ce520 (by decide +kernel)
  have h := advance (base := 3067) (i := 1335) hp h 0xef6ccc00f000ced4831050001300001180004929d4133000816a9c3cd54385fc563e56366dd5c1bc37c2c11cb35201450ce4a20a59564ba8a6b262e22a1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1336) hp h 0xef6ccc00f0004831050001300001180009d4bc8324abc13400045acdec4f85f9955c1b538163cd524983be85433e50e1bf363619a425bfc59d (by decide +kernel)
  have h := advance (base := 3067) (i := 1337) hp h 0xef6ccc00f000b26b94b8997ecdbcb0c405e785f5437c251a87d636145c11cb5bfc0a50cec12954c6f9810e118faaab8c2d82a019ab2359d4254c54a9c4f958 (by decide +kernel)
  have h := advance (base := 3067) (i := 1338) hp h 0xef6ccc00f000cdcc4ac6fcb185f3e19815436dd7c20e16362a014518f0a5c122d8aaab8c (by decide +kernel)
  have h := advance (base := 3067) (i := 1339) hp h 0xef6ccc00f000c7d910324bc8abc1360003a4137000b999548020ce53c622163af1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1340) hp h 0xef6ccc00f000b1abc0cc59cc7207e93e51473cd5379616260d3172 (by decide +kernel)
  have h := advance (base := 3067) (i := 1341) hp h 0xf00052452051e4979d436b138000139000bb0bf34bab894a2c40cc5720 (by decide +kernel)
  have h := advance (base := 3067) (i := 1342) hp h 0xef600f0005c65c19d485f86fcdccdecd8cadb99b8994e537b26bdabf35ddc7aba1bb0af8cb511a00054305a0856a08778b7a59b1ac7d (by decide +kernel)
  have h := advance (base := 3067) (i := 1343) hp h 0xf0001050001300001180009d436b22313500013b00051e13a000c97924 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1344 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1344, Sat v (unpack (saved i))) :
    ∀ i < 1368, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1344) hp h 0xef6cccc3200f00051e9d4c9736b92413a000685039008537cad7c25b185fa085b40216e426d5a4 (by decide +kernel)
  have h := advance (base := 3067) (i := 1345) hp h 0xef600f0009955b0497cdbcdccde94fb940cebf3163ba1aefaf8453489b9caf2cc502a00d6531b69930ee (by decide +kernel)
  have h := advance (base := 3067) (i := 1346) hp h 0xef600f00052852252051e51a10500049213c000118000c979d413d00048373651c71021c23894a71a7417d053762213e0003cf816a9c3cd3e754385f145c566366dd0a5bc3c112a18a60ce2e2956 (by decide +kernel)
  have h := advance (base := 3067) (i := 1347) hp h 0xef65c186485f1cb86fcdecd8c17b89bdabf3c7aba113c0008f6af85d4cb5c570b50c35d971d3cf13b000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1348) hp h 0xef6ccc00f000105000118000bc89d436b13000013c00091214000052413f000cdcc4ac6fcb185f9953e19815436dd7c20e16362a053714518f0a5aacc122d8b8db5303968513a000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1349) hp h 0x141000c7ac50bdac40b89118000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1350) hp h 0xef600f00052051e51a105000142000c976da85fcdbcd8cadb89537bdac7a9509ca0ce16362238137d33c31f23994a (by decide +kernel)
  have h := advance (base := 3067) (i := 1351) hp h 0xef6ccc71d5d903b92e08132569d (by decide +kernel)
  have h := advance (base := 3067) (i := 1352) hp h 0xef687028e2906226d86f41e8a597eb (by decide +kernel)
  have h := advance (base := 3067) (i := 1353) hp h 0xef6cccc3200f000995b50142000105000497143000cdbcdccad4579cab94537bf361a144000c1c14500038133c35ea2e42e7e52b0c0652c5f07568666d85c61e8b7f489a57453 (by decide +kernel)
  have h := advance (base := 3067) (i := 1354) hp h 0xef6ccc00f0003251050003e13e537dc4a3cd31fb99a4d5b174b85f2de5f01ca52d5d111e12570020b25e5e40d802f00d6531b496d (by decide +kernel)
  have h := advance (base := 3067) (i := 1355) hp h 0xef600f0001420009ca49714300014600014700087028e69d29085f570cdbcdccad12500031fa9c579b94b9953736f483bf3622bb0163bc0c0d543a5909005d831 (by decide +kernel)
  have h := advance (base := 3067) (i := 1356) hp h 0x148000c7ac50bdac40b89 (by decide +kernel)
  have h := advance (base := 3067) (i := 1357) hp h 0xef6cccc3286687d75074b756105000cdbcdccd8b94c5cb874464f99bd356ba814200086ece7bb88813aa360b543ab7713b0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1358) hp h 0xf000c1cc9751e1e85c6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1359) hp h 0xef6cccc3200f00074b105000149000142000c33cdbcdccdecd8cadaa8bcd9d5b94c5cb8853792e7f137d37aab344661a62031f769ce7bb9bb4bb894f0f052c496bc3a55052935b504606597e71b735d14a0006d814b00071d91e5d9a9952047dbab0cebc592548b7234100ec000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1360) hp h 0xef6ccc00f00099514c000105000149000142000c13cdbcdccd8cad5f0bc8aa8bcd9d5b94c5cb8853752c52da087f1446620c06ce79f8887bb996abb4bb8a991c46e4a3bbab1ca51a11ebef5d10d80bb5e490925e1dea3033c373a0047dbc57fb48b0ef000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1361) hp h 0xef6ccc00f000105000149000aa8bcd3e1c4ab9914200014d00014c0005f052d9d537d31f5b185f5b66da1cace751a4925d170020b8e025e5e440199f8d5c47b94a3b96a11e0d8 (by decide +kernel)
  have h := advance (base := 3067) (i := 1362) hp h 0xf0009d46da1ca51a5d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1363) hp h 0xef6cccc3200f000ce9aa8324343aff10500014e0006d8e55a08b88bdbba8866abecec3567e1a9978737e53926d5f96256136e352d88dc44b8e0c4000cd7a3baed11e163 (by decide +kernel)
  have h := advance (base := 3067) (i := 1364) hp h 0xa3cb971e2b286f03a82ec2a1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1365) hp h 0xf00079352d5fa8a46f02ec2cc (by decide +kernel)
  have h := advance (base := 3067) (i := 1366) hp h 0xef6ccc00f00051a6e310500014e000badbe2513a8b14f000710c565d45d7bf6c6fb9c3248701d003a6229191500004983e5bdbaa988bac2c85cd2af216321b9d0c0d49a543636151000152000a417964a30474c9534aae140191 (by decide +kernel)
  have h := advance (base := 3067) (i := 1367) hp h 0xef6ccc00f000cdbcecbdbaff3e56b809303d52851e720cc5cb0543636c110ce953bbd9910ec191aae4c94a3955 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1368 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1368, Sat v (unpack (saved i))) :
    ∀ i < 1392, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1368) hp h 0xef6ccc00f00014e000badbe2513105000991bf6b7c3cd816c6f543c5c446b8d812aac3e09a69fd31da9c85f7e35396138e070014f0006228706bd0931530005c15285200ec7369633cf154000c5a94e72ab8eaae1916363e53e7affbd0ba8b970c4000cd794faee0ce163 (by decide +kernel)
  have h := advance (base := 3067) (i := 1369) hp h 0xf000affcd9ba8b8ea994b791e9d7c17c971cb51e5c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1370) hp h 0xf000c4092ea086e48872b72a2b28b8b02a00d65a (by decide +kernel)
  have h := advance (base := 3067) (i := 1371) hp h 0xef6ccc00f0005c16dd99552851ecd90ecc97b8e16daae3891911b815f5b0362aea928157000720636cc5543af2c0d163 (by decide +kernel)
  have h := advance (base := 3067) (i := 1372) hp h 0xef600f00028e85f86f1cbc13cdbcd8af2c171c494eb89cc571d8875d9c0652052c0cd0fa880b28b97aeec7ab135f1875 (by decide +kernel)
  have h := advance (base := 3067) (i := 1373) hp h 0xef600f00052852075074b0ec0cd105000cdbcd816d0fa7f1b88b0c9d7b8b74abf6bdf4d0cd794f9ca0ce163 (by decide +kernel)
  have h := advance (base := 3067) (i := 1374) hp h 0xef686485f6d8622105000cddcd814b000c17b881cb9d7b8bbdf4d0cd79ca7eda5b4e1b9f14e000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1375) hp h 0xef6cccc3200f00099562261ac13cd8cd994eb8e1560001580001590001c4887c0652c5f315b00071d15a0005d903bcc5081af269d75a (by decide +kernel)
  have h := advance (base := 3067) (i := 1376) hp h 0xef600f00071d92351a9955d9cdbcdccddcc5cc6457bbdba223c0a2c068871de2b16f0c1f1e2a3ba43bb3af6ce7 (by decide +kernel)
  have h := advance (base := 3067) (i := 1377) hp h 0xef600f000ce716321b99528cbb3682cdbc2aa3b07077611e04552d (by decide +kernel)
  have h := advance (base := 3067) (i := 1378) hp h 0xef600f0009f8887776995a996e45f9cd9cadba851a15d000534b8e5372371406221b55b910b16d9050b75d2225b13c7a65300d033 (by decide +kernel)
  have h := advance (base := 3067) (i := 1379) hp h 0xef6ccc00f000aa9a6751a6d8995c405e4cdbcdcb98c5c6968ba7ac2d72bf0c35d971d2be2d511b52d5f9776cbf6e9279105000b5f4466f3a56c7acd7ce7bd586e14e0009d49000a8c0c54381205a237e55075b1322559901f010563 (by decide +kernel)
  have h := advance (base := 3067) (i := 1380) hp h 0xef600f000622995cddcd8cd9b9fb8e15c00051a15d0006d8c1c870be7ba515e000af2af5cd2cb315f000c06cbf52c6e92cf2972f73899056057aa0a673f160000b8bb28bdf3a82a11d05d44d0cd712c000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1381) hp h 0xef6cccc3274b750866cdccd8105000c5cb874469bd76987f87d391390bb74f914e000ba8356 (by decide +kernel)
  have h := advance (base := 3067) (i := 1382) hp h 0xf00014f000c299d4cdd86eb9fce7373bc437a1620005f052c52dc0611e9f80bba9990bba9390bb7 (by decide +kernel)
  have h := advance (base := 3067) (i := 1383) hp h 0xef6ccc00f000105000bc814e000513bf6991be2a8bc6fb9c155000995c13c33cdbcddcadb9f537b7cc5c4461610003259d492ea08cd9b8e33c7f1620ce749294f373a5b3814b7bd0b97ab4a14bc41630006d86e414b00088771dc065d952c5205f00ce0ff91ea99ba9bb79e3390 (by decide +kernel)
  have h := advance (base := 3067) (i := 1384) hp h 0xef6c6ebbaaeea5686485f6d849286f14b000164000cddb904f9bb744f49949abbb91fa9a4809d737d31f3cb92348748292748eb7d (by decide +kernel)
  have h := advance (base := 3067) (i := 1385) hp h 0xef6cccc3200f0003259d437dcdbcad492baeb5f6da31f537b91beb92361a14b0002f27e4865a67383341b81bf1b54360 (by decide +kernel)
  have h := advance (base := 3067) (i := 1386) hp h 0xef600f0009958179fe864cd8c0cc0dc06164000105000b8716352cb219ca87c0fa5f3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1387) hp h 0xef600f000c9723b51e5c186485f164000105000ac6cdbcdccddcd8cad31f25ea37b8753737d5e4b21bd5beb62287c22acd7b91b9f16500036bb97b0314b0007a4a5b11b7edcb473d52d9ca8f65f30fac0c54363605a3e7075685565227b17cbeaf2693b9c010bf101fbb259a3d2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1388) hp h 0xef600f0006da86485f105000ac6cdbcdccd8492165000b87b91452beb48516700016800031f9ca163c0d0ce54352069d36fbbd7ed081570a5b03b71e724aa0bb2bf1b9c93b57909082f05d (by decide +kernel)
  have h := advance (base := 3067) (i := 1389) hp h 0xef600f00085fc33cdbcdccddcd8cadb8794e537b21bd5bebbedcd7b9194fb9fab91650004524856d8b98a3787c1660006222906f436b16900016700086faf5cc6cb48b51680007a411b52d5f30fac0c54305a0cd5205d971eaa0bb2bf1b9caf2cbeb170858776a0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1390) hp h 0xb21bc74f9beb4f6bd5b4fc2b2a0cd7c292b22e0888455b9f28d9d4a5628baf5cc62f5cbeb171720d39624e64dfb047203e73cf3d2963bb2bf1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1391) hp h 0xf000aedc2b6e5c292f216b000b5fb87caf543636c11cb4bfc0ceaf5956c4d2e241959c2a4b2a985bdb0e3ac219c (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1392 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1392, Sat v (unpack (saved i))) :
    ∀ i < 1416, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1392) hp h 0xbdbac219c9850e3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1393) hp h 0xf000b5fb87b90cafc6e543636c11cb5bfc0ce956c4d41959cac016d0004b4bf54a9be0ac419d9870e5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1394) hp h 0xef6ccc00f0009ad16a00086e6dd5c19d45245203248b5af54e116e0004e3b214f9beb2a0334affb9fdb6cddc4d4569831453e5cb10e10a5543c126362d818fb8daac (by decide +kernel)
  have h := advance (base := 3067) (i := 1395) hp h 0xef6ccc00f000c7e4e14e3b9fa7d9ad8f96c3cddc4d45610500020109474b85f700093c4acb114f0003e1543324c50636aedbfc1911365305f3047cac16d00059cdb6419983b210e12a018f2d8aacb8d (by decide +kernel)
  have h := advance (base := 3067) (i := 1396) hp h 0xef6ccc00f000aeec3636aaed8f6492b4f16a0001ca6dd6df5c19d400252452051e3247e914753762616c00016f0006f76f42fa2b2a60a5ebebbeda6eaae170000af5ab9cd36e4894c292e02bd5a488802400d6531b50d556c9673d23e7b03b04be0b974dfbf168fb9c953af24e61b49620d3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1397) hp h 0xf0005376221630ce9532e0cdc1450a58a7 (by decide +kernel)
  have h := advance (base := 3067) (i := 1398) hp h 0xef6ccc00f000cad6137c29963d23e76c70518195430596d3105000378327 (by decide +kernel)
  have h := advance (base := 3067) (i := 1399) hp h 0xef6ccc00f0005376221630ce953cedc4a3e1aa91720002a0f294be4a7957 (by decide +kernel)
  have h := advance (base := 3067) (i := 1400) hp h 0xef6ccc00f0004a6c91bc34b228e28cc2a26c9b917400061317300053c539bb28047dbbf1b9c (by decide +kernel)
  have h := advance (base := 3067) (i := 1401) hp h 0xef6ccc00f000cad6137c26dd6da99553e53ca08b5f3e19d4807c4a9ef1730006db0086e40215a6279164000ac6bebbd5bb2cd7bf1171000b9c9cc804bbd9e6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1402) hp h 0xef6ccc00f00016a0009ad4926dd5c16da5245209d43241710009cc2899cebbd4cd9e6176000537622163c0d0ce543953cdccedc4a1453e10a5636175000956c1216e000b213342a0db69830e12d8b8daac18f (by decide +kernel)
  have h := advance (base := 3067) (i := 1403) hp h 0xef600f00016a0004925c16da52051e9d4177000995cdbcad94f5370ce622163aee452485c97923 (by decide +kernel)
  have h := advance (base := 3067) (i := 1404) hp h 0xef600f000b4f485995452c13cdc96bbba705457105000ac6bbd49217800044d51aae373b5e425e7565f052cc066e39f81dea9aa30487480 (by decide +kernel)
  have h := advance (base := 3067) (i := 1405) hp h 0xef6cccc3200f000cdb31fbeb8667194f9bb7b953cb917b56179000817c0d9feb52befc06b5852c5f00ff87476b75787f3653663adbba393 (by decide +kernel)
  have h := advance (base := 3067) (i := 1406) hp h 0xef6ccc00f000613164000105000ac6492980bbdb6b16a0001780004ce9cc7c787051ab21beb37d14f00017a00074b9969957005f020b8d552d26625ec475e75e4b91a3b0e211e1250d896b3fd3cf3d2a4fbb2bf1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1407) hp h 0xef6ccc00f0005b174b85f9961640001050005b65f0870ce752d32514f00049211e793b5f3e170014db91bebc4a20b8d525e5e40d896e4cfb9c3fdbf13d2bb2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1408) hp h 0xef6ccc00f000cbe164000105000ac616a0001780001ca51a5d1870325b5f3e1b21c4aa3f37d17c00017a000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1409) hp h 0xf000705700368cbfce7164000105000ac6cdbcdccddcad16a000b91b90537874beb17b0009e6b9a17d000bef75a9ceba04a771970f9004be5f39186822a2070045777aa0bb2bf1b9c90f30b0777b604a (by decide +kernel)
  have h := advance (base := 3067) (i := 1410) hp h 0xef600f000c13c33cdb6e351a4cda3cb91b9011eb21beb52dcdc36826c6d98749e632fac617e0007105d421b22a1d91e21de78d5fea1a6f12b4aa0bb2bf1b9cab7 (by decide +kernel)
  have h := advance (base := 3067) (i := 1411) hp h 0xef6ccc5f95fa324a08aa96b80930477a01e46ec2e2ba0b9f4a757c58109b04a4beac47b61f12ce6fc30d (by decide +kernel)
  have h := advance (base := 3067) (i := 1412) hp h 0xef6ccc00f00022a16a0009ad99551a1de1d0334b4f78d2d09edbeba30bef18000052d53011e0aaa3f1f1cedc4a251a7b3e1db66b873009303d (by decide +kernel)
  have h := advance (base := 3067) (i := 1413) hp h 0xef6cccc91bc34a54a64e0af5c28a40a434a44b2be2ce7c4a49ab213e14ac325324abe4161780006e388ba0eaac4a7f29be0bf14c7 (by decide +kernel)
  have h := advance (base := 3067) (i := 1414) hp h 0xbdbac2a7d19c136 (by decide +kernel)
  have h := advance (base := 3067) (i := 1415) hp h 0xef6ccc00f00052d530b21c7ac0d11eb5f492543aa96364cfcb5182000a42bfcc4d419ac04b44a959c183000bf5be0a7fac413819d (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1416 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1416, Sat v (unpack (saved i))) :
    ∀ i < 1440, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1416) hp h 0xef6ccc00f00032451acbe5d4181000b21b5f4acb876b888b093c85a0eaac4a11840000475fa5fccac2d08a36ec2e2a22abeac04b24b44a6b9f45fbf5ba14a9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1417) hp h 0xef6ccc00f000164000105000ac653717800049217b00017d0009d42893246229e61634cd9ce9d028cc2a6e317f000ce09961850007008d22018dcb5f3e19003c6bebc4a3e7ba83d24f6bb2bf1b9c40890f7c7204 (by decide +kernel)
  have h := advance (base := 3067) (i := 1418) hp h 0xef6cccc3200f000cad6137c2164000105000cd7ce05b174b996995539a08b5f3e192eb4fb415b4bebc4a5d94689c39b7ba815c7dabb74f6a3c0ef5f952d11e0b27009880e820b5ea26625e2603e73d2bb2bf1b9c5e75e40e20d8980cbe96e (by decide +kernel)
  have h := advance (base := 3067) (i := 1419) hp h 0xef6cccc3200f0009969957005d45d15d222a5b15b426d85f5c16e39104d1cd74cfc1b251a40b9cb53bf1bca513459bb2be0ba114f000b4fb175113d2b03455c573e7b9faf87c288b21b186000c85cd31e23289ad1544a56f03eaaae125bd22c152d180000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1420) hp h 0xf0000bb68507505a5430b7c0c (by decide +kernel)
  have h := advance (base := 3067) (i := 1421) hp h 0xef600f0001f151ab9fa7bbd7bf1cd7b81bb24e04cf188000cdbcdecadaa0452ba171e48523b817c485c0c81402bfd54b9ad00d1a2186000653af81b6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1422) hp h 0xf000bb2cdeaa0ba1af8b8171e23b817c815c054bbfd1a200d6531b6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1423) hp h 0xf000cdbcddcad94936aaee730b97452b9f537626251485af518b000cd3bf1b9caf2cbeb17172737b2822c259a4f12552d5f978d1de6e32b2b54 (by decide +kernel)
  have h := advance (base := 3067) (i := 1424) hp h 0xef6cccc3200f000c11cd3cc6aee86e51a9ad8f636a5d91050002019d41890005d422a1d02a00accc95dd86653762672718a000af2cbeb1718c00099699526db4f6e388b1de78d5f952d172125a4e4e44deb033e73cf3d2a4fbb2bf1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1425) hp h 0xef600f0009957009ad51ac405d4164000105000b8722ab4f16a0003e1bd51d0c4acd71870002a04552b2b9f6e3af51de18d00078d5f952d11ea3f2dea4e4e44deb033e73cfa4fbf1bb29963d2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1426) hp h 0xf000b4f31bac6bb48f636ac36cdbcddcad51ab9f105000b90ab9af516a000b21724cb418d000c0d54305a07568518b000bf1b9caf2cbeb171de6e37165d41d02a02b2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1427) hp h 0xef6ccc00f000b21bd516a000178000aedaee86ecc6cb4bdb51a9d45d94f68f620136acd318d000c0d5436363e1c4a05a07568518e000cdba3b11e52d5f945278d48581718f00022a5d4227b17cbe5650b5af2b9c73dbf1bb2aa069359a01001f (by decide +kernel)
  have h := advance (base := 3067) (i := 1428) hp h 0xf000b5fb87636543caf (by decide +kernel)
  have h := advance (base := 3067) (i := 1429) hp h 0xf000c36af517800051aab9c91cc65d9cb4191000beb724190000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1430) hp h 0xb21b871840000475fccac2d02e26ec8a3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1431) hp h 0xef600f000cdd16400010500051ac7a995093ac616a000492b4f187000455192000c4acb1c7e3e1543636c11cd06e388bc857005d41d01930003342a02e06ec22a1e47a0047530db6a7b1f10aa (by decide +kernel)
  have h := advance (base := 3067) (i := 1432) hp h 0xef6ccc00f000164000105000492ac616a00017800051a187000186000aed86e9d4192000c7e4e38f96c3201324094194000b9f45fbebbf5ba1af8cb5191000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1433) hp h 0x195000cd7164000bd5105000c50b5f (by decide +kernel)
  have h := advance (base := 3067) (i := 1434) hp h 0xef6ccc00f0001960003272795b39adc3636d5b6aee43094951a6e9330cbecd2cc54909d43fd5d9b0388f0ccb97781cdb5f999552db4f125a4e4e44de (by decide +kernel)
  have h := advance (base := 3067) (i := 1435) hp h 0xef6cccc3200f0001960003285b37509ad5b43ea8d2bad9c34ac3e1430bd5c4acd72018de15c5396139009d45f052d125a4e43242bbba3fd8d599f14db6b11ea3f (by decide +kernel)
  have h := advance (base := 3067) (i := 1436) hp h 0xef6ccc00f0001960003282798649ad3ea85abc7aa95573e014f000a08710b036c71ca0516221639ccbbda3fb9a95311e4320ce52d5205f95c17876e942b89a (by decide +kernel)
  have h := advance (base := 3067) (i := 1437) hp h 0xef6ccc00f0001960009ad8d2c13b7b995b4fe1a1980009490cc (by decide +kernel)
  have h := advance (base := 3067) (i := 1438) hp h 0xef6ccc00f0001960003273288649ad3ea43085a840bc75575493e06369a6bd5cd73e719a00070514f000b03b046c705161315419900036dcbeaeeb97cdb995b4f1970005c15200d34df4e6962 (by decide +kernel)
  have h := advance (base := 3067) (i := 1439) hp h 0xef6ccc00f0001960003273282798649ad3eacedbc74c2b7baae19b000c11821cb33258d2bbd36d20c49f402a3f330c4811ec33b4f52db9abd29530ce5205c16e988bc852c1180000 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1440 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1440, Sat v (unpack (saved i))) :
    ∀ i < 1464, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1440) hp h 0xef6ccc00f0001960003282798649ad3ea5c13256b87c28d2bad4ac6e909315420c19c00088bc852c103d18000052d53011e134a3fa7bdae251730 (by decide +kernel)
  have h := advance (base := 3067) (i := 1441) hp h 0xef6ccc00f00019600032827b8649ad3ea52452051a32f4ac6dd19c00017600015414d0e10ce9542e0175000a42dae983 (by decide +kernel)
  have h := advance (base := 3067) (i := 1442) hp h 0xef6ccc00f00019600032827b8649ad3ea3256b87c28d2b7b4ac09315414d20c19c0004c2aae19e0005c119d000bd2511b9ca7b2e01346ec5301e40477a0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1443) hp h 0xef6ccc1960003282799af9ad3eabc719c0004072c4330c48b6b272c33c36b4f49f9e619f0008213e1c4a19b000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1444) hp h 0xef6ccc00f00019600032827b8649af9ad3ecb99402be2a794b13e02e0125000c48981c4a3e1325aa86b87c28d209315420c1340e15300475245c112a0006ecb531e47a1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1445) hp h 0xef6ccc00f000196000279a40796a412de995325aa86b86e9a4d81609388b543047cd2636534bc012a000a8b1404a34c9aae191 (by decide +kernel)
  have h := advance (base := 3067) (i := 1446) hp h 0xef6ccc00f00019600027927bbecbadbdb2e06e9c7ac1ccbfbb344d15d0009f83cdb47c561e26f02ec79f52d5f92c1aae4a5b9f44e152000ac2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1447) hp h 0xef6ccc00f0001960003273282798649af3ec325aa8c6f5c19a66e988bc85cd236d49e6b87c2617152622549163636cb58d220c7055d121b49857ec1c58115d00031b09b1a200011e52d04a1a300012a000bd3b53bc05fa4597b71f1f31 (by decide +kernel)
  have h := advance (base := 3067) (i := 1448) hp h 0xef6ccc1960003273289af3ec4343784274b11a1000b01bd73e5cd73e840478188f1d990121b400aef (by decide +kernel)
  have h := advance (base := 3067) (i := 1449) hp h 0xef6cccc3219600032732827927b5b37509af3475b43ec5f02e06e9ce026da084464b13e05f910578779a8981a500012a000b9cbcd10e000425b94408c4778188f (by decide +kernel)
  have h := advance (base := 3067) (i := 1450) hp h 0xef6cccc3200f0001960003273282782795b39af9ad3472935b43ec3ea51a6f66e94ac4464b13e01a1000ce09959bdc6f1a4000a0888d12a000bcd8b9b942909f037eb0c3f03cfa4f2de1a600052d12515461353c5397fc7e1a4910e0005b6ce7bb31bd9e066103000f (by decide +kernel)
  have h := advance (base := 3067) (i := 1451) hp h 0xef6ccc00f0001960003289af3ec9954b11a10001a600052d79311e0c79394071a700043485cbd7bc0c58557cd76571b4125a4d3cd3e5bcd6c6b94051aed622163 (by decide +kernel)
  have h := advance (base := 3067) (i := 1452) hp h 0xef6ccc00f0001960003289af3ec43485cc38c58557330657407bc01b4125a4d3cd3f9427bb8 (by decide +kernel)
  have h := advance (base := 3067) (i := 1453) hp h 0xb943f9bf33cdbb0483 (by decide +kernel)
  have h := advance (base := 3067) (i := 1454) hp h 0xef6ccc00f0001960003285b37508649ad3ea9954ac3e01a10009a61a80009d414f0005b65f0705ce752d8dcbb311e0c70bb79393999f8d51a90001aa000bda9094259e03cf030a4f00f1256611bd (by decide +kernel)
  have h := advance (base := 3067) (i := 1455) hp h 0xef6cccc3200f0001960003273282798649af9ad3473ecb7b4464b13e05c11a10006e91a4000c4092ea0894e5d95ddcbf9f87321ab000c13c33cdb31bcad70577661715214f0005f962252d11e16332f71d5d25d40cb23722538bcd7aedb94b2612b000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1456) hp h 0xef6cccc321960003278649af9ad347995c484461a0000c13cad402407a8bbf670561799114f000161000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1457) hp h 0xef6cccc3200f0001960003285b37508649ad5b43ea9d44ac3e031b51abf6bad1ca5b65f09a6ce026dbd03cd5d1ce752d705bb310511e8dc1520000bb3c6b9790bba89e0bb72723f9a17 (by decide +kernel)
  have h := advance (base := 3067) (i := 1458) hp h 0xef6cccc3200f0001960003273282782798649b09af3472933ef3ec5c11a00004464b13e04b51a10006e91a4000a0888dc441ac0001ad000513b8e31bce06f66d3bad8163cd543c563e54b78b90591ae000aff6c6bdb0516136221542909f037eb0de557875f952d11e12516314da4faf5ab33cf4f140e4d463e82b (by decide +kernel)
  have h := advance (base := 3067) (i := 1459) hp h 0xef6ccc1960003273289b09af3efbdb332cec41ba3b794bb3ce77ecaf5370a42b0dcdd4f1ce04d4b434b5a47378122168 (by decide +kernel)
  have h := advance (base := 3067) (i := 1460) hp h 0xef6cccc3200f0001960003285b38645b4c443e01ad000a081a0000c28b8e9a6513a8bebd9b72dea41796a4d3cdc563e51055f95341401b0000aff9d41ca5b66dace751abb75d1a3c3f97057da8d55396131567c78e34383d0a50bc2c53 (by decide +kernel)
  have h := advance (base := 3067) (i := 1461) hp h 0xef6bdabcda3c3e5cdb3cd995 (by decide +kernel)
  have h := advance (base := 3067) (i := 1462) hp h 0xef619600027b5b39adcdbcddcd8cada99b94a3ba42b89617a49ba895d2e6b7bbc3ba2bb3ce75b662010e000104000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1463) hp h 0xef6cccc321960003273282799af3473ec4464b1a3baa8cdd44e6e9bb3a08995468ce788d3701b1000b0c3f00ce000bd7 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1464 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1464, Sat v (unpack (saved i))) :
    ∀ i < 1488, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1464) hp h 0xef6cccc3200f0001960005b35b48dcced4259b74088d53f6b947da5396137c7 (by decide +kernel)
  have h := advance (base := 3067) (i := 1465) hp h 0xef6cccc321960003273282798649af3473ec5c14464b13e01a00009a61a1000c6f1a40001af000a402df6fb6e9c4092e5d9a0888dc282de94e1b10009f8a4d5dd1b2000b8972e1b30009953cdc56bc3922a425892521b4000cecc47a761b50001ef7055d121fb014d94e90ce0003f0b0c37e58822b (by decide +kernel)
  have h := advance (base := 3067) (i := 1466) hp h 0xef6ccc00f0001960003289ad3eaaa8b01cecaff4ac1b60000d382100263856b68f9544d9bdbb0c3f03cf9634e9 (by decide +kernel)
  have h := advance (base := 3067) (i := 1467) hp h 0xef6ccc1960003289ad3ea4ac0d31a00009613cd68f1b70003e5636cb39544ba4a2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1468) hp h 0xab3c3614dce70cebb394f (by decide +kernel)
  have h := advance (base := 3067) (i := 1469) hp h 0xef6cccc3200f0001960003273288649af3473ecaa81b60004464b13e01a000082152051a9a60ce6dd6da9d4affb019f0b9437e72f6c6169557051613152549c81812163af5b9fb0c117000a4995d10e000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1470) hp h 0xef6ccc00f0001960003288649b09af3ef3ecce09951a00001b60001a100052051ac6f6dd6da1760009d46171521546225490d39613cdc569f04b13e09a64b500237e56b1b8000c5ab89aa81ba000b0182124e95d94fbb34d4ce7af54f1b0d117000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1471) hp h 0xef6cccc3200f0001960003278643471a00001b600051a6da1bb000cdb31bcadb941ad000152549c81446812a99a4995dcd810e000b89 (by decide +kernel)
  have h := advance (base := 3067) (i := 1472) hp h 0xef6cccc3200f0001960005b38645b49951bc0001a00001b600031acad4fb52852051a9c56171526da5499d4c81aff1ad0000bf622bdac7abb413e000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1473) hp h 0xbc3b269562a12e2 (by decide +kernel)
  have h := advance (base := 3067) (i := 1474) hp h 0xef600f0001960008641a00001a1000c6f1b600051a5206da1bd00031b1bc0001760001451521540a55490d38a66dd9d49613cdc56aff495bb73e5636c110ce9501be000154000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1475) hp h 0xef6cccc3200f0001960005b38645b46dacdb9b72917da2dd5396131450a58a6 (by decide +kernel)
  have h := advance (base := 3067) (i := 1476) hp h 0xef6cccc3200f00019600027927b5b37508649af9ad5b42e01c00009b751a7da8e85396131542da2dd2911ca5f05d152d7051251225aa1510288dc33201a41741b5901bf0001a0000bcaa4f483152000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1477) hp h 0xef6cccc3200f0001960005b35b4c6ccdb1c00001c10009b7a3fa402df79649399551a6fb7dabbdbc0539613154125a4f3cfc6e8e8a41bc2a50be0a771ef21f5d17058d467c3f0073bd40473d04388e3a8b534156140 (by decide +kernel)
  have h := advance (base := 3067) (i := 1478) hp h 0xef600f0001960005b3a3b1bf0001a0000bb3ce75b6af5c56c5e3cd46c995cad617152620549104000c81a99812 (by decide +kernel)
  have h := advance (base := 3067) (i := 1479) hp h 0xef6ccc00f00019600032727b51a6f02e01bf000c13cad3787051525d154921fc811e3a4ba9a81246c44dc5ebb3af5ce7 (by decide +kernel)
  have h := advance (base := 3067) (i := 1480) hp h 0xef6cccc3200f0001960003282795b38649af9ad5b43ec3ea995c481bf0001a0000cdb31acddcad4aa4af9c3617152bcebcd549bf6b9fc81bd0b972b11941c30009925591c40006da5c16625280ec1bfbb7ce7af5620c5e10400046cb47812 (by decide +kernel)
  have h := advance (base := 3067) (i := 1481) hp h 0xef6ccc00f0001960003273287508649af9ad3ec3ea1bf0001a00003784fbbca1c500031bce0b414aa4afb474b9ebdaaebcebcdbae3cdc56bf6bd01c2000b9744eb9faf5ce7bb7bb3a3c8433f9950ffba172729e0ab442390b7fe53c61314d11e52d79a5f00f30006be27d2ec0ce5205c16f01e321f5d170567c077062123550 (by decide +kernel)
  have h := advance (base := 3067) (i := 1482) hp h 0xef6ccc00f000196000327279864af5b411c60001bf000b94ce7289378bb39e0291a3bb928437fc2af53c6134a5aaebc3ba80be0009a641e3f54382c4330a1414d1b900011e52052d79a5c12e86e327d2c18a05f91196be09606254f1ae (by decide +kernel)
  have h := advance (base := 3067) (i := 1483) hp h 0xef6ccc00f00019600027bba8b9f2e044d0be0009a63f533014d11e52d79a2e8b928431aa41e4b34384c98a0aae1195f92c1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1484) hp h 0xef6ccc00f00019600032727927b8641c60001bf000bb3b94b91b43378a3b7fcbca2e053cb9c6130be0009a641c3f52c4330a1414d1b900011e52052d5c179a2e827d297acdb0c3f08d46ba88d705096c855d104a5fe21f7b02d31ef30b6fb (by decide +kernel)
  have h := advance (base := 3067) (i := 1485) hp h 0xef6ccc00f0001960003277508d47c46ba5f0cedcec51a44db907051521bf0005d154937821b21fc812918122af6e31d9a14ab388d09604a7b01ef6fbc8530b5fe2d3 (by decide +kernel)
  have h := advance (base := 3067) (i := 1486) hp h 0xef600f00019600027927b9adcecb7bcedc812e6ce7289291b90b91b99812bb79e02af1bf000bca7fc6e349053c49e1c70001c9000ba927dace297625b0d16812252d1ca000a103f05f940841c7817769a61d921b7127051b500096abb95900e6000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1487) hp h 0xef6ccc00f0001960003278649dd3f0cedcecce7289c8144db90b91bb79e08121bf00041c7fc9093789a653c2916132afc44b8ea106251684080be00095da490d112252052d5c15f96e31cb0007813051d97b021b04a71207770567c (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1488 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1488, Sat v (unpack (saved i))) :
    ∀ i < 1512, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1488) hp h 0xef6ccc00f00019600032727bbd451a1522e6ba25491bf000bb3378305bb03cf40e63e82bab314d11e52d7b048304a07767c7055d121f1e32ec6f0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1489) hp h 0xef6cccc3200f00019600032727b5b35b4ce72891c60001bf0001a00002e031bbb39e0378ce026d3251c10001c70006e3b94b919097fcbca53cb9c6131525491c80001c9000a491cb000ba91cd0009dd1cc00063818d12252d32a1ca000ace (by decide +kernel)
  have h := advance (base := 3067) (i := 1490) hp h 0xef6ccc00f000196000327864ce71c60001bf00031bbb3378ce01c1000b94b91bca2899e01ce0005c15201c70007fc53c6131521545491b90000d39633cf40e82b63e (by decide +kernel)
  have h := advance (base := 3067) (i := 1491) hp h 0xef6cccc3200f0001960003275b38645b45c1ce79bd52036d0d1493cb395a95dbca4687e13cd539c56613370af515254963873695b4d44f1b0d3f03cf963 (by decide +kernel)
  have h := advance (base := 3067) (i := 1492) hp h 0xef600f0001960009af434bca0a6000a4652d122 (by decide +kernel)
  have h := advance (base := 3067) (i := 1493) hp h 0x196000c3833078178789341c40e (by decide +kernel)
  have h := advance (base := 3067) (i := 1494) hp h 0xef6cccc3200f0001960003275b35b41c60001bf0003781c1000b941cf00036d3708f9af5490cd2cb3c5421f31bce026d3c3856c36ab36c37ec1684935550516131521545496381d00006e31d1000ba51db1d20005f952d122125a47a4f4d43cf4f13f0b0d (by decide +kernel)
  have h := advance (base := 3067) (i := 1495) hp h 0xef6ccc00f00019600032727b5b37508641c60001bf0002e03781c1000b941d30005b65f0ce752dbb311eb91bcab9c1ca6da51a5d17052025d90bb0c790993b9e03f50309a600f8dc6614251bd3cf125a4f (by decide +kernel)
  have h := advance (base := 3067) (i := 1496) hp h 0xef6ccc00f000196000327bb31bf00049036da141d921b5d151a6e5 (by decide +kernel)
  have h := advance (base := 3067) (i := 1497) hp h 0xef6ccc00f0001960003275b31c60001bf0001a0000995378c13c33cddcad705ab3617152549c811068871d5000495ce7ce95b6af5620b9f168122a49a998120e0000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1498) hp h 0xef6ccc00f000196000327750ce79955f036daf5cddcadcd2617152549c81c7ab9f5f97762af8120dc000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1499) hp h 0xef6ccc00f00019600032727b7502e01c60001bf0001a00003781c1000b941d40001d600099552dc33cad5f0152549c81ab3c137052911d7000bb31d500044d8128872af (by decide +kernel)
  have h := advance (base := 3067) (i := 1500) hp h 0xef6ccc00f0001960003285b39ad3eacad49f49e1bf0001a0000152490549ce7c815b6c5e61746c620812104000a99 (by decide +kernel)
  have h := advance (base := 3067) (i := 1501) hp h 0xef6ccc1960003289af9ad3ea49f1c60001bf0001a00001d9000ce0995b4149e490ce7c7ec5641841bbca3cd468ba8e0cc57af84ee (by decide +kernel)
  have h := advance (base := 3067) (i := 1502) hp h 0xef6cccc3200f0001960003275b35b436d1da0001c60001bf0001a0000cbecb31d8000af6378c6f9b77960e2000b948a5a3b3708f921f1e3af5a434557dd5396131525496381d6000cddce0b41a46bca0ce0003f0a47b0d4d44f1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1503) hp h 0xef6ccc00f000196000151cecc47152325a7654918d6383f0ebd1c0000b9c2df51a6fb1b50001ef70521f5d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1504) hp h 0xef6cccc3200f0001960005b38645b4cdb468ceca769bd9957e15396138ef0ce0001dc0000cf0000936ba3f0ebd1c000051a07367c7055d121f2df6fb1ef (by decide +kernel)
  have h := advance (base := 3067) (i := 1505) hp h 0xef6ccc00f0001960002798649afba21dd000bcabc041b4072c8332c48274b539ef91280753e6131511a854d95a0d15205c16eca461227a11e420c67c07806384c (by decide +kernel)
  have h := advance (base := 3067) (i := 1506) hp h 0xef6ccc00f0001960003272798649af1db0001da0001c60001bf0001a0000ce71d8000378bca490bb3bc0b91407cdbc48ce0b53b411de00095d84da4941b2c83322749ef91280753e6131511a80d112254d5207a10635c10786ec67c1e420c (by decide +kernel)
  have h := advance (base := 3067) (i := 1507) hp h 0xef6ccc00f00019600032727b8649afced2e0c6f407cbe36dce7ebdcb1325be84e81a1000be2543bf30020003f08d47c46387051541acba5bb4a3b1de000a4932b71221f1e36ec5c152018d0d195d (by decide +kernel)
  have h := advance (base := 3067) (i := 1508) hp h 0xef6cccc3200f0001960003275b35b41df0001db000ce71da0001c60001bf0003781a0000bb3bd84901d8000a3bcdbce0b431de000c4784da491e0000b9c1c00006ec9b77da53961379612215151a1e31b500070521f5d1 (by decide +kernel)
  have h := advance (base := 3067) (i := 1509) hp h 0xef6ccc00f0001960003277508649ad1e1000416332154a81ba2bec13a5325f014f53e0dc0003c93c33f0c541525494750b50009dda9a8d46ba63836d70509371204721b0b8000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1510) hp h 0xef6ccc19600027b1e1000ba2bd62e63034faa764f8becbf2501bd4bb1a4b1e2000cadce07c43c93f0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1511) hp h 0xef6ccc00f0001960003282799ad3ea1e10004162c82749ed6131e3000539430c5753e53c85a557656161ce7809bd8c6c491c3bbbd7db402b9c2c42729e6804 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1512 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1512, Sat v (unpack (saved i))) :
    ∀ i < 1525, Sat v (unpack (saved i)) := by
  have h := advance (base := 3067) (i := 1512) hp h 0xef6ccc1960009adb994021e4000330c4814db4f847062b9ca3f11e7a01e420c67c07790f (by decide +kernel)
  have h := advance (base := 3067) (i := 1513) hp h 0xef6ccc00f00019600027927b8649ad1e40001e30002e63c3154c541acbbd54f4022c4272b439e698c0e75265c16eebd8303c6c6fac3b1e50002e08e9794ceda7b1f113420c5945aa01a028 (by decide +kernel)
  have h := advance (base := 3067) (i := 1514) hp h 0xef6cccc3200f0001960005b39ad5b41e1000c33330cdbb9031acde430840402bbd491ce79c59c3c57549af8af9484c81465466aa048781bbf048e (by decide +kernel)
  have h := advance (base := 3067) (i := 1515) hp h 0xef6cccc3200f0001960003285b38649ad5b43ea1e10004164173324ce1e7000c6cce026dc3b4e6bbdcd2c544913c3ce7959ba3432c5885b5576571611595396131510d15205c16e388efd0 (by decide +kernel)
  have h := advance (base := 3067) (i := 1516) hp h 0xef6cccc3200f0001960003273282795b38649ad5b43ea1e10004ac4163782c83322749ed1e40001511e30001e7000b7bce07be26d1e60009590d15205c1b4f46884ba4512252dba3bd2ba4ba56e3ba8bab7a04321e800049f9140a6000bb4b901c10001a86ec1e420c67c54d078063 (by decide +kernel)
  have h := advance (base := 3067) (i := 1517) hp h 0xef6ccc00f00019600032732827927b8649af9ad3ea1e10004ac3781e9000bca4072c42729e21220d152d7975205c11c1000b913039077b2019000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1518) hp h 0xef6ccc00f0001960003289ad3ea1e10004ac1e9000bca5391597da7fab91 (by decide +kernel)
  have h := advance (base := 3067) (i := 1519) hp h 0xef6ccc19600032827927b9af9ad3ea1e10004ac4163321e9000bcac3b4072c42729e21eb000613b944fbdaea3c11e44f15179c2e61ea000959 (by decide +kernel)
  have h := advance (base := 3067) (i := 1520) hp h 0xef6cccc321960003273282795b39af9ad5b43ea1e10004ac1e9000bca4fb9b9511b7bbd2ba0cbebc04072c433027249faf6ce7c38bb79e21eb00061314d1ec000c6c035000a74 (by decide +kernel)
  have h := advance (base := 3067) (i := 1521) hp h 0xef6cccc3200f0001960003285b39af9ad5b43ec3ea1e10004ac1e9000bd343485cc585576571e7000511daeb7bce0bd29b9bb2bf4ba01ed000b17b6b407bc04ce491ce716115953938bcd2cc5cb3ca0af6056000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1522) hp h 0xef6ccc00f00019600032827b5b39af9ad3ec3ea1e10004ac1e9000bca43485cc585576571ee0004fb513a81ba2bd6303c6ca76c3b4911b4c54ce713a3c31611595395b65320dc000 (by decide +kernel)
  have h := advance (base := 3067) (i := 1523) hp h 0xef6ccc00f00019600027927b8649af1e10001e90001ee000989ba2bd62e6c6cc3b1ef000bc04072c4330c48272b539e8c6f80290d848a4015953961315414d0e71ac11e52654f7a15c10626ee0771e420c67c (by decide +kernel)
  have h := advance (base := 3067) (i := 1524) hp h 0xef6ccc00f00019600027b9af1e10001e90001ee000bd6303c6cc3b1ef000bc04071250001f0000a79b992e07db8e97948a55396131451540a51346fa5941f101a20c0285aa (by decide +kernel)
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
  have last := h 1524 (by decide)
  change Sat v [] at last
  simp [Sat] at last

end Hinted

open TwoFour in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro g s hp noRun ends h0 h1 h2 h3 h4
  apply Hinted.contradiction (model_of_constraints g s hp noRun ends)
  intro row hrow
  have v0 : value g s 1656 = g 6 7 8 := value_turn g s 6 7 8
  have v1 : value g s 1657 = g 6 7 9 := value_turn g s 6 7 9
  have v2 : value g s 1673 = g 6 8 9 := value_turn g s 6 8 9
  have v3 : value g s 1929 = g 7 8 9 := value_turn g s 7 8 9
  have v4 : value g s 4186 = s 5 10 := value_span g s 5 10
  simp [Hinted.guard] at hrow
  rcases hrow with h|h|h|h|h <;> subst row <;> simp [Sat,Holds,v0,h0,v1,h1,v2,h2,v3,h3,v4,h4]
