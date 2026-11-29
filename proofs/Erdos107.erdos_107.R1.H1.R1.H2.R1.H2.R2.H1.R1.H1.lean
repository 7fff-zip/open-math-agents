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
def guard : DB := [[(1656,true)],[(1657,false)],[(1673,false)],[(1929,false)]]
def inputCode (i : Nat) : Nat :=
  let j := i / 48
  let block := (if j < 29 then (if j < 14 then (if j < 7 then (if j < 3 then (if j < 1 then 0x653030a43090a43080643090643080643030543030a62080862080862020852000652090652080652030842090642090642080932080832090632090632080632030532030432000a61090a61080961090651090651080641080a31090831090631090631080a2109092108082109062109062108062103062100052103052102042102032105032104032103032102 else (if j < 2 then 0xa92180b82190a82190b72180a72190a72180a72120972190972130872180a52190a52180952180852190752130652190652180652170652130a42190a42180942180842190642190642180642130642120542170a32180932180832190732130632190632180632120632110532130876080965090865080864080954090654090654080a6308096309086308065309 else 0x543250a86190a76190a76180a76120976190876180b85190a85190b75180a75180975190875180a65190965190865180a94180a74190a74180974190a64190a64180964190864180954180654190654180a93180b83190a83190a73190a73180973190a63190a63180963190863180a53190a53180853190653190653180a43190a4318094318084319064319064318)) else (if j < 5 then (if j < 4 then 0x873220c63250b63250b63240a63260a63240963260963250863280863260763270763260c53240b53290b53270b53240a53290a53280a53240a53210953280953250953210853290853240853210853200753240653210653200c43240b43280b43250a43290a43280a43260a4325094328094325094321084329084324074327074324074320064321054327054326 else 0x864220764270b54290b54280b54270b54250b54240a54290a54280a54230954280954250954210854290854240854220754240654200dc3290db3290cb3290cb3280da3290ca3290ca3280ba3290ba3280d93290d93280c93280b93290b93280a93280d83290c83290b83290b83280a83290a83260983290b73290b73280a73290a7328097329097325097323087328) else (if j < 6 then 0x875240875220c65250b65250a65200965250865210765270765220dc4290db4290db4280cb4290cb4280da4290ca4280ba4290ba4280d94290d94280c94290c94280b94290b94280a94280d84290c84290c84280b84290a84290c74280b74290b74280a74290a74280a74230974290974230874240874220c64250b64250a64290a64250a6424096425086428086424 else 0xa76200976290976270976250976230876280876260876240876200dc5290db5290cb5290cb5280da5290ca5290ca5280ba5290ba5280d95290d95280c95290c95280b95290b95280a95280a95270d85290c85290c85280b85290b85260a85290a85210985270985220c75290c75280b75290b75280a75290a75280a75260a75230a7522097529097527097521087528))) else (if j < 10 then (if j < 8 then 0xcb7280da7290da7280ca7290ca7280ba7290ba7280d97290d97280c97280c97200b97280b97260a97280a97260a97220d87290c87290b87290a87290a87230987270dc6280db6280cb6290cb6280da6290da6280ca6290ba6290ba6280d96280c96280b96280b96250a96280b86290a86290986270d76280c76290c76280b76290b76280a76290a76280a76250a7621 else (if j < 9 then 0xd74380c74390c74380b74390b74380a74390a74380a74320a74310974330c64370b64350b64340a64370864360864340d54390c54380c54350b54390b54380b54340a54390a54380a54370954380954350954340954330954300854390854360854320754300654320654310dba290cba290da9280ba9280db8290cb8290da8290da8220ca8290ba8290db7280cb729 else 0xa95380a95310d85390c85390b85390a85390a85360a85310d75390d75380c75390c75380b75390b75380a75390a75380a75340a75330975350975330875340875320c65350b65380b65350865360765370765360dc4390db4390cb4390cb4380da4390ca4390ca4380ba4390ba4380d94390d94380c94380c94370b94380a94380d84390c84390b84390a84390d7439)) else (if j < 12 then (if j < 11 then 0xca6390ca6380ba6390ba6380d96380c96380b96380a96380d86390c86390b86390b86340a86390a86340a86330986370d76380c76390c76380b76390b76380a76390a76380a76360a76330a76320a76310976390976350976330876380876340dc5390dc5380db5390db5380cb5390cb5380da5390ca5390ca5380ba5390ba5380d95390c95380c95350b95380b9536 else 0x765420dca330dba320cba380cba330cba320db9380db9330cb9380cb9310ca9350ba9380dc8390db8390db8300cb8390cb8300ca8390ba8390b98320db7390cb7390cb7380da7390da7380ca7390ca7380ba7390ba7380d97380c97380c97360b97380b97360b97320a97380a97360a97320c87390b87390a87390a87330dc6380db6390db6380cb6390cb6380da638) else (if j < 13 then 0xda5490ca5490ca5480ba5490ba5480d95490d95480c95490c95480b95490b95480b95420a95480a95470d85490c85490c85480b85490b85480b85440a85490a85440a85430a85410a85400985470d75490d75480c75490c75450c75440b75490b75480b75440a75490a75480a75460a75450a75420a75410975450975410875460875420b6545096545086540076547 else 0xc87490c87480b87490b87430a87490a87430987470dc6490dc6480db6490db6480cb6490cb6480da6480ca6490ca6480ba6490ba6480ba6460d96480c96480b96480b96450a96480d86490c86490b86490a86490a86440986470d76480c76490c76480b76490a76490a76480a76410a76400976450976430876440876400dc5490dc5480db5490db5480cb5490cb548)))) else (if j < 21 then (if j < 17 then (if j < 15 then 0xeb9480db9480db9430cb9480cb9430da9480da9450ca9480ca9450ca9430ba9480ed8490dc8490db8490cb8490cb8420da8490da8480da8450ca8490ba8490ba8420d98440b98420a98420dc7490dc7480eb7480db7490db7480cb7490cb7480ea7480da7490da7480ca7490ca7420ba7490ba7480ba7470ba7400d97480d97440c97460b97480b97460a97420d8749 else (if j < 16 then 0x987570dc6580db6590db6580cb6590cb6580da6580ca6580e96580d96580c96580b96580a96520d86590c86590b86590b86560b86510a86540a86510d76580c76580b76590b76580b76510b76500a76560a76550a76540a76510a76500976570976550976530876560876540876500dcb430dcb420dca490dca480dba490dba420cba490cba480cba430dc9480dc943 else 0xdb7590db7580db7540cb7590cb7580cb7570da7590da7580da7540da7510da7500ca7590ca7580ca7550ca7530ca7520ba7580ba7540ba7530ba7520ba7510f97580d97580d97540d97520c97580c97540c97520c97500b97580b97540b97520b97510a97570a97560a97530a97520a97510e87590d87590d87510c87590c87580b87590b87510a87570a87530a8752)) else (if j < 19 then (if j < 18 then 0xdb9500cb9580cb9530ea9580da9580da9520da9510ca9580ca9530ba9580ba9550ba9520ed8590ec8590dc8590dc8580dc8510dc8500eb8590db8590cb8590cb8540cb8520ea8590da8590da8540da8520da8510ca8590ca8540ca8520ba8590ba8570ba8550ba8540ba8520ba8510d98590c98590b98590a98520ed7580ed7540ec7580dc7590dc7580dc7540eb758 else 0xd97610c97630b97670b97660b97650b97630a97650a97630a97610c87620c87600b87600a87670a87620fed590edc580edb590edb580dcb590dcb580dcb530dcb520dcb510fda590eda590eda580fca580eca590eca580dca590dca580dca570dba590dba580dba570dba520cba590cba580cba530cba520cba510ed9580ec9580dc9580eb9580db9580db9550db951) else (if j < 20 then 0xba8770ba8750ba8710d98790d98770d98750c98790c98750b98750a98770dcb630dcb620dca630dca620dba630dba620cba630cba620dc9660dc9630dc9610db9630da9630ca9680ca9630ba9650ba9610dc8620cb8650cb8620cb8600da8640da8600ca8620ba8660ba8630ba8620ba8600a98630a98610db7610cb7690cb7600da7630ca7630ba7660ba7630ba762 else 0xdca740dca730fba790eba790eba780dba790dba780dba770dba760dba750cba780cba770cba740cba730ed9780ec9780dc9780dc9760eb9780db9780db9740cb9780cb9740ea9780da9780da9760da9740ca9780ca9760ba9740ed8790ec8790dc8790dc8770eb8790db8790db8750db8710cb8790cb8770cb8710ea8790da8790da8770da8710ca8790ca8750ca871))) else (if j < 25 then (if j < 23 then (if j < 22 then 0xfb9880eb9880db9880db9800cb9820cb9800ea9880da9880da9860ca9870ba9870ba9840ba9800fed790fed780fec780fdc790fdc780edc790edc780feb790feb780edb790edb780edb750fcb790fcb780ecb790ecb780ecb730dcb790dcb780dcb740dcb710fea790fda790eda790eda780eda750eda740fca790fca780eca790eca780eca760dca790dca780dca75 else 0xeca980dca970dca940dca930dca910fba990fba980eba990eba980dba950cba970cba960cba930fed890edc890edc840edb890fcb880ecb890ecb880dcb890dcb870dcb820eda890eda880eda840fca880eca890eca880dca890dca850dca840dca820fba880eba890eba880dba890dba840dba820dba800cba840cba800ed9890ed9880ec9880dc9880dc9860dc980) else (if j < 24 then 0xfedb40fecb70edcb50edcb40edcb00feda90feda80fdca80edca90edca80edca70edca40edca00feba90edba80edba50fcba90fcba80fcba50fcba40ecba80ecba50dcba60dcba30fed990fed980fed950fec990edc990edc980feb980fdb990edb990edb980edb960fcb990ecb990ecb980ecb930dcb970dcb960dcb910fea980fda990fda980eda990eda980eca99 else 0xb6210aa6210ba6210a96210b86210a76210bc5210ab5210bb5210aa5210ba5210a95210b95210a85210a75210b65210b65210ac4210ab4210bb4210aa4210ba4210a94210b94210a84210a74210b74210a64210b64210a54210b54210ac3210ab3210bb3210aa3210ba3210a93210b93210a83210a63210b63210a53210b53210a43210b43210a0fedc50fedc40fedb5)) else (if j < 27 then (if j < 26 then 0x97510b87510a86510ac9410b97410b87410aa6410ab5410bb5410aa5410b65410b65410ac9310bb9310ba9310ab8310aa8310a98310ba7310a97310b87310a86310ab5310aa5310ba5310a95310b85310a65310b65310aa4310b94310b84310a64310b64310a54310b54310ab9210bb9210ab8210aa8210a98210bb7210aa7210b97210b87210ac6210bc6210ab6210b else 0xa8430a97430b87430ab5430aa5430b95430b85430a65430bda820ab9720a98720bca620bb8620a97620b87620aca520ab9520ba9520bb8520a97520b87520a96520b86520a97420b87420a96420ba5420ba5420ab9320bb8320aa8320ab7320b97320b87320ab6320a85320a65320ba4320a64320b54320b54320ab9610b97610b87610ab9510bc8510ab8510aa8510a) else (if j < 28 then 0xc4321ab4321bb4321aa4321ba4321a94321b94321a84321a74321a64321b64321a54321b54321adb760bcb760bda760bc9760bb9760ba9760bdc850aca850b97650b87650ab9640b97640b87640aa9540bb8540aa8540a97540b87540ada730a98730bdb630bca630bb9630b97630b87630aca530aa9530ba8530aa7530a97530b87530aba430bb9430ba9430bb8430a else 0x96421b86421ac5421bc5421ab5421bb5421aa5421ba5421a95421b95421a85421a75421b65421b65421adb321ada321bba321bc9321bc9321ab9321aa9321ba9321ac8321aa8321a98321ba7321ba7321a97321b87321ac6321bb6321bb6321aa6321ba6321a96321b86321ac5321bc5321ab5321bb5321aa5321ba5321a95321b85321a75321b75321a65321b65321a))))) else (if j < 44 then (if j < 36 then (if j < 32 then (if j < 30 then 0xb9521aa9521ba9521ad8521ac8521ab8521aa8521a98521b98521ad7521bb7521bb7521aa7521b97521b87521ac6521bc6521ab6521aa6521a96521b86521adb421aca421bca421aba421bba421ac9421bc9421ab9421bb9421aa9421bd8421ac8421ab8421aa8421a98421bc7421bc7421ab7421bb7421aa7421ba7421a97421b87421ac6421bc6421ab6421ba6421b else (if j < 31 then 0xca921bed821adb821acb821aea821ada821aca821aba821adb721bdb721acb721bda721bda721aca721bca721aba721bba721ad9721bd9721ac9721bb9721ba9721bd8721ac8721ab8721aa8721ada621bda621aca621aba621bb9621ba9621bd8621ac8621aa8621a97621b87621acb521bda521bda521aca521bca521aba521bba521ad9521ac9521bc9521ab9521b else 0xb8641a97641b87641ac9541b98541ba7541ba7541a97541b87541acba31adb931bcb831aea831ada831aba831aba731ad9731b98731bda631aa9631bb8631a97631b87631ac9531bb9531bb8531aa8531aa7531a97531b87531ab9431aa9431ba7431a97431b87431ac5431bc5431ab5431bb5431aa5431ba5431a95431b85431adba21acba21adc921bea921bda921b)) else (if j < 34 then (if j < 33 then 0xb7432aa7432ba7432a97432b87432ac6432bb6432bb6432aa6432ba6432a96432b86432ac5432bc5432ab5432bb5432aa5432ba5432a95432b85432a75432a65432b65432aeba61acba61bcba61aed961aba961adb861adb761bcb761bba761bba761ad9761bc9761bb9761ba9761bc8761ab8761aa8761aca951adb851bed751bda751bba751aa7651a97651b87651a else 0x97632b87632adc532adb532acb532bda532aca532bca532aba532bba532ac9532bb9532ba9532ba9532ad8532ac8532ab8532bb8532aa8532a98532b98532ac7532bb7532bb7532aa7532b97532b87532ab6532ba6532ba6532a96532b86532adc432aca432bba432ac9432bb9432ba9432ba9432ad8432ac8432bc8432ab8432aa8432ba8432a98432bc7432ab7432b) else (if j < 35 then 0xc8542ab8542bb8542aa8542ba8542a98542bc7542bc7542ab7542ba7542ba7542a97542b87542aa6542a86542aedb32bdcb32bdcb32adba32bcb932ada932bca932bca932aba932bba932adb832bdb832ada832bda832aca832aba832bdb732bda732bca732bca732aba732bba732ad9732bc9732ab9732ba9732bd8732ac8732ab8732aa8732ac8632aa8632a98632b else 0xdc742aeb742bdb742bdb742acb742bcb742ada742bda742aca742bca742aba742bba742ad9742ac9742bc9742ab9742bb9742aa9742ba9742ad8742ac8742aa8742a98742bca642aa9642b98642ba7642a97642b87642aed542adc542bcb542bcb542ada542bda542aca542bca542aba542bba542ad9542bd9542ac9542bc9542ab9542bb9542aa9542ba9542ad8542a))) else (if j < 40 then (if j < 38 then (if j < 37 then 0xba752bba752ad9752bd9752ac9752bb9752ba9752ba9752ad8752ac8752ab8752aa8752a98752ba9652ab8652aa7652a97652b87652adca42bdba42bdba42acba42bcba42aed942bdc942bdb942bcb942bda942bda942aca942bca942aba942bba942aed842adc842aeb842adb842acb842ada842bda842aca842aba842bba842ab9842ba9842bed742bed742adc742b else 0xeda52aeba52bdba52acba52bcba52aed952bed952adc952beb952bdb952bcb952bcb952aea952bca952bca952aba952bba952aed852adc852adb852bdb852acb852bcb852ada852bda852aca852bca852aba852bba852ad9852ac9852ab9852bb9852aa9852bed752bec752bdc752bdc752aeb752bdb752bdb752acb752bcb752aea752bda752bda752aca752bca752a) else (if j < 39 then 0xdba62bdba62acba62bcba62afe962bed962bdc962bdb962bcb962bcb962aea962ada962bda962aca962aba962bba962afd862aed862adb862bdb862acb862bcb862ada862bda862aba862bba862adc762bdc762aeb762adb762bdb762acb762bcb762ada762bca762bca762aba762bba762af9762bd9762bc9762bb9762ba9762bd8762ac8762ab8762aa8762aedb52a else 0xc8543bc8543ab8543aa8543ba8543a98543b98543ac7543ab7543bb7543aa7543ba7543a97543b87543ab6543bb6543aa6543b96543b86543aeda92bdca92bedb82adcb82aeda82adca82acba82aedc72aedb72bdcb72bdcb72aeda72beda72adca72bdca72adba72bcba72bcba72adb972acb972ada972aba972adc872bdb872bcb872bda872bba872bedc62beda62b)) else (if j < 42 then (if j < 41 then 0xea843ada843aca843bca843aba843bba843aa9843adc743bdb743acb743bcb743ada743aca743bca743aba743bba743ad9743ac9743bc9743ab9743bb9743aa9743ba9743ad8743ac8743ab8743aa8743ba8743a98743bcb643ba8643a97643b87643adb543bdb543acb543ada543aca543bca543aba543bba543ad9543ac9543bb9543bb9543aa9543ba9543ad8543a else 0xcb753ada753bda753aca753bca753aba753bba753ad9753bc9753bc9753ab9753bb9753aa9753ba9753ad8753ac8753bc8753ab8753aa8753a98753bba653aa7653a97653b87653aedb43bdba43bdba43acba43bcba43aed943adc943bdb943bcb943bcb943aea943bda943bda943aca943bba943bba943aed843aec843adc843bdc843aeb843adb843acb843bcb843a) else (if j < 43 then 0xa9763be8763ad8763ac8763ab8763aa8763aecb53aeda53aeca53bdca53bdca53adba53acba53bcba53aed953bec953bdc953beb953bcb953bcb953aea953bda953bda953aca953bba953bba953aed853adc853bdc853adb853bdb853acb853aea853ada853aca853bca853aba853bba853ad9853ab9853bb9853aa9853ba9853aed753adc753adb753bdb753acb753b else 0xdba63acba63bcba63aed963bec963bdc963beb963bdb963bcb963bcb963aea963bda963bda963aca963bca963aba963bba963aed863aec863adc863aeb863adb863bdb863acb863bcb863aea863ada863bda863aca863bca863aba863bba863aed763bdc763bdb763bdb763acb763bcb763aea763ada763bda763aca763bca763aba763bba763ad9763bc9763bb9763b)))) else (if j < 51 then (if j < 47 then (if j < 45 then 0xecb93bdcb93beda93beca93bdca93bfba93beba93bdba93bcba93bfed83afec83afdc83aedc83aedb83afcb83aecb83adcb83bdcb83afda83aeda83aeca83adca83afba83aeba83adba83acba83adc983acb983aba983afec73bedb73bedb73adcb73bdcb73aeda73bdca73bdca73acba73adc973adb973acb973aba973aed873bdc873bdb873bcb873bba873bdba63b else (if j < 46 then 0xeb754bdb754bdb754acb754bcb754aea754ada754bda754aca754bca754aba754bba754ad9754ac9754bc9754ab9754bb9754aa9754ba9754ad8754ac8754bc8754ab8754aa8754a98754bda654aa8654aa7654a97654b87654afedc3afedb3bfedb3aedcb3bedcb3afeda3bfeda3aedca3bedca3aedba3adcba3bdcba3afed93bfed93afec93bedc93bedb93bedb93a else 0xedb54bdcb54bdcb54aeda54beda54adca54bdba54bdba54acba54bcba54aed954adc954bdc954aeb954bdb954bcb954bcb954aea954bda954bda954aca954bca954aba954bba954afd854bed854aec854bdc854aeb854adb854bdb854acb854bcb854aea854ada854bda854aca854bca854aba854bba854ad9854ac9854ab9854aa9854ba9854aed754aec754adc754b)) else (if j < 49 then (if j < 48 then 0xea964bda964bda964aca964bca964aba964bba964aed864aec864adc864bdc864aeb864adb864bdb864acb864bcb864aea864ada864bda864aca864bca864aba864bba864aed764bec764adc764aeb764bdb764bdb764acb764bcb764ada764bda764aca764bca764aba764bba764ad9764bc9764bb9764ba9764be8764ad8764ac8764ab8764aa8764aedc54bedc54a else 0xdca84afba84aeba84adba84acba84aed984adc984aba984aedb74bedb74adcb74bdcb74afda74beda74beda74adca74bdca74adba74bcba74bcba74adc974adb974acb974ada974aca974aba974adc874bdb874bcb874bba874bedc64aedb64aeda64beca64bdca64bdca64adba64bdba64acba64bcba64aed964bec964bdc964beb964bdb964bdb964acb964bcb964a) else (if j < 50 then 0xa9765bd8765ac8765ab8765aa8765afedc4bfedc4afedb4bfedb4aedcb4bedcb4afeda4aedca4bedca4aedba4bedba4adcba4bdcba4afed94bfed94afec94bedc94bedc94afeb94bedb94bedb94aecb94bdcb94bfda94aeda94bfca94beca94bdca94bfba94beba94bdba94bcba94bcba94afed84afec84aedc84aedb84aecb84adcb84bdcb84afda84aeda84aeca84a else 0xed965bec965bdc965bdc965aeb965bdb965bdb965acb965bcb965aea965bea965ada965bda965aca965bca965aba965bba965aed865aec865adc865bdc865aeb865adb865acb865bcb865aea865ada865bda865aca865bca865aba865bba865aed765bdc765bdc765adb765bdb765acb765bcb765ada765bda765aca765bca765aba765bba765ad9765bc9765bb9765b))) else (if j < 55 then (if j < 53 then (if j < 52 then 0xedb75bedb75afcb75becb75becb75adcb75bdcb75aeda75beda75afca75beca75bdca75bdca75afba75adba75bdba75acba75bcba75aed975aec975adc975aeb975adb975acb975ada975aca975aba975aed875bdc875bdb875bcb875bda875bca875bba875bedc65bedc65aedb65adcb65beda65beda65adca65bdca65aeba65beba65adba65bdba65acba65bcba65a else 0xedb95bedb95afcb95becb95bdcb95bdcb95afda95aeda95bfca95beca95bdca95bdca95afba95aeba95bdba95bcba95bfed85bfed85afec85aedc85bedc85afeb85afdb85aedb85bedb85afcb85aecb85adcb85bdcb85afea85afda85aeda85beda85afca85aeca85adca85bdca85afba85aeba85adba85acba85bcba85aed985aca985afed75bfed75aedc75bedc75a) else (if j < 54 then 0xeba76adba76bdba76acba76bcba76aed976bec976bdc976bfb976beb976bdb976bcb976bea976bda976bca976bba976bed876aec876adc876aeb876adb876acb876aea876ada876aca876aba876afedc5bfedc5afedb5bfedb5aedcb5bedcb5afeda5bfeda5aedca5bedca5afeba5aedba5bedba5adcba5bdcba5afed95bfed95afec95bfec95aedc95bedc95afeb95b else 0xedb96bfcb96bdcb96beda96beca96bdca96beba96bdba96bcba96bfed86afec86afdc86aedc86aedb86afcb86aecb86adcb86afea86afda86aeda86afca86aeca86adca86afba86aeba86adba86acba86afed76bfec76bedc76bedc76afeb76bedb76bedb76aecb76adcb76bdcb76afea76bfda76beda76beda76afca76beca76beca76adca76bdca76afba76beba76b)) else (if j < 57 then (if j < 56 then 0xfecb7bedcb7afeda7aedca7bedca7afeba7aedba7becba7bdcba7bfed97aedc97afcb97aeda97adca97acba97afed87bedc87bedb87bdcb87beda87bdca87bfba87beba87bdba87bcba87bba987bfedc6bfedc6afedb6bfedb6aedcb6bedcb6afeda6bfeda6afeca6aedca6bedca6aedba6bedba6afcba6becba6bdcba6bdcba6afed96bfec96bfdc96bedc96bfeb96b else 0xfecbaafdcbabedcbabedcbaafedc9bfedc9afedb9bfedb9afecb9bfdcb9bedcb9bedcb9afeda9bfeda9afeca9bedca9bedca9afeba9bfeba9aedba9bedba9afcba9becba9bdcba9bdcba9afedc8afedb8afecb8aedcb8afeda8afeca8aedca8bedca8afeba8aedba8afcba8aecba8adcba8afed98aedc98aedb98adcb98afda98aeca98aeba98adba98afedb7bfedb7a) else (if j < 58 then 0x3f00002f00001f00000ffedcbbfedcbafedcabfedcaafedbabfedbaafecbab else 0))))))
  (block >>> (i % 48 * 24)) % 16777216
def saved (i : Nat) : Nat :=
  let j := i / 32
  (if j < 18 then (if j < 9 then (if j < 4 then (if j < 2 then (if j < 1 then [0x814917c45ecd5a1a3c46b,0x157b35648ae1a3826e,0x82ed9bf5e7d15d2c548b522b868c124024a,0x5e7d79c3de8f381344494,0x215f82ed9bf55e915d3ce0b152be48b522b868c13cc4d11240027,0x215f81d59bf457515944e8f5b3ce0cf62c548b022b868c13cc4d11240027,0x215f66fcf160920027,0x20bb66fd79d44e06b513cc478,0x5e7d79c3ce0af91344474,0x857d9bf3c58027,0x215f66fd57d456513a2c548d922b86d91248472,0xaf622c06b01a40270,0x6f8179f567915d44e0d9c3568b39,0x82ee05566fd79f5e7559e457513836708d722b86d7092c249,0x215f66fcf16,0x4674d7b2c588b522c828e,0x826dbe1456d13c3568b9d22d08b2,0x6f8559d3c58d7b356868d,0x8d81a3846e11ac24e,0xf5d3d6093c092c027,0x66f979c5674f16,0x215f3c58026,0x215f3c5824b,0x857d9be4df4f592bdc8db1a3868d0140027,0x857cf16,0x3c58af622c0027,0x55f13bf4df4b39,0x3d68f592ce08f51a3446b,0x159d3d64f161a34027,0x5ef957c55e937b33d8b382bdc8d722c868d13cc474,0x6f857bf4574cf62ce0af7,0x159c55f157a4574f3833d8b382be4af7235c8b21a344f31344474] else [0x20bb66fd79d44e06b513cc478,0x567115d3d64f3a3ce0cf622c86b01a3868d13cc4d111a8027,0x209b66f959c55e8f3a2ce46d7125446b,0x3d64f161a34027,0x211e66fd79d13cc498,0x456cf3a3ce0b3922d48ae1b5c4f311b4027,0x66f979d567115f33d8b382c54af722b86d71a30027,0x159d456d13c44e0f5933d8b152bdc8ae1a30027,0x66f959c55e915f33d8b382c54af722b86d71a30027,0x81e59bf55e937b457513a33d8b3a2bdc46b092c027,0xf593c58027,0x19bf3c58027,0x3c58027,0x1be155ed15944f0f5d33d8af7123828e,0x209b826605b5e7539d2c588b21248249,0x209d826e09981ee0556f8579d3ce048d092c249,0x826e09981ee05b81660556f8579d4e7515f4574f382d74b1723cc24d092c249,0x205566f959c4e7515f457515944f0f3833d8b152bdc91523cc6d7135c48e0a3824d092c249,0x66f8f16,0x20bb81559bf5e7559e457513836708d722b86d7092c249,0x81e9be03d6caf71b5c070,0x6f819bf5e7137b457515944e8f5b33d8b382bdc6d71a50070,0x66fd79c4ded15d456513a3d6ccf62ce0b152bdc8b322b86f31b5c4d712c8249,0x66fd79c4ded15d456513a3d6ccf62c54af722d48ae1bcc6d7135c24d092c249,0xf16,0x85811be4570d16,0x19bf5e8179e5e711593ce8cf62cec6d71ac068d,0x3d74f582e706f511b4249,0x19bf56f915c3d60cf61bd446e11b424d,0x80d55bf567957b4d6cf5b3d60cf823d48b41a3848d11b8248,0x66fd7a05e7979c3d6ccf62cecaf722d06d71ad04b4,0x5e7115c34e0af71c546f61bd46d61ab8249]) else (if j < 3 then [0x66fd79c3d6ccf62ce4af7,0x20bd66fd5be45711592ce002d,0x82f59bf5e715be3d64b382bdcad10ac0248,0x45748b01240027,0x19bf5e715be3d6ccf62bdc248,0x19bf5e8179e5e7135b3d6ccf62cecaf71b5c6b412d0027,0x19bf5e8179e5e7135b3d6ccf62cecaf71b5c6d311b4027,0x19bf5e70f5b3d60cf62bdc248,0x66fd79c3d6ccf62bdc248,0x66fd79c3d6ccf62bdc027,0x847a09b81ee05766fd79c33e0b5b2ce8af322b86b0134c4b6092c249,0x19bf5e70f5b33d8af3,0x66fd79c3d6ccf62cecaf7,0x3d60cf61bd8249,0x19bf5e70f5b33d8af7,0x20fa8155be05e713583decb3a23d46b412384700938249,0x211e83e9be066fd79c2cf0b3a2ce08b41a3806c,0x20fa6f819bf5e7135a3decb3c2ce8b382bcc95a25606b51a3846e0938249,0xf182bc8249,0x66fd79c33d8b3a2bdc249,0x346495811b846b0938249,0x83e979c3decb582bd4af225608ae1a3846e0938249,0x20554decd192d60b3725608ae1a3846e0938249,0x19bf5e70cf62bdc249,0x3decb5a1a3449011ac027,0x1be04d68f7b3c60b5a1ac069011ac027,0x66fd79c33d8af7,0x19bf4d68b1b2bdc8d01ac86901230027,0x19bf3decf192cdcaf722d46b21a4046d0920027,0x19bf5e7137b4d68f7b3cd8f192cd88d51ac0027,0x157b3464cf71cd86d11ac068c0920027,0x1ac048e123024a] else [0x205755ed35b3d68d362cd86d0125046d,0x19bf4d7d35b45f0f7b3464cf72cd88d122d46b01a3046d0920027,0x5e7135b45f0f7b3d68f193460d172c646b01a30027,0x66fd79c3decf1933dcb3623448b51ac86b01a3046d0920027,0x19bf567157b3df0f1d2bdc8b51a3048d09bc24c,0x205755ecb362bcc6d01230027,0x815d57b4d6ccf92cd824b01b4027,0x66fd79c4d6cf7c3d68cf92be4af722d46d01a3046d0920027,0x66fd79c55ed35b3de8af722d46d01a3046d0920027,0x5e7157a2bdc68c,0x66fd79c4d6cb152bdc8b51b4068c11b4027,0x2097815d79c567157b3de8f1d1cd86d21ac446b09bc027,0x55ed35b45f0f5a3c74d371cd86b3,0x66fd79c4d6caf722c46d01a30027,0x20da66fd79c3decb192bdc8b51b4068c0120027,0x66fd79c34d8af722c46d01a30027,0x19bf4d6919c3d68af71ac8690123024a0120027,0x179c34e448e,0x209966fd79c55ed35a4670f7a3d68d392bdc690123024a0120027,0x82659bf5e7157b4d6919c3de8f5a34e4af71a4048c0120027,0x19bf5e7157b4d68f7a34dcaf722c46d01a40027,0x66fd35a3decd3723446d0,0x19bf5e70af722c46d01a30027,0x20fa6f8179c4d60f383cd8cf8123024a,0x19bf5e7137d4ded35a3df4f363c64af524dc8d522d4027,0xf182bd4af2,0x66fd79c4d68f7b3c64af522d46d11230027,0xaf92bc89581a5c68c1258027,0x66fd79c55ed35a2bd4af21b4468c1230027,0x2099567157b4d6cf7a3c74ad21a5c46e11ac24a,0x8266057815557b4d6c68c11a8027,0x826607966fd57b4d6cf7a3560af72bd4af21a3046e0928027])) else (if j < 6 then (if j < 5 then [0x81e607755ed35b34d8cf92cd849411ac027,0x207766fd79c3de8d582bdcaf21a30027,0x4d6d17c33e0af72bd468c11a8027,0x207766fd59c45f0cf82cd8ad01a4046e11ac027,0x66fd79c2bdcaf21a30027,0x55ed35b45f0f7d3d68b362b4c937,0x205866fd7be45f093a11ac026,0x203766fd57b4d6d17c3d68b362be0ad312c046b00ac026,0xd1724d86d311ac026,0x66fd79c55ed35b3d68f1d3c64d172d60ad32b448b111ac25100ac026,0x66fd79c55ecf5a345cb582bc8ad122c446b0a30026,0x20fe5efd57b4d6113c35648f722c44b011ac026,0x20fe82657bf5e7157b44f0af224dc8f722c44f912c04af11ac026,0x5efd79c4df135846f88d112cc251,0x5e7137c3c7425002bc026,0x83f97bf5e7157b3c74af92bdcaf224dc8b112bc46b02bc026,0x5efd79c55ecf1d2cdcaf92bdcaf224dc8b112bc46b02bc026,0x17bf3decb372b408d1,0x5efd79c55ed35a2cdcaf72bc8ad024dc8b111ac026,0x4decd5a2340719125049011ac026,0x17bf34e07191abc4940920026,0x66fd7bf5e7157b4d68af72bc8ad024dc8b111ac026,0x66fd79c55ed35a45f0af72bc8ad024dc8b111ac026,0xfbe3670af523408b111ac026,0x84019bf5ef935b4d6117c2bd48b112bc46b02bc026,0x19bf5e7157b45f0af72bc8ad024dc8b111ac026,0x66fd79c55ecaf72bc8ad024dc8b111ac026,0x19bf5ef935a3cd8f19,0x2bdcaf224d86af11ac249,0x66fd7be55ed35b45f06f71abc24b0920026,0x1be15efd57b4d6c8b11ac06af0920026,0x1be05e7135b45f0f5a3ce8f1d2c64ad41df0718] else [0x209766fd79c55ed35b3d68f1d3c648b11ac86b01abc251092c248013c026,0x66fd79c55ecaf72bc88b111ac026,0x20595efd37b34e049411a80af,0x209966fd79c55ed35a45f0f362c64af212bc49411a824b02bc026,0x66fd79c55ed35a45e8f5a2bc88f722cc4af11a824b02bc026,0x66fd79c55ed35a4670f5a2bc88f722cc4af11a824b02bc026,0x825d79c4d6d17c3d68f193464b18124046a,0x82660975efd57b4d6d17a3d68f582b408f2124046a,0x827557c55ecd5812bc46a,0x2099825d7bf5e7159c55ed35b45e8f5a3d60ad023dc46a092c026,0x826535b4d60d3612bc46a,0x826557b4e7135b3474af7234469b12bc46a0124026,0x19bf5e70af72bc868c,0x19bf5ef935b4d6117a2bcc6d51a3024b,0x66fd7be4e7135b4d60af31b5468c093424b,0x209966fd57d4d6d3582bcc6d51a30026,0x847a09981557bf55f535b4d60af3,0x19bf5ef935b4d60f192bcc6d51a30494,0x82659bf55f535b4d60cf72bcc6d51a304d5,0x20bd4e7135b4d60af31ad468c,0x20bd66fd35b4d60f1833dcb5b2bcc68c,0x209866fd7be4d6d35833dcaf31b5468c,0x19bf4d6d35834d8cf72bcc68c,0x55f157b2bcc6d71b4048c,0x157c55eccf72bcc93622d46d711ac24b,0x19bf5efd79c4d6d1582bdc68c,0x17be5670cf72bcc9361b4468c,0x66fd79c4d6d1582bdc68c,0x4decb3722d48ae1be46f212d046f,0x137b34e0b3722dc8ae1be46f212b848e11bc026,0x1be05e70b582be4af325608d122dc6f51b4046b,0x19bf5e7135a3decaf71a30027]) else (if j < 7 then [0x66fd79c4d68af71a30027,0x66fd79c2bdc68c,0x19bf5e7135a3cd8d382dec8b622d06d012c047311ac24d,0x55f157b3560cf722d026b,0x205766fd57d45f0b3622d024d,0x19bf5e70af711ac026,0x1be166fd7bf55ed3582bdc8b00924026,0x6f8157c4d60f5812c0249,0x17bf3cdcd5812c0249,0x179c4decf362cdcad022c04b40924026,0x5efd79c4ded3583cd8b372bd4af21ab84b411b0251,0xf7c33e08f823d4026,0x17bf5e7137b4d60f5a3cd8b582cdcaf52bc88b012d04b011a8026,0x5efcf7d2bcc8f511a8026,0x5efd79c4decb582bcc8b411a824d0928026,0x23406b71ab849009b824b,0x20995efd37b4d60d382d608b41a3446c092c026,0x5efd79c4ded35844d8f7c34e0b582cdcaf31ab868d12b849011b046a092c026,0x1be066fd7bf5e713582cdcaf70934026,0x66fd7bf5e713582cdcaf722c8026,0x66fd7be5e7137a22c0249,0x66fd7be3c64b372bd46b1,0x6f817be3d70f363c64b37,0x66fd7be4d60cf72cdcaf52bc88b011a8026,0x4d6d3583ef8d192e706d11ae868d11a8026,0x135b4d606bb1ad04d50924026,0x1be166fd37d4d60f5a2cdcaf32b5468d11a8026,0x19bf5e713582cdcaf722c8026,0x179c55e8cf72bdc249,0x159c55ecd362bdcad012342490234026,0x82f59bf4d6517c2d60b3a,0x1be05e793593d60f1d35f0d1c1ac44b0] else (if j < 8 then [0x19bf5e713592bdcaf222c8026,0x6f859bf4d60f3a3c64b36124c255,0x6f8135c4d6cf5a3c74d37124c255,0x1be05e715bf4d6117c3d68f1d2cd88d222c8693124c2490234026,0x19bf5e70af72bc8026,0x66fd79c4d60af722c8026,0x20fc567117d4560cf72cd86b01a34026,0x55eccf72d6468d135c48c09b0026,0x20996f8159e55ed35945f0d5833dcad11a3448c09b0026,0x19bf567957b4d6517c3560d1933dcaf31ad468d1230026,0xcf72cecb3623dc6b51ab828d0934026,0xcf72cd848e1234026,0x19bf567959c55ed35945f0d583464cf72bcc68d11b0026,0x66fd79c2bdc026,0x3d6ccf72bdc027,0x19bf5e70f5e3d68f363c64ad425608f622c04b1,0x203580bd37b3560d37246446a0920027,0x80d602f66fd79c567557b4decf363c64ad422c04b111a8027,0x815d57b4d6cad40924027,0x205780dd79c55ecd362c64ad41b5869301bc027,0x80bd9bf5e70f192cd8af72b58ad425608b21a444b111a8291,0x4d6cb3714dc4b1,0x66fd79c4d68f5a3c6491822c04b1,0x5e7159c4d68f5a22c04b111a8027,0x179c3cdcd5822c04b111a8027,0x19bf5e70af72b408b2,0x200e66fd79c4ded35a3cd8ad322c04b512c4027,0x82e20575e7117c3d78ad122c04b111a8027,0x815d9bf5e7157b3d78f5a2d60ad122c04b111a8027,0x19bf5e70af72b444b1,0x19bf55eccf72cd88f722d069012b824a,0x20fe55f535b4d6117c23c88d31a4024a] else [0x20fe81559bf55f535b4d6117c234c8b01a4024a,0x66fd57b4d6cf5a33dcad522d08b012b846b0928027,0x179c3c60b5a1a4068d11ac027,0x19bf5e7157b4decf5a3cd8cf72b548b01a344ae11ac027,0x20b9825d57b33dcb361a3868d11d0027,0x66fd57b4decf363c64d3833dcaf323cc68e1a3447411b0027,0x66fd79c55ed37b4568f3634e0cf722c88b01a4068d11a8027,0x19bf5e7135b4568cf72cd8ad11a3868d12c046a01a8027,0x19bf5e7135b3d68d5833dcb362b446911a344b011a8027,0x66fd79c3d68d5833dcb362b446911a344b011a8027,0x19bf3c60b371d6846a0940027,0x4decd192cdc8d122b846a01a8027,0x20555efd79c2cdc7581ab848f0924027,0x19bf5e7157b4ded35a3cd8d382cdc8ae1ab869111a8027,0x19bf5e70af7,0x45ecf583ce0b372bdc46a0920027,0x19be4d6117b3d60f382bdc8d011ac027,0x19be45ecf363c64b3723dc027,0x66f935845ecf583ce0d7b2cdcaf70920027,0x4e74f1835ecb3711b046a,0x19be4d6117b3d60f3835ecb372bdc027,0x20fb66f8f582cdc8d11a44026,0x5e7135b33dcb372bdc249,0x20fb5e70b372bdcaf223c846a,0xf383cdcaf711ac026,0x5e70f192cdcaf7,0x179c2cdcaf7,0x135a35ecb361ab8249,0x15be567517b35ecd182cd8af324d86d311b0026,0x56f959d4d6d17b35ecb362bdc8ae1b4c6ae11b0026,0x66f95be4d6d17b35ecb362bdc8ae1ab84ae11b0026,0x81d99be5670f582bdcad10924026])))) else (if j < 13 then (if j < 11 then (if j < 10 then [0x81d95be45eccf72b44249,0x6f859be45ecf5835ecb362bdcad10924026,0x1be166f97be45ecf7b3d60d7b2cd8af72b44026,0x15be4d6d17b3decf583c64af72bd4af222bc6af0920026,0x34d8af71a3048f11a8026,0x66f95be4d6d17b3decf583c64af72bd4af22b488af1abc026,0x6f859be5ef917b3decf5835ecb362bdc026,0x6f859be56fd17b3cd8d7b2cd8027,0x66f95be3c60d7b2cd8027,0x15be2bdcaf524d88b122b8027,0x15be45ecf5c3c64b361a344ae11c4027,0x56f917b3d60f192cd8af72b449360920027,0x56f917b3d60f192cd8af72b449361cd8027,0x81c917e45ecd3a22bc68d,0x56f959d45ecf583c64b362bdc027,0x5e70af7,0x5e74f7b3c60027,0x5e7535845ec027,0x5e7517b11ac049,0x179d45ecb17,0x137e4d7093623cc24b,0x179d4d70f363c64b3723cc8b61a3446a092c026,0x81e579d4d6119c3cd88b61ab8490092c049,0x179d4d70f7a3d70f192cdc68d123446a092c026,0x5e7535c4d64f192cdc9371a3446a092c026,0x179d56fcf7a3d70f192cdc8b01a3446a092c026,0x13583c64b3622c024b,0x179d4d713592cd8b1b2bcc936,0x1be05e7519c2ce0af3,0x5e755bf3c64b3622d48b222c068d092c026,0xf1a23c824b,0x157a3d68ad1124424b] else [0x1be055e919d3d70f1b2d64ad11a4424b,0x179d56fcf7a3d70f1922c88b01a3446a092c026,0x81de0574de8d1b2cd86ae0934249,0x2077815e05566fd79d4d64f58346c8d01b446ae0934249,0x19be56fd57a4670693124c249,0x19bf5e7557a346ccf723406ae1a444910924026,0x19bf55e919c346ccf72cdcaf723408b01a444910924026,0x15bf55e937a4d64af722c06af124c4910924026,0x56fd57a4670d1b33dcaf723408b01a4c691124c4910924026,0x56fd19c33dcaf92bdc8d223408b01a4c691124c4910924026,0x83f5be156fd57d45e8d581a4c249,0xf372bd46f5,0x20fd66f979d56fd57b45e8f5c2be4af222c069b1a4c249,0x83f5be066f95bf55e8f5c3c6caf92bc891a22c069b1a4449b0944249,0x56fcf7a2bdc68d11a8026,0xf372bd4249,0x15bf2bdc68d11a8026,0x56f935d3c6caf72bd46b11ab84b01234026,0x1be166f95be4d64fbe3d70f1b1ae06b41a44026,0x66f937a3ce0af723d824b,0x20326f8557c4e74f382bdc8f622d06b411a824b,0x1be156f957a4d64f363c6cafd2bdcaf22b448b41ae06b41a4446a0134026,0x56f957a3cd8f1b2bf4af72bc8ad122d06b81ad069111a82510134026,0x6f815be55ed17a3d608f51a44026,0x83fa05845e8cf80928026,0xf362bdcaf22b4468d11a8026,0x179d56f957b4d7517c34d868d11a824b,0x66f957d55e8af3234c6f71a44490,0xcf71a582d709a806a,0x66f95be55f557a4d64af32b5c8b21bdc68d124046a093424b,0x567537c4d64f1d34d8b7c23cc8b41a3424b,0x80d559d4d64b3724d86b911d004b]) else (if j < 12 then [0x179d56f917c3ef8f5a3cd8d362bccad72b448b21a3446a092c026,0xaf72b4468d11a8026,0x207d6f859be55f139d3d60f1b2b50493092404f,0x81f60776f8579d4d64f583c6cad41358493092404f,0x5e7557b467917a1358493,0x2bdc68d11a8026,0x55e935844e88b3124046a,0x55f557a2bdc69111a8026,0x80ddbe155f139d3d68f583c6c93622cc6911240029,0x80dd59c4e7537a3d686911240029,0x55e939d2bdc8f211a8026,0x826d9bf567539d4d6446a,0x567535934d893712bc46a,0x827609b5efd59d4e753594670d362bdc68e11a8026,0x209b5e7559c4e74f5a2b406d11a38026,0x157a4e74af711a8026,0x8269be04d64cfb2e70af711a8026,0x20772bdc93924d868e12bc494,0x55e8af711a8026,0x66f935a4d60f1b34d893712bc49411a8026,0x81699be4d70f1b1a384af09a8026,0x19be4e7535c3c6cd582de88b31a544af125049009a8026,0x19be5e74f1b3560b7a24dc8b31a5468c12bc4941240026,0x2bdc8d011a8026,0xaf711a8026,0xf7a3cd8af524dc75a1a384af11a8027,0x66f979d4e7535c3cd8f1b2bd468e11a8027,0x66f959c2bdc46c,0x20566f8559d55e935b346caf7234c4d111b0027,0x205666f957a4d6d19c2bdc8d31b5c6d11a5468e11b0027,0x46748f51a384d009a8027,0x19be4d6caf723d46d11a3846a] else [0x157c3e74f592bdc8b51ce44b7123824a,0x55e935a4674f9d3cd8b5a2bdc7371ad46951238027,0x66f919d2bdc8d1134446a,0x19be4674af7234446a,0x66f8af7234446a,0x135822c06d511b0248,0x135822bc6d5123446d,0x1be15e7493723404d111a8027,0x20b981e60596f8579d4d60936135446d0a3c027,0x55f557a2b5c7590a3c248,0x5ef957c3df0af723404d1,0x1be166f8af72b44936246c8d01a4c4d111b4027,0x1be166f8af7246c4d111b446a,0x137a2bd491b1b5446c11a8248,0x20576f857bf5e7539d3d60af5246c8d0134446c11a8027,0x20575e7557d3464b1924d88d01ad44d10924027,0x1be166f8b192bdc91b134446a,0x1be13674af7246c46a093c248,0x6f8579d55f46d71b444d61350491,0x66f919c2bdc46a,0x66f8f592bdc46a,0x1be14674cf72b4491a2340027,0x1be1567d35d3d70f1b2b5091a,0x1be14674f582bdc8d011a8248,0x6f8519d3d60af7234046a,0x20fd6f80f582bdc48f0924027,0xf5d33dcaf72bc8027,0x20ff81f5be04674f5c2bd4ad022c84710234027,0x19be2bdc46a,0x66fcf5a2cd84b412442b4,0x81559bf56fd37a4d64d362de84f7124446a0934027,0x20576f8137a4d713594670f583c74b362b4c46a0234027])) else (if j < 15 then (if j < 14 then [0x1be055e937a3d70b7a2bdcaf22b4446a,0x815d5bf4de935d2bdcaf222bc46a,0x19bf4d713593d60d7a2bd4af222bc68d12c4027,0x1be055e935c3c74d7a2cd8af72bc88af12c446a,0x1be055e937a3d70d7a2de8af72bc846a,0x66fd5bf4de935934d8b7a2cdc8d513dc4d111a8027,0x66fd79d56fd35c2bcc4f711a8027,0x19bf5e74b362bcc7360924027,0xf5c2bdc46a,0x2bdc46a,0x1be066fd5be4de8af7,0x3d6cb7a2bdcaf213dc027,0x19bf55e8f5a33d8af72bc8027,0x815dbe04d693593d60f1d3670b362bd4af22b4c8ae11ac027,0x66fcb362bdcaf22b44027,0x15bf33dcb392cd86f712b846d0920027,0x19bf5e755bf3d60b362bccad111ac027,0x19bf2cd8af72b44027,0x8b922d06d512d048d11ac027,0x8269be066fd57e33dc8d31a404d1,0x66fcaf72b44027,0x3cdc8f523c8027,0x826a05766fd3593d606d0092c027,0x8269be066fd57a2bdc6921a4068c0920027,0x15bf4d64d362bdc694123848c0abc24a,0x19bf2bdc027,0x15bf4d64f1a125048c0940248,0x6f819be4d64f5c3cd86f7125048c0940248,0x9361bdc6941250248,0x66f957a4d64f5823446981a50498125048c0920027,0x13592bdc8d112604941230027,0x81e19be55ecf1b2bdc93711b8048] else [0x1358467517a3c6cd1924dc8d122d46f81b40027,0xaf7092c027,0x4d7535824dc8f5125c24a,0x179d34e08b7125024a,0x179d4df53583de8d1b3464b582c64af524dc8d111ac24a,0x4d60f363c6caf724dc027,0xf372bdc027,0xf1b2bdc9371254027,0x202f66f957d3cd8f1b3560d3723e449101ac027,0x66f979d4d6117a3cd8f1b24d88f21a3c49111ac027,0x55e8f5823e046b,0x83f59be55e8af723e06d0,0x816602f3d6cf382bdc027,0x20fd4d64af723c86d01a3c027,0x815e03755f53593564027,0x205780dd59d34e4d361b50027,0x6f853592c6caf723e48f21bc868f01bc027,0x4d64f1b2bdc8f21bc86d01a3c027,0xaf72340027,0x4d60af723c8027,0x13582bdc027,0x82f607755e9359467c8b21a3048d,0x826609766f957a4d651583c6849011ac24a,0x209d825dbe14d651581a3446b,0x815559d4d64d362cdc8b911ac027,0x4de8d1b22d448e123424c,0x82760976f857bf5674d1b2bdc027,0xaf723cc027,0x66f957a3c6caf72bd48d322d468c124448d,0x19be55e8d1b25688d31acc06b,0x19be4d64f1b2bdcaf5124448e123024a01ac04a,0x83f59be5efd37d2d64af723d468d]) else (if j < 16 then [0x66f957a3c6cd1a2bdc8d122c0491,0x19be55e8f1b2bdcaf5234c8b5124448d,0x2bdc027,0x8d31244026,0x8b01a3c68c,0x19be567557c3c6caf72b444d61340473,0x66f957a3c6caf723d4491,0x66f959c55e8af723d06d0,0x157a33dc6b01a4446b,0x19be55e8f1b2bdc491,0xad022c024b,0x567557a3d64f1b2bdc24b,0x82ed59d4d64cf71b4468c11ac026,0x159d1c6c6f712d848c0920026,0x66f959d55e93593c6ccf722c08ae1bdc6f512b848c11ac026,0x66f959d55e8f1b2cd8af72b4448d,0x19be567557a3c6caf72b4448d,0x55f557a4d64f7c3c6cad322dc6d2,0x66f959d55e93593df0f583c6cad322dc48c0920026,0x19be567557a3d60f1b2bdcad123dc8f5,0x159d4d64b1b2bdcaf225e86af12bc249,0x19be567557c4e753593d60f1b2bdcaf21abc4af,0x66f959d55e93593c6caf7,0x19be567557a3c6caf7,0x66f957a3c6caf7,0x19be55e8af7,0x207866f8f1b2bcc4720924049,0x205a5e7535a3cd8d1b33e0ad322d4026,0x207866f979d55ed17a3d70f1b2b4493722d48b10124026,0x66f979d3cd8f1b34dcaf8235404f,0x19be2bdc249,0x157b4d7535845e8f1b34d8d1933dc77a11cc26d01bc026] else (if j < 17 then [0x157b4d74f1b3464cf72bdcaf51de847309b406f,0x816537d3560d3723406b01a40026,0x816579d4df4d5834dcaf91ac069001bc026,0x19be3cd8af7,0x66f8af7,0x8268d372bdcaf522c46b0,0xd372bdcaf51a3c06b,0x119c34dcaf723c868f,0x2bdc8d0,0x66fd37a3de8b7a234468d11ac026,0x4d647171c544b41230473,0x66fd79d4d6519c22e48b022b87151bd448c11ac28e0934026,0x202e33dcb3611b4249,0x4670af72b446b0,0xaf72b406b0,0x2bdc6b0,0xaf7,0x157a4ded15c456cf5d3ce8d161a50272,0x19bf5e7157a3ce8f382b4c69412c027201b8026,0x19bf55e8f3a3ce0ad31ac469412c027201b8026,0x19be4de8f382b4c6b11a504b0,0x2078815a03666f957a4568ad701b8026,0x207a66f957a45e8f382b5cad31ac469412c027001b8026,0x19be5e7517a456cf3c3ce093d1c64694,0x157a3cf0f3a3ce0f362b5cad31ac44b011ac27209c024901b8026,0x2096815a02e55e915801a8026,0x115a4564f5b3ce0ad31234026,0x3564b38123848d01a8026,0x202e66f959c55e937b3ce8d162ce06b112c048d01a8026,0x55e8ad11c546f51ac424901b8026,0x83f579c55e86d11340497,0x20ff83f6052567157a4decb1622bc6d11234026] else [0x83fd79d567137d4decf192c58ad023c88b31b4c6d1092c049,0x157a3458ad01b44026,0x80c99bf46711593ce8d381b544af123024d01b0029,0x179c55e8f5d345c6d112bc48c11b024b01b0026,0x19bf5e7559c3d74f381b544af11c0026,0x115934e0b1712bc026,0x5ef917a24e08b31b446b312c84af00a4026,0x159c55e8f5d345c8af1b444af11b024b01b0026,0x567157a345cb1622bc6d11234026,0x567157a3d74b1712cc470,0x159c55e8f5d345ccf622bc6d112bc46c01b0026,0x82f157d55e8d5909b824d,0x205666f957a4df515a3d6cf3c3564b171b544af09b8026,0x55e86d11ac4026,0x5e7515a4564d3834646d41adc249,0x20fd66f97bf467515a4564d39092c249,0x20fd5ef959f4df0f36,0x19be567d37a45691593c6cd392c68251092c249,0x157a4568f1b2c586d211bc026,0x20fd66fd57a4de91bf456d1593df0cf9245c8d811a80b3,0x20fd6f819bf55e937a467115b4564cf92e70b1a236049211a8026,0x20fd6f819bf55e937a467115b4564cf92e708d822dc6d81acc49211a8026,0x6f819bf55e937a467115b33e4b161b606b31a3024b0924026,0x6f8157a4decd392c58251,0x81c9be066fd57a4de919c457115b33e4b1611bc026,0x6f811363df0b161d746b21ac46af13d0026,0x1be066fd57a4de919c456ccf92c586b31a30026,0x1be066fd57a34e4b161ac4026,0x83edbe15e7137a46f91363cd8d9c2c586b311bc026,0x83edbe15e7157a4e711be3670d392c586b311bc026,0x66fd57a34e4b161ac4026,0x139c34e0b161d646b21abc026]))))) else (if j < 27 then (if j < 22 then (if j < 20 then (if j < 19 then [0x4e706b31ac446d,0x1be166fcf1d34e0b592c587591ac46af11bc026,0x81c979c45f0d383464b591acc46f11b0026,0x20725e7117c34e0d192d646b311bc026,0x19bf55e8b161ac4026,0x6f859be5e74f362c5875b1d646b21ac46af0944026,0x83f5be134646b311b4026,0x83ee0525ef979d45f11363cd8b5b23c86d41b406b30924026,0x83f5be15efd1be3674b5b1b606b311b0026,0x5e74b5b2d644f813404b7,0x55e8b161ac4026,0x8481be15efc6d81acc4b2,0x212084797bf5e7557a4570d3733dc6d81adc6b3145c4b6,0x8479be05e7557a4d706d81acc4b212c4026,0x847a0326f8157a34dccf72c5c6d81acc4f612c4026,0x55e8d592c5c6d01acc026,0x20576f857bf5674f592c74af41b6068c12cc026,0x6f859be3d64d592c74b1722bc6d81ac86b112cc026,0x17be5e7557a3cd8b172be0af42b40716,0x17be5e7535b4564b172be0af41c5c24d,0x1be1567d57d2bf0ad022d848c,0x8159be15ef979d55e935b33d8b172bd06d00934026,0x1be156f959f3d6cf3c2d74ad41b5006c,0x17be567957a45e91581ac44b0,0x1be15ef979d55e8cf61ac44d00934026,0x4de915b3de8f362c5c6b1,0x1be15ef979d55e86b113d84d00934026,0x207c6f8515c3cd8b5a1abc4f412d8026,0x82f20ba66f86b41ac846c,0x82f20ba81f1be166f91592c5c8b222bc6b21abc4f40934026,0x82f19be56748b222bc71713d84d00920026,0x82e9be166f957a3ce4d7c2c74b171b606b213d82510934026] else [0x6f8579d55e86d81ac4026,0x1be15e7557a1ac4026,0x179c3ce48b522c8049,0x82e579c567115a4564d392cd8ad022c86b21abc026,0x20fb82e539e4570f3834e4ad022c86b10934026,0x6f8557a1ac4026,0x179c55e8f3922c86b10124026,0x207a8171be03d6cb1d245c4d0124c46c,0x1be05e7559c4df8b1d2c5cb152bd08af1b6068d13d04d011b0026,0x6f8159d3df0f592c6cb152bd0ad01a3424b,0x66fd59d3d64b1b2c544f41358493,0x55e8f3922c86b11a34026,0x17e04d60f59,0x157a3ce48b21ac4026,0x55e8f391ac4026,0x1be04564f5d3d6cf382c5cad01ac86b112bc026,0x1be05e751583d74f3834e4ad01ac86b11a48026,0x137a34e06b21abc26f,0x119d3cf0cf61c5c6b21ac46af0920026,0x55e8cf61ac4026,0x1be04674f3c3c6ccf72c6c24d,0x19bf55e8d382c5cad4,0x1be05efd57a3cf0f383c6ccf72c6cb172b5024d,0x6f817bf55e8f3c3ce0f1b33dcb171ac86af0924026,0x157a1ac4026,0x1be055e8cf72c5c026,0x55e8cf72c5c026,0x6f8557a4df4d392c5c026,0x81597be4568f7a3d6c8d50920026,0x6f857be4de8f5b3ce0d382cd8af511b4026,0x20566f857be56f957a4decf3a1ad046a0928026,0x6f8557d55e8f7b3cf0d592c5c6b40ab8249]) else (if j < 21 then [0x8261be15ef979d55e937b3564b172b446b41a444d2134046a092c249,0x1be15ef957a4decd382c5c68f0924026,0x15be55e937b4564f3a356468e11b446a,0x6f857be4df537b4564b170924026,0x6f857be55e937d4decb170924026,0x157a4560af511cc026,0x6f857be55e8f382c5c026,0x6f851593ce0d36345c91723d471711b4026,0x1be155e8f382c5c026,0x3ce4af511b4026,0x33d8af51c5c47301b4026,0x15bf4dfcd592cd8af522b86b41a30249,0x1be05e755bf3ce0d59345cb362bd4ad51ac0692092c249,0x1be055e915833d8026,0x207845f11592ce0ad222b82ae092c249,0x1be056f917c4564f382bd48ae1ad02ae0924026,0x4571159124c2ae092c026,0x5efd37f457115934586b01240249,0x5efd37f45711593ce0d3822b86b00ab824b0924026,0x6f8117c4564d362bd46b00924026,0x84060995efd37f2b484d00ab804b,0x5efd15c4564f5d3ce0b172b487161a484d012c0026,0x6f811593d74f38345cb171df07161a484b011dc026,0x157a2c5c026,0x5e7117c3564d162c58af82b4c71611b4026,0x5efd79c45f0f7d3564d162c587591c5846d01b4026,0x3df0f7b25746b013e0026,0x17bf45f11593ce0b161ac0026,0x56f959c55e8f37,0x83fd79d567137d4decaf90944026,0x3cecf382bd49190944026,0xcf81c647161abc46d01b4026] else [0x157a45f0026,0x205855e8026,0x55e8026,0x20595e7517d11b4026,0x56f9158345cb1611b426d,0x83f605966f979c45ecd172bd068c11b425100a0026,0x20fd8165be166fd57b45f4251,0x83f60fb81659bf5ef917d2c5caf41abc46d0944026,0x83f60fb81657be45f4d171ac46af1a3046d0944026,0x205945f4ad011b4026,0x816517d11b4026,0x8164f7b345caf524d88f222bc4d111c0026,0x83f60593df4af523c846c0944026,0x20fd81659bf5ef8d9d34ec251,0x205955ed17d2bd04d00944249,0x205945f4026,0x81659be5e7117c2bd0251,0x20fd8169be166f95bf55f539c45e8d581a3c026,0x83f60b881499be5ef95bf55f537c45f117a3de8d582be068f0944026,0x205980c8d5c3560b9d2c686af11bc249,0x83f605966f8af40944026,0x20fd81659be45ecd192bd4026,0x83f605966f8d190944026,0x2bd48b11244026,0x83f605966fcaf524644910944026,0x81657bf4d64f7b2c5caf40944026,0x3560b192c506af11bc249,0x83f60595efd79c2c64af40944026,0x83f60596f859bf55ec251,0x20fd81657bf5e70f370944026,0x20fd81644910944026,0x816557c3decaf523d84910924026])) else (if j < 24 then (if j < 23 then [0x205955f0f7b3ce8cf62bd0026,0x83f20593d644910944026,0x82e20595e7159d44f0af40944026,0x81644910944026,0x157b2be08f923c868f11bc249,0x82e20983ce4b191230473,0x20593ce448c0944026,0x8164af40944026,0x205645f09590930026,0x20593d64af51240026,0x19bf567557b45f0af82b408f922cc24b,0x82e99be45f0f9d3dec6f9,0x8164f580944026,0x20590944026,0x66f957d467117a2be0ad013e42d1,0x8164026,0x179c45e8d582df08af1a3c48f11bc026,0x82e203266fd7bf4d6117c45ecf7c3560cf72be08f222c46af1a3c46f0924026,0x19bf5efd35845f0f7c3decf583560af82b40026,0xad112c4026,0x5e7117c3d60af523c8026,0x814a03245f117b356868f11bc026,0x66fd7bf55f4f7b2be0026,0x19e156fd57b2be8ad022d848c,0x67857bf55f157b4570af41b5868d093424b,0x19e15efd57c2be0ad624646d61a3c24d0924026,0x17bf5e7157c45e8f7b2be0026,0x17bf3decd3b1a384d0,0x17bf55f117b3decaf82b40026,0x19bf5efcf7b2be0026,0x66fd7bf3dec026,0x80da032567117b2ce848d092c026] else [0x6f80ad125f44d00928026,0x159c45ecb3a2bd4ad222b82ae092c026,0x200e45f4d18345cafc22c0492,0x1be0567117d45ecb3a2b4497d1340026,0x66fd7be2b44026,0xad013d84d1092c026,0x209c6f817be33dcb5c1a3c68c13d8026,0x20bc827207266fd7be45f4cf72d7068f13d849211bc026,0x2072815d9bf5ef917b3e70cf723d88b11a3c4f6124848c11bc026,0x815d9bf5ef959c45ec8f222c44f613404921230026,0x205681497be5670f9c22dc6b10920026,0x815a05266fd7be5670cf723c88b113d84921230026,0x20fd66fd7be45f117b33d848c11b0026,0x83f59bf45f517b3cd8ad022c86b11230026,0x20fd826d9bf3d74d1733f48f51a4404b,0x20fd826d9bf3d74f36345ccfd2bec8f222c46b1092c249,0x83f60bd66fcf36345cad023c88b3092c249,0x83f59bf5ef959c2bf08f61acc68e1340026,0x83f59bf567117d33d891722cc68f092c249,0x83f59bf5ef959c4d6d17b345ccf6245c8f6134024b0924026,0x66fd7be567117b1248026,0x117d45ecaf422d48b21a30493,0x3cec8b3124c026,0x20fd66fd59c467117d45ec8af124c4910920026,0x5670d1723408b31344026,0x83f59bf5ef979c5670d1722cc493123c026,0x66fd7be567139d2c5cad413d8499124c249,0x19bf5ef959c45ec026,0x82f1be044e0b1825f48b213d0026,0x66fd7be5e7117b0944026,0x157d4e70f5b23444d0,0x19bf3dec026]) else (if j < 25 then [0x66fc026,0x159c55f539c22c868f13d0026,0x157d4e70b1522c868f0944026,0x45ecf3a2b408b21a3424b,0x6f8517b3ce897b23408b21dec53a13d0026,0x81595be345c4930ab824b,0x56f939d45ecad123404d0092c026,0x6f855be4e7517b3cf08d022c84d0092c026,0x816dbe156f8f3c2c5caf513404930a34026,0x1be15ef917b2c5497b23408b21dec4d00954026,0x117b3ce8af422c8490,0x56f917b34e8d172bd48f623d48b222c404d,0x5e708b21340026,0x3560b192c508b211bc026,0x20ba82e19be56f957d4d7117a33dcb15,0x5ef917c3560b7a22c868f11bc026,0x8b21340026,0x13583efcb9d23444d012c4026,0x5efd17a1340026,0x17a15e7d57b45f517a3ce0f37092c249,0x56fd35d4d604d012c4026,0x45e84d00930026,0x117a1340026,0x80c95be4d711383d68b7b22cc026,0x1be146f91383cdcb7b23588b31230026,0x4d60f5b3cd868f092c026,0x6f84f363c64d9d2decb18235068f13d848c0930026,0x205266f95be55ed359345cb7b23508b31a3c24d,0x83f60526f851be44e0d172decb1823408b30944026,0x81595be345c4b30a3824d,0x205656f8d172decb1823d88f522cc28e0934026,0x1340026] else (if j < 26 then [0x930026,0x26,0x19be45751583d64f3c34584b4,0x205c81617be45e84d3,0x83fdbe14df517a4564d162b444b4,0x1be15e7537d45e91593d6cd162b444b4,0x66f95be3d6cf593c64d162b444b4,0x205a816179c45f04d3,0x816a0586f8179c4564d1633e0af52b4c6ae,0x15be3d6cf593c64d162b444b4,0x6f8179c56f91583ce8d1712d00ae,0x815a05245ed15833e897b23406d00928248,0x815a0526f8579c4560f592b48ad1,0xd18345caf51ab84d2,0x2056814979c56f91583d64d172b444b4,0x15be4e711593ce8d381a3c471,0x815a0525e715be3d64d172b444b4,0x1be05e755be4564f3812d0252,0x19be4e7537c3d6cf38,0x814917a4564b3825648b41ad04b40928248,0x20525e755be45e91593d6cf3c3ce8f38345cad522b86ae12d00ae,0x5e7537d4560f593ce0b392bd48f2,0x159d34f0d17125846b093424a,0x15be567537d0934248,0x19be56f824d,0x56f824d,0x15bf4e7cd5b2bd46ae12d046c,0x207c81d9be04560f5911a8248,0x159c4560d17093424a,0x5671158345c24d,0x159d345c47211ac24d,0x1158345c24d] else [0x456024d,0x137f45711593d74d1623c84b4,0x24d,0x1be04ef935c33dc8b61bd8248,0x20525efd79d4ef939c4d7117a4564cf71bd84d81234248,0x81493be4e7135c4d693584564cf72cec4d812444710928248,0x209d6f8137c4d70d5933dc491,0x4df135c33dcb3d2ce48d82358491123024a,0x6f857be4df115833dcb1d22c84d6,0x1be14e7137c4560cf722c88af13604d6,0x4b4,0x211e81f1be02c508b2,0x207c6f8157a4560f592c546f411a8248,0x211e82f207c6f815bf55e937a4560f592d708b222c48af13504b50928248,0x847a09c81ca0526f8157a3df8b1722cc6910928248,0x1be056fd57c4560cf712d4248,0x5efd35835608b21ac468c12d4248,0x20bc6f817bf4d60d5833dc8b222c46b112d4248,0x4d608b322c468d,0x6f817bf3cdcd5822cc46b,0x6f8157b4d60fbf3cd88f722cc6bb1a40491,0x6f8157b4d60fbf3cd8f1923dc8b31aec6b311ac24a,0x6f817bf4560cf712d4248,0x135833d8248,0x205756fccf6092c248,0x56fccf62c70b171a4048e1230248,0x56fcd1733d8b1723d4690123848c0928248,0x81595bf55f11583ce08f61a404b71250248,0x1be055f1158345ccf622cc248,0x56fcf5933d88f722c8248,0x83fdbe04560d592b447171b486d0,0x83fdbe055f11583cd8ad422c88b11ac04f6])))) else (if j < 31 then (if j < 29 then (if j < 28 then [0x66fd5bf55f115833d8af411b424b,0x1be055f1158345ccf61a40248,0xcf61a5c2d609ac06b,0x15bf55f157b3564cf6245c8b222bc6911234248,0x20bc6f815bf55e91582cd88b21a304b50928248,0x1be055f115833d8af422c869112d4248,0x33d891722bc68d0a34248,0x1be055f1158345ccf61a34248,0x1be05efd158345c248,0x117d345c8ae1a30248,0x15bf45f51583efccf62df4ad01b40250092c248,0x15bf45f515833d8b7d2bd4ad01b406901230248,0x1be04e7517d45751583d648d2124848c092806b,0x1be055f515d4560f59245c8b31b404d1,0x1be04560d1733d8af51a30248,0x6f8117d2bd08b522c868c,0x83f59bf3cf0b7d2dec8d422e4491,0x20fd6f813594560d1733d8b7d23408b31a3046b,0x8f523c86b81abc48e09bc24a,0x1be04560d1733d88b51a30248,0x20fd6f8157b33dc24b,0x1be045f4f1933dcad2123824a,0x1be045f4f383cdcb7d22d468c,0x1be066f957b3cd8f1b3c6493623c868f124446b,0x6f81158345cb381a30248,0x6f819bf55ed17d45ecf3633dc68d1234248,0x81f5be04d6517d4560cf613404931234471,0x159c345c91823408ae,0x159c45ed15834e8cf622c88af1a34248,0x6f819bf4560d1733d846a0928248,0x6f819bf4560f36345c68d0928248,0x117d45e8d172b4446d] else [0x5e7517d4560d1733d868d1234248,0x1be04560f36345c68d0928248,0x68d092c248,0x6f81158345c248,0x6f813584564cf722c8495,0x1be056fd35d4564cf72be0af424588b2,0x6f811593cd8cf72c5491622c88b11b506971234471,0x6f8115933dc91622c8697125448d11c446f,0x6f815be4564f382b5091622c88b01b40697,0x20766f80f5d345caf52b5091622c86971234248,0x6f815bf4d751592be0af424588b2,0x6f80d171a34248,0x1be056f937c2c5c46d,0x56fcd392be48b222c446d,0x1be05efd1592b408b21a30248,0x827d5c14df8cf933d88f42350694,0x15c156fd1bf45711593ce446b,0x56fd15c4564f3833dc46b,0x84060994dfcf7c3ce08d4124446b,0x8261be055f957a4dfd15c45648d422dc8b3134846b,0x21016f817bf55f957a4dfd15c4564f3823488b722cc4d211ac24a,0x6f815bf4564d1722cc6d01a3046b,0x117c2d6493823484b31238248,0x5efd37d45f0b5923488b31a304d212cc248,0x1be0345c248,0x6f80f383c74d3c34e48b31b5408f,0x1be034e0d1723508b3,0x55f115c4564f382c588d0134447411c0052,0x1be04564d1723408b722cc4d1,0x1be0457515823408b3145c4d1,0x66fd7bf4560b1623406d1134448c,0x6f80d1723408b722cc4d11230252]) else (if j < 30 then [0x8b31234470,0x6f80d1722cc48f,0x15bf3cd88b71234474,0x66fd15834e8d382d64ad4,0x8159be05efd5bf4560d38345cb38245c8d0134448d,0x205756fcf3622d847411c046c,0x20566f815bf4560d38345cb3824648d0134448d,0x1be056fd15834e0d172c5c8d0134448d,0x6f8115834e0d1723408b2134448d,0x1be034e0d1723408b2134448d,0x6f80d1723408b2134448d,0x1be03ce0d391b5448d,0x1be056fcd172b508b2135048d,0x1be0345c48f,0xad122c446a,0x6f811583464b5c2c588d3,0x17bf56fcb172b404d112cc470,0x19bf55ed35a2bd46d11a3048c,0x66fccf72bd46d11a3048c,0x1be05efd5bf4560f192d70af52b408d322cc6d11a304d7134448c11d0470,0x6f80d172bd44d1,0x6f80d38345caf5,0x1be04ded35b45608f51b4468e134026a,0x1be034e0d17,0x6f80d17,0x6f857bf4560f381b444d4,0x6f8557d55e91583decf3c11d0256,0x6f8557d4560f7b3cf0f3a33d86d5145c4d011d0250,0x1be14560af51b444d0,0x1be166f957a4564f5b3ce8f382c54ad41b544d4,0x345caf51b444d0,0x1be166fd57a4564af514744d412d4471] else [0x83f19be5674f1b2bd46f6,0x3d68af523d88f51bd86f5,0x6f859be5e74f593c6cd392bd48f222bc6d0,0x81491593c6cd172bd4ad422bc6d014744d4,0x1be15e7559d55f537b45691583d6cf3c1350250,0x6f8579d567517a4560d382bd46d41350471,0xf7d33e48f9,0x1be155f4f7c,0x1be15e74f5a34e4af522bc6d0,0x1be166f979d4560f192bd48af1b404d4,0x6f851583cf0cf622c08af1350248,0x1be14560f7b3d64d9d33e4cf62bd48af1350248,0x205656f917b3674d3c145c4d4,0x1be156f957b4e7517b4560f7b3d64d9d35f4af51b404d0,0x6f859be4560af51b404d0,0x1be145f0f582bd46f6,0xd172bd44d0,0x20566f855be4560f592bd06f5093c248,0x205c4575158345c06e,0x4560f59345ccf61bd44d0,0x11583d64d171bd44d0,0x1be15600d9d34f095c245c6f413502d4,0x55e935822d4695,0x82f17bf4560f5933dcb17245c6f413684d813502d4,0x6f8557c4560af41bd04d0,0x81da0566f8557d55e937b4560ad01350248,0x157d3670b5d2b684da,0x20768159be15e715be55f53594560b172bd0ada2b404da12d4248,0x213f66f979c1bd06b9,0x4560f59345c4d0,0x209c81ca05c81495be46f8b160928248,0x20526f8579c55e91be4564af42b688af13684b5])) else (if j < 33 then (if j < 32 then [0x6f859be55f139c3de8d9d2c54af4136046d,0x567537c2cd88b61a3048d,0x6f8559d4df13594568b1722d88af1bd048d,0x6f8579d560157c4564d9d2c5caf42b404d812d4248,0x1be166f957c4d60f592c584d8,0x20fd81c99be5e7539c44d8f362cd88f212cc475,0x66f97be5e7557c3ce8f362c58b142bd06d41adc471,0x2072814979d55f11363ce8f363674d172c58b141b504d811c4248,0x20728149be15efd5be46f8b161360248,0x814979d46f91593d64d172bd0ad0093c248,0xf59345c4d0,0x1be156fd17d33dc91d135824a,0x45f4f383cdcb16,0x1be13d60f383c64cf72c58af411b024f,0x20526f84f583c64cf72c58af412d424f,0x6f84f583ce44b5,0x66f95be45ed1383cdc475,0x8175be15e715be55f515844e0b172bd0ada2b404da13504b511d4248,0x6f8579c56f957d4560f362c5caf42b68ad01bd04f41368248,0x6f8579c56f91383d60b172bd0ada2b404da13504b5125447511c4248,0x6f855be3d60f3833dcb172bd0ada2b404da13504b5,0x827207880497be5e74f19357024f0928248,0x82620786f8579c4d6917a2ce08af0928248,0x20526f857be56fd35a46f917b33dcb3822bc4d611ac24a,0x345c4d0,0x1be156fd17b1344248,0x1be15efd17b1344248,0x1be15ef917c45ecf3a1354248,0x117b34e8b191abc248,0x80d95be45ed1582bd46af12cc46d,0x203633d8b182c5c6b30abc048,0x157b45ecd172decaf52b40248] else [0x179c45ecd172bd4248,0x203656f91582c607181ac86af,0x80da03256f917b4560d172decb181abc4b312bc46d,0x5e7117b345c248,0x5ef979c56f8f593c64d172c60474,0x179c56f917b345cad0,0x5e7117b345cad0,0x179c45ecd17,0x45ecd17,0x179d4560d172b44474,0x179d4560f5d345cad1,0x5e751583d74d17,0x115934e0b171abc048,0x80ca0125ef917a1ad86b311cc46d,0x5ef979d4564d172c5846d,0x179d4564d1733d8248,0x179d3d6cd172c58739,0x5e74f5b345cb592c58474,0x179d3d74d17,0x115934e0d172c5c04c,0x139c4560af822c8249,0x20fc6f8557b2be0af511a8248,0x20fc6f8557b4e711583d6caf524548b2,0x3d60cf6,0x56f8d17,0xad122c446c,0xd17,0x17be346473812cc249,0x6f84f7d2bd4ad211b02af,0x81e57be5e7559c2c64b161be06b711c42af,0x20fd6f857be56711be4564b192c58af422bc6f81adc4af11c42af,0x83f5be15e711be4564af422bc4af]) else (if j < 34 then [0x83ed7be5e74d1912cc249,0x1be146f8f7d3c64ad222bc4af11b02af,0x20795e74f7d2d6cb16256c8af1b4046d,0x179d3df4cf92d6c8b3,0x117a33e04d012cc46d,0x5ef979d5670f7d3c64b5b2c5895922bc7161b486d01abc46d,0x1be13df4f1d3c64ad222bc6af12bc2af,0x81e179c3464b161c586af13e04d1,0x179c45f0d1933e0b161abc4f812bc46d,0x5efd79c45f0d1933e0b5913404b3,0x3df4ad0,0x44e44b3124c473,0x83f57bf5e7157a45f0cf923c84b3,0x83ed7bf5e7559c4df4f7c,0x211e827205266fd79d56f84d812cc04a,0x212081ca0526f857bf56f8b161360248,0xad0,0x1be05e7515b,0xf5a,0x6f8179d,0x4564d192be091922c06b0,0x17be45f115922c06b0,0x45f517a35646b0,0x5e7446d,0x5e74739,0x179d,0x6f84f5d3d64474,0x66fd1583d64474,0xf5d3d64d182c5c474,0xf5d3d64d1822c8474,0x46c,0x20fd66fcd19] else (if j < 35 then [0x66fcd19,0x6f81159,0x1be0,0] else []))))))[i % 32]?.getD 0
def readInput (i : Nat) : Mask := mask (premise guard (inputCode i))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section0 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 0, Sat v (unpack (saved i))) :
    ∀ i < 24, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 0) hp h 0x6282910982c27b3 (by decide +kernel)
  have h := advance (base := 2747) (i := 1) hp h 0xab8ab990a99283f5ea8836272e36836602e054f685535775 (by decide +kernel)
  have h := advance (base := 2747) (i := 2) hp h 0xab856357568b69577c77e24635f3483049a1aa637d9bd80ba2c6a11fd19c (by decide +kernel)
  have h := advance (base := 2747) (i := 3) hp h 0xabba2c3b8156a87109946 (by decide +kernel)
  have h := advance (base := 2747) (i := 4) hp h 0xab8abb46c3b89bdabe49e49aabfaa695735f1138c316f41fa0e442 (by decide +kernel)
  have h := advance (base := 2747) (i := 5) hp h 0xab919777577714d3254b5ac09c89b077ca1e5c068b42c17d56342349a94b10b (by decide +kernel)
  have h := advance (base := 2747) (i := 6) hp h 0xab8ab9abb722a09a08a0795c3838d380b14d728727a912e08847caa2379127a1f54b53b93b83005415365b764762d7ce7958886aaac109261e62262049357724c2ad271268a029f3a8742342ca1e2ab9b026646c9ed (by decide +kernel)
  have h := advance (base := 2747) (i := 7) hp h 0xab8aa635f7ff41f442a0e16f87f0db (by decide +kernel)
  have h := advance (base := 2747) (i := 8) hp h 0xabb3b8a878700d1156a2c9bd (by decide +kernel)
  have h := advance (base := 2747) (i := 9) hp h 0xab8ab9abb722a08a0795c38314d14f728727a912e0884a234b53b93b85b7ac248748548c4900020ac61a4c77748897cd6495e5325ac3ac446c9b0a1e5c042c17d4230d3873 (by decide +kernel)
  have h := advance (base := 2747) (i := 10) hp h 0xab8ab9aba42ca69ac5423722a0949848aaac94b9f35ad4ae4ac75073a39a415a9d47ea63a563b59c82132951b926853b56861a68c77b (by decide +kernel)
  have h := advance (base := 2747) (i := 11) hp h 0x77524a24c1d05e04ce4be (by decide +kernel)
  have h := advance (base := 2747) (i := 12) hp h 0xab8ab9abb9eda65a8747e9f041e43ca0ba6f41d4294183c0a133d3a67a85aa13b3a5f43941fa179f1a5ea7547f (by decide +kernel)
  have h := advance (base := 2747) (i := 13) hp h 0xaa6ab7a0295735fac82922102711c156c53f0e661a785 (by decide +kernel)
  have h := advance (base := 2747) (i := 14) hp h 0xab8ab9abaabb722a09a08a0795c3838d380b14f7287275ad2e08846e079127927a6a51f31f46603b93b8300283201a91a23ac54ae4b04b24a04944880bb0f40bd75259357d5765585551a46e56ab6647cd8887945efac79b6325ac6a1e4729b046cac9a56a8729016320e9ed946aa82661b748356853b0ed61c0a177b7c868c3489d137da5f5ab1660ec115 (by decide +kernel)
  have h := advance (base := 2747) (i := 15) hp h 0xab8ab95fe77c79161e19653662954629564e2607f5 (by decide +kernel)
  have h := advance (base := 2747) (i := 16) hp h 0xab8ab9abb260268a06a5c4329cda6c42277c68c72238380b71914d6601226e59a429f7946aa3509e0a102a126a9f7425435a2592162e577535493488 (by decide +kernel)
  have h := advance (base := 2747) (i := 17) hp h 0xab8ab9abb722a09a0895c8d380b4327299cd2e07915ff6603bb30041877baa425b258acb8cc371acc2956291a44e94ee (by decide +kernel)
  have h := advance (base := 2747) (i := 18) hp h 0x1a45510bd4854b0 (by decide +kernel)
  have h := advance (base := 2747) (i := 19) hp h 0xab8ab949a4956a48e172b14d4b55c017f10d (by decide +kernel)
  have h := advance (base := 2747) (i := 20) hp h 0xab8ab9abbaad46aab6a61722a09a08a0795c3838d380b9c87295ad2e08847ca6e079127a5eb3bb300418aa4a28432abd7cc998acd61a77177c62d2fc68b795563916a0f8b63068887759b2a2042e42594eacf4b04a0168599134 (by decide +kernel)
  have h := advance (base := 2747) (i := 21) hp h 0xab8ab9abaabb722acaa09a08a0795c3838d380b7275ad4774339cd2e06e027a6a51f46603b84acad041e3004a049448873a59357655539a6e56ab6644157cd8887945efa99ac7a1c9b29b547266e6b79489f02252ab1b726653b56861c68c77b (by decide +kernel)
  have h := advance (base := 2747) (i := 22) hp h 0xab8ab9abb722acaa08a0795c383ad114d7274774339cd2e08847ca49349a4b53b8ad041e30068c8a577b41561aa99485a1c5416477ce8886869b29b54725c294817b109 (by decide +kernel)
  have h := advance (base := 2747) (i := 23) hp h 0xab8ab9abb9b2790a164778db5079b53bb4b55c217b472aaa8729f0a8aa650d113929948c71b53626a61e (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section24 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 24, Sat v (unpack (saved i))) :
    ∀ i < 48, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 24) hp h 0xab8ab9abaabb722a09a08a0795c3838d314d14f7272e088479127a6a53b8300ad14b55b750614a73a39a415ad257356368b6858897cdaca4774339cdad041e25b77ca99258a1cad324c5e55776aa79562d5df5364bf4874c70ac (by decide +kernel)
  have h := advance (base := 2747) (i := 25) hp h 0xab8ab9abb24a6867228d388949314f79127a7cd5e524c5776aa79562d5df5364bf4874c70ac (by decide +kernel)
  have h := advance (base := 2747) (i := 26) hp h 0x9f0362ab23619f7 (by decide +kernel)
  have h := advance (base := 2747) (i := 27) hp h 0x61e62d2667a32ab (by decide +kernel)
  have h := advance (base := 2747) (i := 28) hp h 0xab8ab9abb722a0895c3838d314d7297274332e079127a4b53bb3b841e774ad59b29b5a255c243517b425ad6ad753648c0d1872239ab2876 (by decide +kernel)
  have h := advance (base := 2747) (i := 29) hp h 0xab8ab9abbab2a5aa8e753149290a0972926625e3bb786418aa4a2832a365aacaad86f9d50d1a0b16e (by decide +kernel)
  have h := advance (base := 2747) (i := 30) hp h 0xab9abbaaa38930c36330032a33ba28418aa4 (by decide +kernel)
  have h := advance (base := 2747) (i := 31) hp h 0xab8a2375430132535fad9adaab4aa6a56ac429025e9d9a0c9a216e43d0d1439872a2836332a (by decide +kernel)
  have h := advance (base := 2747) (i := 32) hp h 0xac3 (by decide +kernel)
  have h := advance (base := 2747) (i := 33) hp h 0xab9abb536627a233b814f48748c4900020ac6494c75e53259b29b0adb7857fea87adca5ca76292800268 (by decide +kernel)
  have h := advance (base := 2747) (i := 34) hp h 0xaada5ca769ec2106d82cd1b963c (by decide +kernel)
  have h := advance (base := 2747) (i := 35) hp h 0xab8ab9abba0995c3838d380b7222e096296179127a66014d3007743b93b84b577b5b7ad8a2360908b8897cdadd48561e09062262d54f49304b7956aa57791e2ab2ad266268271ade9f3a02a87a569ed20eab09f5424439a282af2d263d1b76d6 (by decide +kernel)
  have h := advance (base := 2747) (i := 36) hp h 0xab8957442113a0e16f (by decide +kernel)
  have h := advance (base := 2747) (i := 37) hp h 0xabb6556958c38c13b88c256341fa8741e49e433ae0a5ca762108c51e4 (by decide +kernel)
  have h := advance (base := 2747) (i := 38) hp h 0xa2361aa5c32589821035f7779459bb3e53af20e1b709a49a56368b77c3493816a219f (by decide +kernel)
  have h := advance (base := 2747) (i := 39) hp h 0xab8ab9433a6c9cd9b59b241e72277ca2514d68b4354b55634255c249a17b1092ce94894eab2 (by decide +kernel)
  have h := advance (base := 2747) (i := 40) hp h 0xaadae2 (by decide +kernel)
  have h := advance (base := 2747) (i := 41) hp h 0x49a09a1b7946ab02cc94b94c36542432a439a28 (by decide +kernel)
  have h := advance (base := 2747) (i := 42) hp h 0xab8ab9abba0aa09a0895c38380b7222e09639629618847ca1f566014d3003bb3b93b84b5adf19761a48554f5416475b7ae17ce8887759b0ae3a2332535fae4aa6a5620e1e265619cae556368b6a177c37d348 (by decide +kernel)
  have h := advance (base := 2747) (i := 43) hp h 0xab8ab9abbae6ad4a0795c3838d3722a1ca1e4782e096288479127a14d9c842ca233003b94b54235c094b8739f317d10b0d349a48c56353668b62d77c7a161e2ad268 (by decide +kernel)
  have h := advance (base := 2747) (i := 44) hp h 0xab8ab9abaabba0795c3838d37222e09639628847916a514d3003bb4b5ae7a76ae63c0a205c0a1c5b842e1519c814a4250f473839a415a99ad0ab6475a23a5c9f787694ea2817d2922d117f10b0d413d49a48c71956353626861e77c68b (by decide +kernel)
  have h := advance (base := 2747) (i := 45) hp h 0xab8ab9abba689c89b03895fe89a6f4ae880b6e927a4941f46603005764886b55552af66ca2022942e4259f794e26a1ba56853b68c61c77b (by decide +kernel)
  have h := advance (base := 2747) (i := 46) hp h 0xab8ab9abb8ab68c77c10553525b57e63456456856c7b68832662682719619ec9f337c3b83db2cda97a043c3a887227c114f09b (by decide +kernel)
  have h := advance (base := 2747) (i := 47) hp h 0xab8ab9abb56456856556c3b82508832662732e89eca0499b2cda882127c155209b65f5351f5197 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section48 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 48, Sat v (unpack (saved i))) :
    ∀ i < 72, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 48) hp h 0xab8ab9abb3488aea195aa13f22224633c5559a18889d5664a08a0b3442193453499e0a102a1aeb0e60ed8c513b5a136335faaa9451b753b61c78f37f (by decide +kernel)
  have h := advance (base := 2747) (i := 49) hp h 0xab9475ab4a23a5c9fd1f70f457d898a283252101645a81f5720292ae9aad3af20e290163aecaea77b19761c8c553b13b1b75a194535f (by decide +kernel)
  have h := advance (base := 2747) (i := 50) hp h 0xab8ab9abaabbae8a0aa09a0795c3838d380b7222e09639629616e027927a6a55ff1f466014f5ad3003bba763b84a02834944884ae4ac5935765550bb7386e56ab66439a7cd8887945efac7a08415aed9b566e6b74339cdad0a99a1c9b2a2522541e2ab435425ad626656868c77b61c53b1b79482ceab294e (by decide +kernel)
  have h := advance (base := 2747) (i := 51) hp h 0xab8ab9abba02aa6ab747e88335f9639616e09f03bba773dd4183c6ae87224a05ad5a14aeac980a45b54a4530aca5f80216613d (by decide +kernel)
  have h := advance (base := 2747) (i := 52) hp h 0x2272109b55219b9a5f3b3 (by decide +kernel)
  have h := advance (base := 2747) (i := 53) hp h 0xaf01b994b42342ca1eab29b0a5620e1b7946948ab036394c32a424a28439 (by decide +kernel)
  have h := advance (base := 2747) (i := 54) hp h 0xab8ab9abb8ae88389859a9633bb77b61c53b520418af1aa4aaca2842332a42c363365aaa5a3a5a139163 (by decide +kernel)
  have h := advance (base := 2747) (i := 55) hp h 0xab85688c1599af268c6903489dda0e21a9d19c8a1ca569b21631395a3365aac94ba5fab21b953b37d5ab0a17c80ed0ec115166 (by decide +kernel)
  have h := advance (base := 2747) (i := 56) hp h 0xab8ab9abbaeeae8ad4a09a0795c2e09629618846e03003b93b84a05933838d327a6a549457680b1f41f566048855572214f5ad4ae6e57cd8886ab6644b2478a230f40bb7945ef752ac79b6325aefa87af319753509b62e7c02ad2689f342342ca1e9b0a562901632661099edab09f55862d22afa28424439 (by decide +kernel)
  have h := advance (base := 2747) (i := 57) hp h 0x3a1a3d47ba473a0 (by decide +kernel)
  have h := advance (base := 2747) (i := 58) hp h 0xab8ab9abbaf499fa689f31f77d2646ab046f3e01f36608113c63b8a878389f53e13d2af57388228eb54d4875354ac6255ad7911536a48e03fc9321032bc49828b570 (by decide +kernel)
  have h := advance (base := 2747) (i := 59) hp h 0xab8ab9af455554c54454254648766c1ef7da7c984e89a9639693d772b8dca1e14f5ad27a6a54713e94ac49422c5760c76b515c2afa4327556e0e66848be9a31e0665218 (by decide +kernel)
  have h := advance (base := 2747) (i := 60) hp h 0xab9a28a93a3d8143898dc964ab5aaca061f5a7379127a2e05936ef32a365656af754d53620462d1aa1e02af8bc275197624 (by decide +kernel)
  have h := advance (base := 2747) (i := 61) hp h 0xab8ab9abbaf448853638b24707849362d89004b7a13006d36b85fc57557929c2462649a09e19e94342c62cb29e2b4a0ca2f440 (by decide +kernel)
  have h := advance (base := 2747) (i := 62) hp h 0xab8ab9af41f73893039f39b59b67dd1f41f5660812a7391c3e01973c677daf6a8d9b08dc72b6103917916a514f08b0ac0e6054af8af953548709b4947bb5766b57a462c63029c2462649a09e19e94342c62cb29e2b4a0ca2f440 (by decide +kernel)
  have h := advance (base := 2747) (i := 63) hp h 0xab8ab9af455555821766e7c966c0c54ef6748987dd2e39b016da8b87799f22e56077364620a0bc4e948754e4ae65f5ad5eb1485ee73999a8eb9326252bc6c779128b4986a4570 (by decide +kernel)
  have h := advance (base := 2747) (i := 64) hp h 0xab8ab9abaabbaf43882e62f42e49629617ca3b93b8a8735e7fe8c17169ee9ed9899f3afa84a3e03c68561f9217afb55454f0c46606610e68188148259b99b093285da8c2bc7ac6728eb28b53948a62649379056f6a5 (by decide +kernel)
  have h := advance (base := 2747) (i := 65) hp h 0xa939329d076985d7ec8aaaac2bc18322e3652661391e27865a365661d006545485 (by decide +kernel)
  have h := advance (base := 2747) (i := 66) hp h 0xab9af49b06f031e7db9b2962543a56a8b99f5924dfafd3c64013e096baacab29c081d66048854f4a520e0ab1e2 (by decide +kernel)
  have h := advance (base := 2747) (i := 67) hp h 0xaf49a1245684246493575 (by decide +kernel)
  have h := advance (base := 2747) (i := 68) hp h 0xab8ab9a283899b5afc8987dd605a735432e66447c932aafe8dc81479127a1f566053648854d62d7a16b82afaffa93a3daaca062043652756566241e01978bc (by decide +kernel)
  have h := advance (base := 2747) (i := 69) hp h 0xab9af41f79b5afc8986601e220ea569b072b14f0ac48754dafa8bc7861e07732049a0a3a (by decide +kernel)
  have h := advance (base := 2747) (i := 70) hp h 0xaf46569b56f2b014a57135921e09a0204a3a (by decide +kernel)
  have h := advance (base := 2747) (i := 71) hp h 0xab8ab9af48dc81496472b391a1cb003899b59b63236f279127a6608847ca14d9b9a7353648854d54f5414b562d65a5c47a517d2ad9b746b46eb0213b2684a561e5925959a0a3a4342041998c869d1e656320649aa4010b9a294ba0c365440330a2f (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section72 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 72, Sat v (unpack (saved i))) :
    ∀ i < 96, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 72) hp h 0xab9af4afc898b009b98e079127a53662d7a527cb039b0a56a8b29091399f26650e77350b (by decide +kernel)
  have h := advance (base := 2747) (i := 73) hp h 0xab8ab9af49b59b6323b048987dd389a7348548c48761c64964678b9a099fa3a434a8b9b08dc391a1e72b79114d14f6254b50ac2855c07f917d2640d378687336537033026ca2f286440a40a0c9a2 (by decide +kernel)
  have h := advance (base := 2747) (i := 74) hp h 0xab8af41e426899f546568a8b6490af0e880478b13f61a15c53ba401b99a294ba0c365440330a2f (by decide +kernel)
  have h := advance (base := 2747) (i := 75) hp h 0xab8ab9abbaf43029a19a099f2dd7cd9b5afcb05b04389a3aa8b8846e0a739b04a072b8dc81439114f5ad27a6a51f41f54ac49455515b57666c6b52277a49b64343235a82adb065a313913815c8bca401976949a253556ea0c09b6304407bba2f2b42cb2759e9a06a93 (by decide +kernel)
  have h := advance (base := 2747) (i := 76) hp h 0xab8ab9af49f3afcb058987ddb04b076462457731cc5425462465357c91e262c9627a491c84a3e05553c60c067422ea8b9b08dc6b56a5576494 (by decide +kernel)
  have h := advance (base := 2747) (i := 77) hp h 0xab981466c1f4555 (by decide +kernel)
  have h := advance (base := 2747) (i := 78) hp h 0xab8ab98987ddafc3229c2b08b05b04b076462457735425462461965357c91e41e28c462c227aac1ad1af9256c096bb099b231eab29c08e427a6a5576494 (by decide +kernel)
  have h := advance (base := 2747) (i := 79) hp h 0xab8ab9af40ac7f71e46a403d03c48722b8d85ea59f4944ac4b00c73b71f513b57615c854168a405583b53ca231a63a0c6654f344021a41a6ac8bf7961972684e92b2630 (by decide +kernel)
  have h := advance (base := 2747) (i := 80) hp h 0xab8ab926a26826678444279002aa0e27a2a050e62d625629286297a40a633ca440a0c (by decide +kernel)
  have h := advance (base := 2747) (i := 81) hp h 0xab8ab9abaabbaf499f2dda8b44465f5469608848471f33b75552015587cd64932d3597fc41a442a0e9be519b0c78361a48553d4ac1bc1be0b720621aa426653ca (by decide +kernel)
  have h := advance (base := 2747) (i := 82) hp h 0xab8ab995d2e08846e06e65934a048561a77488a (by decide +kernel)
  have h := advance (base := 2747) (i := 83) hp h 0xab9abbaf4389b0aa239668de81672d46aab5954aa19639618847ca6e079127a6a51f466014f5ada699b2a773d53b8555a8b391a872d3444a2c35eb0b546641802b0db0e6463ca7e143aa40a962f13577fc3d940a89e6f877659461a4a0485 (by decide +kernel)
  have h := advance (base := 2747) (i := 84) hp h 0xab8ab9aba48553d65f4ac1bc1f32062010b7558 (by decide +kernel)
  have h := advance (base := 2747) (i := 85) hp h 0xb0e3caa40b1062561a63e28677426c2501987e1548646 (by decide +kernel)
  have h := advance (base := 2747) (i := 86) hp h 0xb1062561a63e28678326c2661987fe5480ac (by decide +kernel)
  have h := advance (base := 2747) (i := 87) hp h 0xab8ab9abbaf4b0a389a239668de81672d3b730c46a9feab5954aa19639618847916a51f466014f5ada699b2a773d53bb3b8555a8b391a8736a2d3a2cb11b0f9f3422a0e307359b12a403caa0c66521a1be53d61a09b6297837c00e61e85480ac7fe7fc41a440a632973b52d226a29571b26e5a056a58349410c4a7141 (by decide +kernel)
  have h := advance (base := 2747) (i := 88) hp h 0x9062049326e5792b2 (by decide +kernel)
  have h := advance (base := 2747) (i := 89) hp h 0xab8ab9abbaf47237cf95d80c79714d7268888841f56aa4b53b7a735b8b141977779bb32dab63599546938bf56341a49c442111a0e16f (by decide +kernel)
  have h := advance (base := 2747) (i := 90) hp h 0xab9abbaf43893033b7338b13b0a9668de81672d9617ca79127a1f566014d3b854153654d4884b5a8764d64862d1a15c2a2346a9feab5aa175e3d54454441c736a391a2cb153caa402062862f126c3576206541971e28c1 (by decide +kernel)
  have h := advance (base := 2747) (i := 91) hp h 0xab8ab9abbaf42786a479030362c4950df62a4ea6285666e04a14ed8aa2612dd648291294592a5da626f2a733f26ea3bd7d57eaa158a5a87414 (by decide +kernel)
  have h := advance (base := 2747) (i := 92) hp h 0xab96548bf8bc8be6933c8a707f4b178d98d88e33da3d9a733d53d88c1405ab53ca3cd1e2a41a9620640a54d81d660 (by decide +kernel)
  have h := advance (base := 2747) (i := 93) hp h 0xab8ab9a733d5359712445ab53ca32d4a544443aa409d43047e2357a966462f140a58c3d96e09007c9980642 (by decide +kernel)
  have h := advance (base := 2747) (i := 94) hp h 0xab8ab9af46601fb54d03e1991d18292065ac303235154a99a9a93c444a94a95108aa1aa249a1c588456368768d69d773781372374309354a10 (by decide +kernel)
  have h := advance (base := 2747) (i := 95) hp h 0xab8ab90485638842dd7c90685e3 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section96 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 96, Sat v (unpack (saved i))) :
    ∀ i < 120, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 96) hp h 0xab8ab9aba10865f80c13894093c6610e43f23579803cd64282a7c92f1884682 (by decide +kernel)
  have h := advance (base := 2747) (i := 97) hp h 0xab8ab98dd8e17de2796a58d98df8e3aa13e49003da84c3f08c17e432b65c1e155d67bb1a1f180e81d5540c6b1c49ab1b56f6976872867732503099c0365a96aac (by decide +kernel)
  have h := advance (base := 2747) (i := 98) hp h 0xa4373da407dc15b9a28b177368789d5667e249a40a1083f5941 (by decide +kernel)
  have h := advance (base := 2747) (i := 99) hp h 0xab8ab9af42796a58d98d88df3848dd7da3da3e4303b19aa18fd3f23f03cd7e47f2b1e32bb1d35d9866427c988476e2f135793c7464ad5ac15410849ab1b69768768d6a177378178e354380a10a96309aac365 (by decide +kernel)
  have h := advance (base := 2747) (i := 100) hp h 0xab8ab9af46936976875eb30377380c2de3093cc3052ed37236535799269daac788a9671da9d05584006f (by decide +kernel)
  have h := advance (base := 2747) (i := 101) hp h 0xab8ab92dd80c88430556335749a93c108 (by decide +kernel)
  have h := advance (base := 2747) (i := 102) hp h 0xab8ab949a495a123851086a493c2799a63578fd5162f12ea9802de7c9646642 (by decide +kernel)
  have h := advance (base := 2747) (i := 103) hp h 0xab8ab9af46485ea1f180e5348bca12aa118f55484c79a66d0c63bf138a8b4a5b20b2177351524e251b22b1b6a52787905756260fb2896d3a482c6 (by decide +kernel)
  have h := advance (base := 2747) (i := 104) hp h 0xab83e59baa2c84f1f1554671b23 (by decide +kernel)
  have h := advance (base := 2747) (i := 105) hp h 0xaf4a8b99f3bf773896 (by decide +kernel)
  have h := advance (base := 2747) (i := 106) hp h 0xab8ab96484878bc80cb25b16a12aa164d18f534a1d79a7a1b24b1f2786a479049518e6265758846b80fb2dd3f26d37733cd68724e7f256628925fa482c6 (by decide +kernel)
  have h := advance (base := 2747) (i := 107) hp h 0xab8ab93e59ba75f1d4235a9a93ca4840410815d2893d249a4ad62682f5ac7901516a574e56f20d28806f2d804c63f6db1bc (by decide +kernel)
  have h := advance (base := 2747) (i := 108) hp h 0xab8ab9af48fda48a4ca12a4b446a0c2792353f53b7a7caa68d52786a41dc3d2a839d48b270c9d87553c9ab340a9df2621362b31826bc5c65754b4495 (by decide +kernel)
  have h := advance (base := 2747) (i := 109) hp h 0xab8ab9abaabbaf4a12aa188824b24e898b253035ea65f80c1f180e3b72a284c3f26614895543382470c621b3cd534b264f082a4ed6460c267bb2815d2894ad6265ac7906a5b277311fc81d1dc9d49d88f240a56f3f549a941108 (by decide +kernel)
  have h := advance (base := 2747) (i := 110) hp h 0xab8ab9abaabb00480d65f80ca7066182d39738b38d1fc81d3b81dc7e84ed648b2618fb189e535971230fab530734c2f24a577343a58c687a966e040a7c93d964298290027928b6a425f495566 (by decide +kernel)
  have h := advance (base := 2747) (i := 111) hp h 0xab8ab9abbaf438a80d5ea65f80c1f1b25b296873b7918a733d5a70489554a684448327438fc414247954ab53ba3ca53484706d4ad626a872d34219d44f05ac790a8a6a53a980eb2a9baa2c2511562c610f63b49c04bb1b6d96481d41ba4ed1b71de9469df4043d2 (by decide +kernel)
  have h := advance (base := 2747) (i := 112) hp h 0xab8ab9abbaf44ed7f45635660043036482618848aa538b1b2dd6df6a54a179059262862a291294a5da62a733f26ea3bd7d57eaa158a5a87414 (by decide +kernel)
  have h := advance (base := 2747) (i := 113) hp h 0xab8ab9abb6a42798d99023b8a87 (by decide +kernel)
  have h := advance (base := 2747) (i := 114) hp h 0xab8ab9abb563566b2c004a0e7a39ba4018845383c93bd2dd6df9d44a11dc592b2d6a52787905756280fd28f6db3b01bca5d63fa732d86ea6af2623117a059da15a1ba879c6701 (by decide +kernel)
  have h := advance (base := 2747) (i := 115) hp h 0xab8ab9abbb2e4956a42798d99023b8a87 (by decide +kernel)
  have h := advance (base := 2747) (i := 116) hp h 0xab8ab9abb3e59ba40084f40188868780d5ea65f1f17a35ed2513d03c94892499d45548c80c813f4a75924f1b2f38c20a3111d41dc88f7e4b2ca7312d49c954111 (by decide +kernel)
  have h := advance (base := 2747) (i := 117) hp h 0xab8ab92798d88e380c9008ffa733d93d881dab540a3cda96 (by decide +kernel)
  have h := advance (base := 2747) (i := 118) hp h 0xab8ab980d65f80c898b2524b687a7048953462fb2bb29b30b312786a47904955756bc7a81ac4eab2c1dc9d43ca3d56af79c38ba16a309d8aa93cdab53f2 (by decide +kernel)
  have h := advance (base := 2747) (i := 119) hp h 0xab8ab94925665639a638d88495d2dd7c96df96c3ca4a13dc43a9d4592a9625f12440a94828b2c63d95839007be6d398209b1b76424851dc545 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section120 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 120, Sat v (unpack (saved i))) :
    ∀ i < 144, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 120) hp h 0xab8ab9abba733d5a1644593c954ab53ca3b843aa409d441da96a8aa3040a9489c0a1b3d93048bf7123574a52f159258c1246e08837c99007439824ad76f6425ac091b3349a49c10911113315859c96e3df94b7be09b1b94851dd545 (by decide +kernel)
  have h := advance (base := 2747) (i := 121) hp h 0xab8ab995db0e7ca5416477cf (by decide +kernel)
  have h := advance (base := 2747) (i := 122) hp h 0xab8ab981c810811a733d53da954ab5445444758b334b549a49549c6d26a42791111815c73dcb34 (by decide +kernel)
  have h := advance (base := 2747) (i := 123) hp h 0xab8ab909c10f61a12b8845926df4a1 (by decide +kernel)
  have h := advance (base := 2747) (i := 124) hp h 0xab8ab9abb444b357731f3660810811813917247a733d53b83bb954ab587b3caa872d3a8a23c43a838a96b36a2c9ba1fd2511bc2c6b3749c56388460195f2dc6df4a159212b0d648e53454d63b1b794694840498a3d208297f04b2086d91ba (by decide +kernel)
  have h := advance (base := 2747) (i := 125) hp h 0x9356f63f2c82d82c6288a9a97f4043d2 (by decide +kernel)
  have h := advance (base := 2747) (i := 126) hp h 0x53409b48c7bb0d02c6868 (by decide +kernel)
  have h := advance (base := 2747) (i := 127) hp h 0xab8ab93e5b3577344689665faa1aa62aa3f23cd6871f3b165638331fb88460195f2dc6df4a1592124129b3ab391bc6db0fd04c5750832a1993952a96aac2d263d1b66d393c04b980082 (by decide +kernel)
  have h := advance (base := 2747) (i := 128) hp h 0xab848509a1b693c3579802352ea67b601043082 (by decide +kernel)
  have h := advance (base := 2747) (i := 129) hp h 0xab8ab99baa56a2c773688251b321f31f56608101fd19730cb388338bcb3b49ab3c61a8846df4a159212412909b1087bb (by decide +kernel)
  have h := advance (base := 2747) (i := 130) hp h 0xab8ab961d61a53461c89889a88448c96a6df96c89d4a13e859512412909b0d07bb86986d2c63f525f40a9d8 (by decide +kernel)
  have h := advance (base := 2747) (i := 131) hp h 0xab8ab9af46012dd2dc96c96a38b9e565f48597a3da1f381254d206aa68331ac9282b4a96aac2d23e063d3c61b6975822a8b93c98023508267b043 (by decide +kernel)
  have h := advance (base := 2747) (i := 132) hp h 0xab8ab9773b16898b2568724bb321f56608101f81fb1972a230c83fb35b388bcaa13f23cdb3d81c89db3e48562d54d03e5ac154b3f8847ca56354149a6481081d37e29412063f5a4340a (by decide +kernel)
  have h := advance (base := 2747) (i := 133) hp h 0x93c9413f535740a2f1a43 (by decide +kernel)
  have h := advance (base := 2747) (i := 134) hp h 0xab8ab9af4937a43863a969d810415c0cdab5aac1334984ac48a2d24a35ad53b5355377251b97908db8da8d83df9ac3e0a737355933c62c71ff6fb6747bc7b965f1d622faa4040768183a8e3eb9e272b7828e15683f97e52566842dd3098843650765fd (by decide +kernel)
  have h := advance (base := 2747) (i := 135) hp h 0xab8aba12aa0caa116e75f4b45c56f83e8b410804ddb42a9d3577b92f153b82a488661 (by decide +kernel)
  have h := advance (base := 2747) (i := 136) hp h 0xaba6612044881b653b (by decide +kernel)
  have h := advance (base := 2747) (i := 137) hp h 0xab8ab9af4aa13c22e08846e03f29b485b75f2485f90764a03cdb1605c2475948bcb4389da2c2ea357a9a93c4043d2b4482f2f336fa9da96aac3655a31380cb48a04053b65f1b61fb (by decide +kernel)
  have h := advance (base := 2747) (i := 138) hp h 0xab8ab9abb2e09619608846e0248b357743b876e4d50764a0247a875938c11204b46e8b45a734443d5954ab53ca2d343a85fa40a962f135759f8bf1393d915c0cd40a4ac48a5ad53d0407321bc65f1fd (by decide +kernel)
  have h := advance (base := 2747) (i := 139) hp h 0xab8ab9af490aa57a5b40a91e47d27ca839b17903b753762b88f4866487e289da594066eda1ba8aa664132987e5256 (by decide +kernel)
  have h := advance (base := 2747) (i := 140) hp h 0xab8ab9abb6e74fc63b1205926e091e93c4fb4b404e7c96ef9805c66875b19ba3c949285fb4728f5716a42798d93b8a8790298a15f9480cd1b748a1d4542646 (by decide +kernel)
  have h := advance (base := 2747) (i := 141) hp h 0xab8ab9abbaf42796a58da8d98d84589ac3b83dc75b3b7300a874b5a83599902494ab39524a098a9df6e04fb2dd8837c996c4fc5646428e31240e26464869ba2621d42cf1bc7c053d09b (by decide +kernel)
  have h := advance (base := 2747) (i := 142) hp h 0xab8ab9abbaf44b445852b16d1497532dd8837c914f7287277265ada8b9ac3b83dc3b700aa87a8896c0310367315155229259ba1d464768848649257a0fa2a12cf5847c010809b93c53da831bc952 (by decide +kernel)
  have h := advance (base := 2747) (i := 143) hp h 0xab8ab9abb3d224b68789d93c2514924015823bd763b4812b5941094a39480e2b4ab496a479057104753728f5ad486a5b14b0a9a837ea8a5 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section144 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 144, Sat v (unpack (saved i))) :
    ∀ i < 168, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 144) hp h 0xab8ab9abb47d24b68789d4924015783bd251b4b404ab1483a8aa1b6b42478bf3d98d86a457128fa58 (by decide +kernel)
  have h := advance (base := 2747) (i := 145) hp h 0xab8ab979127a8d88e32dd7c918d96c77340a2473d98bf (by decide +kernel)
  have h := advance (base := 2747) (i := 146) hp h 0xab8ab968752a95d95f6df24b492578b4c9bab4d79053748648a6487e2928a3010038b0cd7d585f88f3ca3d5 (by decide +kernel)
  have h := advance (base := 2747) (i := 147) hp h 0xab8ab96a479049657057104753790d2915ad48648a14b0cd677109100abc9452b2a949ba400aa164a8fc7e45b125415f9892df2dd88377361b (by decide +kernel)
  have h := advance (base := 2747) (i := 148) hp h 0x48648a6420cd98a109948 (by decide +kernel)
  have h := advance (base := 2747) (i := 149) hp h 0xab8ab995d7c96df93c24b687492578582b4e30f9e53553d546aa5d9eb3ca95285f9d4b4f279902b5053d5421bc6461d41dc9ba0a88e34a396c58d40a9823d98361f3b31 (by decide +kernel)
  have h := advance (base := 2747) (i := 150) hp h 0xab8ab9687492b51863a96ab5a66a737268d86a479057457253729891148648a2566480cd7e5155a35398 (by decide +kernel)
  have h := advance (base := 2747) (i := 151) hp h 0xab879053762b4862986472567e5 (by decide +kernel)
  have h := advance (base := 2747) (i := 152) hp h 0xab99d8a96a66413b532798fd98058d4a31331895d000d03a (by decide +kernel)
  have h := advance (base := 2747) (i := 153) hp h 0xab8ab9af4a0c52a95f7c96df93c898687492b52a129412c83b730c7583f558aa833d209c9423f7b54ab340a95247186796c10f1bc94316e4b40585d018a0cf48a5375427906468e31d49ba (by decide +kernel)
  have h := advance (base := 2747) (i := 154) hp h 0xab8ab995d898b55a6f43a3cd3ca3f2ab5aa1aa93d5a168d888f7907d5537648486 (by decide +kernel)
  have h := advance (base := 2747) (i := 155) hp h 0x47ea733d5ab53caa9643a (by decide +kernel)
  have h := advance (base := 2747) (i := 156) hp h 0x53b5421b66461d2 (by decide +kernel)
  have h := advance (base := 2747) (i := 157) hp h 0xab8ab9863a964847ca48648a488aa10cda662dd88364464566061b99799c1f17730c066f9b492064851503100a5ad502155505398162a3590a7e527c2566a4298574 (by decide +kernel)
  have h := advance (base := 2747) (i := 158) hp h 0xab9abbaf4ab3aaa88848648aa12a688585156423b70cb03198aa8300a5b2a4815d (by decide +kernel)
  have h := advance (base := 2747) (i := 159) hp h 0xab8ab986385f67647d2dfa0caa19a284334c88384c9b49200c02f65572328673d23f53e1a4c90783c28920924e1ab77353861b (by decide +kernel)
  have h := advance (base := 2747) (i := 160) hp h 0xab8ab9a12aa13e37da54548a48448f24b7d33f284c75f6426448933cd1719977f20585d0b59681505b5ab5b0cd16218990aa4827c289790626 (by decide +kernel)
  have h := advance (base := 2747) (i := 161) hp h 0xab8ab9af4b1689824b24e2496873848c84925785fbb4695d95f7c9b56b5848648a6485151cb03100a5ad5021494b426330fb5c2c93d52543ca7e485f4000cd2b2100 (by decide +kernel)
  have h := advance (base := 2747) (i := 162) hp h 0xab8ab9109a1552b9487c02dd6df9aa98a09b58d124592 (by decide +kernel)
  have h := advance (base := 2747) (i := 163) hp h 0xab8ab9af43b7a739a7484a68414954ab5a5da872d3a963b063e28f1a35715506a465f7912795eb902b5e1334a35930514fc0610254c300f (by decide +kernel)
  have h := advance (base := 2747) (i := 164) hp h 0xab8ab9abbaf443a9d4444578a6825f2c6582b5f8d82786a462c57179b28f6b03b0a15a5da873f24143bd8a59c6a1b6b4 (by decide +kernel)
  have h := advance (base := 2747) (i := 165) hp h 0xab8ab9484a0eb0e578b609143ca3c98b162c3d57a779b6bd6b038ba16a309d8aa93cdab53f2 (by decide +kernel)
  have h := advance (base := 2747) (i := 166) hp h 0xab8ab99d89d49148f262c5756ac6253c97917a76a46bd57040a2893f5a4c (by decide +kernel)
  have h := advance (base := 2747) (i := 167) hp h 0xab8ab962c5756ad2dd2dca126b70942a266c1a71a87bb7c52c6a99a9aa9da4846aa956dc289aa258a5703f52d86a43d279197f625288 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section168 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 168, Sat v (unpack (saved i))) :
    ∀ i < 192, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 168) hp h 0xab8ab9993840469a5a6e02e246a47d52a95e2dd8837c92d8a7077064461c61d534b4009189824b55049265f58ab611f36dc8337c52f409e58d129592 (by decide +kernel)
  have h := advance (base := 2747) (i := 169) hp h 0xab8ab9a0b48495f2dd7c96df578446542646b6327829d2a127927c92890290a96c8e39ba1d420a8332d858ab64952a9d10f98012b4fb4fc (by decide +kernel)
  have h := advance (base := 2747) (i := 170) hp h 0xab8ab99802c66e02e158d7bb2dd59209b124 (by decide +kernel)
  have h := advance (base := 2747) (i := 171) hp h 0xab8ab9af47916a58da0036e0a763e0aa1aae62549495d2dd2dcb163cd2888e18df27e8dd97a2ae2d275f8f2b65a96a662981b81a655365f1f35eb83355fb668680d016d1294b44fc05c02507500f4d4 (by decide +kernel)
  have h := advance (base := 2747) (i := 172) hp h 0xab8ab9af4773b2589868789624e24ba68b40492578b5d48461d61a4e8b0e88495e95f6df2dca7052ab61a12aa12a23f23cd97ab6225f8b1b65a8ea96aaca7195b97f640b672786a462c5701a72897bba492c6 (by decide +kernel)
  have h := advance (base := 2747) (i := 173) hp h 0xab8ab9a0b47ea1230585f8473578bc1971f565f1f151b54e0335540c40e649300d48a5d00cd189 (by decide +kernel)
  have h := advance (base := 2747) (i := 174) hp h 0xab8ab9abbaf49a02dd888aa1777431a0eb693c99a296b80ca2f1f53301973658bc5a3710 (by decide +kernel)
  have h := advance (base := 2747) (i := 175) hp h 0xab8ab9af4a122c69a02dda729416d32c76e0aae43449994b4a02c858ab6a95244010fa0c9a230585f3570cd8bc48a19754e1f565f (by decide +kernel)
  have h := advance (base := 2747) (i := 176) hp h 0xab8ab99fb4402dd2c626ca0c2df7bb6d330598309b3578306208bc1970e61f556a5ea04b06d (by decide +kernel)
  have h := advance (base := 2747) (i := 177) hp h 0xab8ab99a230547ea1285f3578478bc1971f55ea65f1f151b06d54e55403304b0c40e649348a00d0cd5d0189 (by decide +kernel)
  have h := advance (base := 2747) (i := 178) hp h 0xab8ab9abbaf42c69a02dd888aa19416d32c77ca61c77743143494ba0eb6b4854ad5415ac14fb6cb6da0b80c3c91f51fb731197a2f8bc3301e0365656 (by decide +kernel)
  have h := advance (base := 2747) (i := 179) hp h 0xab8ab9abb3657f92dd8886567107ca6e061c5415a34854a0 (by decide +kernel)
  have h := advance (base := 2747) (i := 180) hp h 0xab8ab9abb95d80c8888841f56601fb61c1971998bc69d1e0563b6f94b2c76d07b949a53b488 (by decide +kernel)
  have h := advance (base := 2747) (i := 181) hp h 0xab8ab9abb47e2dd888a12aa188496777784791718e3f27906a527fa2f330372b709a23053cda4085f357a962868bca0656f1975761f565f1f154e5540c40e649356e48a2750cd2b4100 (by decide +kernel)
  have h := advance (base := 2747) (i := 182) hp h 0xab8ab9abbaf483074138a3029a02dd8883b730388461c777a8318e790b6e27fb719c081d1f56601978bc357305a0c4404349d977e68d5639416d07b949a53b488 (by decide +kernel)
  have h := advance (base := 2747) (i := 183) hp h 0xab8ab9af465f80c1f12dd1f74695509a25549607ca96746a5413b784ca73a830c6a9a0e8a958c8aa280565a37430a80f (by decide +kernel)
  have h := advance (base := 2747) (i := 184) hp h 0xab9568b736601fb1b653b09a48849a (by decide +kernel)
  have h := advance (base := 2747) (i := 185) hp h 0xab8ab9abbaf4a12aa1b68b25303b163b72de9a02dd8883382ed4312df88461c992a0e98318e7d1b727909e1a9aa9d6a578284042ba0c9a2a95aa293cb74494b1b09168d781b261fb19969d372374309354a10 (by decide +kernel)
  have h := advance (base := 2747) (i := 186) hp h 0xab8ab9abbaf46608101fb8173029a02dd888a7ca731991b630343188461c53b09aa0e7710934887d149ab1b68d78169d3722fe309a63a10483354aa2374 (by decide +kernel)
  have h := advance (base := 2747) (i := 187) hp h 0xab8ab9aa1b16a8bb682dd2df8846e096798384c3f2b75a8eb729e1a9b93d782b7665f80c1f13cd9a2a9643faac443a103093656975fd5630760405540c61381085a349a4a0 (by decide +kernel)
  have h := advance (base := 2747) (i := 188) hp h 0x52603501d4ef0c81398c1 (by decide +kernel)
  have h := advance (base := 2747) (i := 189) hp h 0xab8ab94a04946a438c59f56a5ff21eb780e60c45544ef04001d0760134d7 (by decide +kernel)
  have h := advance (base := 2747) (i := 190) hp h 0xab8ab9abbaf480d5ea65f80c1f130299f2dd6206a58db8d9ab63079a3b772df8846e0a773b8359a96a879c098981d96b84fb794855540c810f13f49c4a756369378771b0540704cc0100204f6 (by decide +kernel)
  have h := advance (base := 2747) (i := 191) hp h 0xab8ab9abbaf4b68b252dd88844496088461c7778473b7a7318e48532da83954ab59fe7903592d378a8cab7a1f566019754d5518bf69341a56349c09c1bc1be206213a403b59a2a63a0c440 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section192 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 192, Sat v (unpack (saved i))) :
    ∀ i < 216, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 192) hp h 0xab8ab9abbaf4b68b252dd88844496088461c7778473b7a7318e485a83954ab59fe7902d378a8cab7a1f566019703e5acb7ba2c2ea15635710f69349c563 (by decide +kernel)
  have h := advance (base := 2747) (i := 193) hp h 0xab8ab9abbaf4b25a68b682dd88896088461c7773b718e790b77444a73847a83ab59fe78a8ca7799c2b7c9542d3b7a1f566019748853d5551bc1be1fd1ffa2c73522b32d5ad0c73594b04ac0bd15c213a403b59a2a63a0c44041a8bf (by decide +kernel)
  have h := advance (base := 2747) (i := 194) hp h 0xab88bb3d5a7380c59f3caab59fe43a85fa963680cd26c12a1399c09f081d90327f626790 (by decide +kernel)
  have h := advance (base := 2747) (i := 195) hp h 0xab8ab9af490ba5a993a1d4699b147db7d46a7708839609673b7920a832a29e15df26429c27e62c790628 (by decide +kernel)
  have h := advance (base := 2747) (i := 196) hp h 0x8b9138a9d5a3a968c4aac (by decide +kernel)
  have h := advance (base := 2747) (i := 197) hp h 0xab8ab9abaabbaf4b7db1653561e4e962261b62048800148a8ce8836606612df9619606e02e396796580d80c1f151b3b84a03c23bf4efa87594a8b989992b7e983aa13f284c9303cd0c663582a4c1b7fb809e19e78308fa3f503362600d7905d018915c0cd4ac86385f5ad40a3c97328e3 (by decide +kernel)
  have h := advance (base := 2747) (i := 198) hp h 0xab8ab9abbaf4ab3ab7b16a1da833ea3b73bd9602dd8837c96845425646464987d46c489492ba1b (by decide +kernel)
  have h := advance (base := 2747) (i := 199) hp h 0xab8ab9abbaf49b1a833ea3b73bd8d8960a8a7902dd7c9a1b53711f5427036468a57d461d894776 (by decide +kernel)
  have h := advance (base := 2747) (i := 200) hp h 0xab8ab938960c8108d896060a65f7902dd7c9a6f55053711f54270c83e84020d646a1d9521d47d46ef63e1a328f25f61d77689e890a3038b (by decide +kernel)
  have h := advance (base := 2747) (i := 201) hp h 0xab895d2dd8837c968488e5645424986461cd7f97fe3d51393ca104934 (by decide +kernel)
  have h := advance (base := 2747) (i := 202) hp h 0xab8ab9646b3575847d4b530b1cd5e4b81b7d7f97fe0677833d52661393caa409342861046254987910496a4 (by decide +kernel)
  have h := advance (base := 2747) (i := 203) hp h 0xab96bd8e45766a5494 (by decide +kernel)
  have h := advance (base := 2747) (i := 204) hp h 0xab8ab9b352451209173d38474842464b4555b8562c66c2df7ca1a8b865481e61ad92596b19826cb8740a9c03d93f512a9879e78fa3d53caa409342861046254987915706a4 (by decide +kernel)
  have h := advance (base := 2747) (i := 205) hp h 0xab8ab9abbaf4a829c09283029a099f2dd88877730463030396079677d8b068e8b29a242b4408d4a9d4347916a562549456857656a8b96ad6ac9e79a59a4a73a47a979fe3a526e287 (by decide +kernel)
  have h := advance (base := 2747) (i := 206) hp h 0xab8ab94984944962dd4840976a59608d68d43099a236f934a9d1041b38b99171e659f0fc5481390ac7fe (by decide +kernel)
  have h := advance (base := 2747) (i := 207) hp h 0xab82786a44f80490670214c900f (by decide +kernel)
  have h := advance (base := 2747) (i := 208) hp h 0xab8ab926c26628b4865358b9a155d956a9ec7fe9f05702a43120e6a9847d1cd75b6a424730b14f6467917251496259a54b4b82a470592880642cf7c0 (by decide +kernel)
  have h := advance (base := 2747) (i := 209) hp h 0xab8ab90a378365f5eb657b8b791625b8c27f286732a4014f9a20aca0c7fc44041a (by decide +kernel)
  have h := advance (base := 2747) (i := 210) hp h 0xab8ab9af459fb81b7db16a98484783776a1da68594b83a5b9fbb843b788e917414a87b852df7ca6e09679893c2b88b8a576b896bdb8d5480921e656a1ad26c62c27829e27fa0ca2c4402b243426e9e79fea73 (by decide +kernel)
  have h := advance (base := 2747) (i := 211) hp h 0xab8ab9abbb7da98b81776484b82b8e4a04a44a303c6e04ff0a895d2dd8834fca6f52203676f8b200a9801dc1335ad5b115515fa3089e6f74013bd8a87017e7a87a83838a5b1f320d65f550 (by decide +kernel)
  have h := advance (base := 2747) (i := 212) hp h 0xab8ab9abba873b838c60d811961a17a164e565f2dd7c945eaa94e7553542a666162166463901d8a358a3 (by decide +kernel)
  have h := advance (base := 2747) (i := 213) hp h 0x1cd7d47f97fba733d8ab53cda96 (by decide +kernel)
  have h := advance (base := 2747) (i := 214) hp h 0xa96a7e3cd9e93d8 (by decide +kernel)
  have h := advance (base := 2747) (i := 215) hp h 0xab8ab9b3524548424662cb9164603c5425937c91202df9609679694b49177580581a7b92ab5a733f29835d07bb3cd8fa1892c6937a431042864986255707916a4 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section216 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 216, Sat v (unpack (saved i))) :
    ∀ i < 240, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 216) hp h 0xab8ab9abaaf41ef19e4841f38108d1275201833a729a69173d3758aaeaa155898077476f895883303b1696777d1fb3c292065e5461e09e8b8f436b932de97943a934a96443a102a162c1a71b17bb6c22c65782864988f91041895d00584b414a0b7208 (by decide +kernel)
  have h := advance (base := 2747) (i := 217) hp h 0xab8ab9af454c65314ea129e60ac30ea7230c91714f0fc3031cd7257235ac1491484966469a59a35b14b473f9a073d8fa059a90570aae6a4b81b7d79177d625b8f286288a962c6a067bb2750645dd (by decide +kernel)
  have h := advance (base := 2747) (i := 218) hp h 0xab8ab9abbaf4ab5aaa2e14843c22dd9203009606e02a2a734a07f998359983074154e65fa069e8b95436443a1070f3089c41ef19eb94a439a38d46a54945766c21b162c2a1275 (by decide +kernel)
  have h := advance (base := 2747) (i := 219) hp h 0xab8ab9abbb7db16b81783776484b8fb90a153b8890a88b932dd2df960967969b96a96a7ea639a39e93b57238d414f7916a509b0e662949429556a26e9fea732972cb7bb (by decide +kernel)
  have h := advance (base := 2747) (i := 220) hp h 0xab8af4a8b99f3bf9657db7c9646542 (by decide +kernel)
  have h := advance (base := 2747) (i := 221) hp h 0xab8ab995d2dd8837c938a30c68556403654277349800a64676f7701d27dd98098420984c3f254e3cd65f1f683f993a9da96937aa41049991625b6 (by decide +kernel)
  have h := advance (base := 2747) (i := 222) hp h 0x36536faaca9da96 (by decide +kernel)
  have h := advance (base := 2747) (i := 223) hp h 0xab9abaaf4a63a473bfa8c6efa11a9d9a53d2a99a4844430c1cf7dd64846a42b59211f3f5ab68040a6aa2b7d71e8c9a957744a768452248a56ab994947ca6a76418f3979 (by decide +kernel)
  have h := advance (base := 2747) (i := 224) hp h 0xab9abaabba67a1130cb7db16b81b352468a477448462c68488d522b98a489e1444868a9aa1daa1b997ca6e09674a092075f3f25935991ab3cd12070c1e04b454605c6466410755e41cf2ef4c48044d41e3b9a2f32feb9baaca718c48f95686a7494 (by decide +kernel)
  have h := advance (base := 2747) (i := 225) hp h 0xabbab5aac3b99e53e092a5d03cd6c4189a83104ab3937 (by decide +kernel)
  have h := advance (base := 2747) (i := 226) hp h 0xa4c3f53d25d018a10793a (by decide +kernel)
  have h := advance (base := 2747) (i := 227) hp h 0xab8ab9abb8f38b2a963573557f78b91902f19eb546037641a1500d7ca3b88838a676f03625798000a6c4a4d5b1a83a5bb9e35934c9341041b315f20d8385501f365f (by decide +kernel)
  have h := advance (base := 2747) (i := 228) hp h 0xabaaf4b81b7d30377648477d68488d522b0e24662cb9cb977f730f54691764679f7df8b95684944986a70977dd03700db9da7eb9f43a3cd3ca3f23d5aa1 (by decide +kernel)
  have h := advance (base := 2747) (i := 229) hp h 0xab8ab9a98b16ba0b81b7d2de484b973577f72f1305546a40a0c7238d41546a527e0af49426480456869a68e78b34d34c372359aa1 (by decide +kernel)
  have h := advance (base := 2747) (i := 230) hp h 0xab8ab9af442b3cd3eb7238d47da1546a527e30349426477d56868e0e834d78b372 (by decide +kernel)
  have h := advance (base := 2747) (i := 231) hp h 0xaf48040920af16d1544b415005c06a (by decide +kernel)
  have h := advance (base := 2747) (i := 232) hp h 0xab9af4a968842e5a9d68230374f77d691ba326c36f78b2f3a47354374 (by decide +kernel)
  have h := advance (base := 2747) (i := 233) hp h 0xab8ab9090a0c2dd9a29e16e06920df5d77866a4791625286a9b43f4bf4c7ba4aac443365a10309 (by decide +kernel)
  have h := advance (base := 2747) (i := 234) hp h 0xab85fd26427e6a45a31380ff4960490675e9 (by decide +kernel)
  have h := advance (base := 2747) (i := 235) hp h 0xab86a449427e568264 (by decide +kernel)
  have h := advance (base := 2747) (i := 236) hp h 0xab8ab92dd9e17ca6e09676534a0920ba5ba76a58d6309045ba6365aaca96a9d90b36f0f60af804 (by decide +kernel)
  have h := advance (base := 2747) (i := 237) hp h 0xab8af4303b16b7d77db81484ba02de9a099f2dd2eda8b967992ba19e1a9a444aa14313f2920a0e7d1ba2a0c9a2a40a95aa2ba85461e01961ab26462c29c (by decide +kernel)
  have h := advance (base := 2747) (i := 238) hp h 0xab89676f22dd6df5924a1 (by decide +kernel)
  have h := advance (base := 2747) (i := 239) hp h 0xab8ab992089b2dfba988eb7daa1ab58836eb61b3d59823ca93443aa962a89256f789e3dc40aa503d98361f320a65f1b3489539 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section240 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 240, Sat v (unpack (saved i))) :
    ∀ i < 264, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 240) hp h 0xab8ab904303f5395347b2a153a76601b3a0b5ea1f12201fc2355ed55467c67b20a6683d89a8a73748a4e9893cd77414ca942df5acab52dd6df4afa964a1162a3059212b89e (by decide +kernel)
  have h := advance (base := 2747) (i := 241) hp h 0xab8ab9ab587baa1a5d23c3d59823b03ca43a934a96bac48948e65f0d61f312b83689e3d940a (by decide +kernel)
  have h := advance (base := 2747) (i := 242) hp h 0xab8ab948948c65f0d01f3868980833 (by decide +kernel)
  have h := advance (base := 2747) (i := 243) hp h 0xab8ab938a9802f415d51c1734ad80c4b55ac05b72815174e99320da9d1b393493734c3cd2f63e074a (by decide +kernel)
  have h := advance (base := 2747) (i := 244) hp h 0xab8ab9af430f6f26f51296f0b7dba994f3b73bf776414a87bab2a207f07dbad9e53f29973cd8b2bae53903f04366067b51b51ebafa482351ad1b39259376f789e40a3f5a4c (by decide +kernel)
  have h := advance (base := 2747) (i := 245) hp h 0xab9a12713172122171 (by decide +kernel)
  have h := advance (base := 2747) (i := 246) hp h 0xab9abb9346e43ca88b3d53c96ea6f789089e38ba16a30937aa93cdab53f2 (by decide +kernel)
  have h := advance (base := 2747) (i := 247) hp h 0xab8ab9abba7ca733f20e07268106ea3bd4935ac65f8908944b3489a15a1b0bf539a87a8aa662161b55816c592b (by decide +kernel)
  have h := advance (base := 2747) (i := 248) hp h 0xab8ab9389726a126eaa565ac890a1d4af38ba16a15895162aa56f212bbb389eab5a30aa9 (by decide +kernel)
  have h := advance (base := 2747) (i := 249) hp h 0xab8ab9af495d2dd8836df246b16b7dba961b77076f4a1baa77662c5925f81296f012607709e3bfa8b7c54d64dbbb09e1980137bb1bb2bb3ab5a5d87b3b023c25d2f934c43aa96bb43b7173414122a877143d940a89e6f712b9251620d61ad4af48e5ac03f14c6607485ea20a5ed (by decide +kernel)
  have h := advance (base := 2747) (i := 250) hp h 0xab8ab9abb3d5a734459a74a20e06e471600bab587b4444932dcb357732455ac7ca6e03ca246050a4043a2f1a9635778326628656f6a57900625de7143d940e40a8e789e1586f70d892548e1ad5411e2654 (by decide +kernel)
  have h := advance (base := 2747) (i := 251) hp h 0xab8ab9abb2ea89ba0c4a26e46f29606e0a2c58c2456f724689e2f1a408f3a433ca27740a3d57913f553686d48c0d0 (by decide +kernel)
  have h := advance (base := 2747) (i := 252) hp h 0xab9abb4a26e42e09619607ca6e017358cb3524588d4fd3b8122246024a87bb6aa13f23cdbb77133578680d048c5365415397916472778f39799341b31d31e66f765a3722f38f93d2404a9a (by decide +kernel)
  have h := advance (base := 2747) (i := 253) hp h 0xab8ab9abbaf46e46f06f26f5129ba9b162e09619607ca6e0b7d303b353bf1734a24fd3b877677da8b12258c024a870e024649312671dbb6aa13f29203cdbb853562061e62f54126c50e64702d7906a527e27f56f264a2c2869e76f7a433f57e240a (by decide +kernel)
  have h := advance (base := 2747) (i := 254) hp h 0xab8af48bb2646df2e5446aa629c27eba95de5757900ff0621380504a5 (by decide +kernel)
  have h := advance (base := 2747) (i := 255) hp h 0xab97995752773d227a0fb6d32c6286a43ab347140aa477a82881012cb18976d (by decide +kernel)
  have h := advance (base := 2747) (i := 256) hp h 0xab8ab9abaaf4a0c6a7a124943d3a72895446aae303b7d77dbb52df983830bbb24629e9143052c6a403576d37f904b5830ac08b06d7c04874e55ea53a66054d20623567b6150164e901f (by decide +kernel)
  have h := advance (base := 2747) (i := 257) hp h 0xab8ab9abbaf4a12aa19833c23b79203f262fbba9e13589e78fa7419f33f54346264ad7905ac6a514f56fa83bbc3cd4408f460a79738508b6aaa2f04b5792b46d37b92d263d (by decide +kernel)
  have h := advance (base := 2747) (i := 258) hp h 0xab8ab9abba0b8d409062026e6a549356f8f23857976aa5792b2a2c (by decide +kernel)
  have h := advance (base := 2747) (i := 259) hp h 0xab8ab9af409062062261e3b79894938cebbd4443d5a73918a858bbab59fe62d4763689e926c3d8bbe29e3cd3ca5de575a96a4028656f6a57900626260508fa9034a59f01391017a840a3d9987 (by decide +kernel)
  have h := advance (base := 2747) (i := 260) hp h 0xab826435750b86802c0d000b1545ac (by decide +kernel)
  have h := advance (base := 2747) (i := 261) hp h 0xab8ab9af429e30579029c2f56a5bc07839e12667fe0ac14f5ac00b4ad04602c74149350c98369ca739fe (by decide +kernel)
  have h := advance (base := 2747) (i := 262) hp h 0xab8ab9af453862c63038c48748c48e29c27824679162524fbc1a0c7238f414d14f1543854b50ac0d05b8ac4a2e2b22609dda0e16f0d80d387b873a737f986d264434786440365a2f330 (by decide +kernel)
  have h := advance (base := 2747) (i := 263) hp h 0xab8ab9af479053662502c384aa127e48c00b8eb2645aca8b78614d1544b51380d04a58685925953572ea305a0c5b8431a0e16f0d387336586d330a2f434440 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section264 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 264, Sat v (unpack (saved i))) :
    ∀ i < 288, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 264) hp h 0xab8ab9af4a12aa17963c2a567ca9202a21ab50f1e03f2bc37918d68d45fe6a43cd4955750ff1384a55923053099a23579343728680d048c5415391b365a1e665671d365aaca96a9d90b07c055 (by decide +kernel)
  have h := advance (base := 2747) (i := 265) hp h 0xab8ab9abbaf4a567969639606e03bbbc4444a73359712357ab54a559258f5953053072fc8d4a0e6ac3b5791422a6353645887248c0d110192532d (by decide +kernel)
  have h := advance (base := 2747) (i := 266) hp h 0xab8ab9af47238d414f7267913b753648748e0ac0d87fc5b841a442a0e16f (by decide +kernel)
  have h := advance (base := 2747) (i := 267) hp h 0xab8ab979161a53602c62578348700b2865ac26614f7fe0ac (by decide +kernel)
  have h := advance (base := 2747) (i := 268) hp h 0xab8ab948748e7c96a54950ac0d69602785751017fc3d940a8e496b925 (by decide +kernel)
  have h := advance (base := 2747) (i := 269) hp h 0xab8ab9af44443d59188833b779675850f963a854b54769e93d8a73ab59fe87bbc63cd3caa96a4093423cbc75fe6a44955750fcbc85415396541b31e29f09034580f307a3df4ad8e75ac1581414a7054716 (by decide +kernel)
  have h := advance (base := 2747) (i := 270) hp h 0xab8ab9abbaf4303b16b7d77d776ba9baabb52df9639629619608847ca6e02e39653bb3b8a879893c2bb93bfa8b992bbfbc2bc59e1bc99837418fa4ad5ac14f9e73589f34223e0a0e7f90ac4875365397918d45fe3cd07a04367b2351b39349373c996b8e440a3f5 (by decide +kernel)
  have h := advance (base := 2747) (i := 271) hp h 0xab8ab95365347917768d48dc8909a23caa6ebaabcaa7c9e63d59606ea6df5924a1 (by decide +kernel)
  have h := advance (base := 2747) (i := 272) hp h 0xab8ab98d42786a47908dc9a23ca495626baa5758faa7ca4b3d59606af88379c61b62f77324b (by decide +kernel)
  have h := advance (base := 2747) (i := 273) hp h 0x9a29143ca30e3d59e6a7c8986b8684575493 (by decide +kernel)
  have h := advance (base := 2747) (i := 274) hp h 0xab8ab9af4bcbbcc79127a8da8d862da7630c7a1bcd72395d80cb3514f5ad7ca6609a0541a906549e660a08bace2952c963b5512131b91e48c50e649304b6d8 (by decide +kernel)
  have h := advance (base := 2747) (i := 275) hp h 0xab8ab972395d8d414f8847910ac61a800783268629295 (by decide +kernel)
  have h := advance (base := 2747) (i := 276) hp h 0xab8ab9bce48548948765f81081230ca76bcf9a23ca6463d51cd44c7fb (by decide +kernel)
  have h := advance (base := 2747) (i := 277) hp h 0xab927a6a58d84943d55769e66b5a7c7a4 (by decide +kernel)
  have h := advance (base := 2747) (i := 278) hp h 0xab8ab9af4a129e6bca30ca7ca904759679a0a747c97fb5421cd646 (by decide +kernel)
  have h := advance (base := 2747) (i := 279) hp h 0xab8ab9af462cbcaa6147daadaa5a94a68a15a8e9e29b2bd0484bd18dcbd23d59607c95426467d489068724b49257879b6b0 (by decide +kernel)
  have h := advance (base := 2747) (i := 280) hp h 0xab8ab98d89607902dd88353761b48677364888f7d5 (by decide +kernel)
  have h := advance (base := 2747) (i := 281) hp h 0xab8ab9af4bcaa6147daadaa5a94a68a159a29143caa8e9e29b2bd0bd3bd49173d562d9e650ea7c898773535509488883660967814 (by decide +kernel)
  have h := advance (base := 2747) (i := 282) hp h 0xab8ab9abaaf4bcaa6147daadaa5a94a68a15a8e9e29b2bd0bd572395d8d480c14f7285ad2e06e02796a51f5660a764ac4b0b354a02834944880f116857d9a0a909e659f13b8c519753509b7c210b5822c92872c2a446367b6105 (by decide +kernel)
  have h := advance (base := 2747) (i := 283) hp h 0xab8ab9abbaf49e58bb3597127c9a6c2fc2e09608846e077158f3003d51964a559954670664177d2ef70a68e3ca5688d44946a5 (by decide +kernel)
  have h := advance (base := 2747) (i := 284) hp h 0xab8ab9af43029a12dd9a2486303a3d8846e0a0d7238d42044a05035ad7916a51b65044b01a149453b15b16828561a0af26477d80756814168e5aa34e377 (by decide +kernel)
  have h := advance (base := 2747) (i := 285) hp h 0xab8ab9aba9408297c95412e0bd8b356467df1d2a283fb1b63ce53b8f561a6a7776ba7684 (by decide +kernel)
  have h := advance (base := 2747) (i := 286) hp h 0xab8ab9af46418839790a365f5eb5ecbd9a7ca90967974a28a3d7df9a1646 (by decide +kernel)
  have h := advance (base := 2747) (i := 287) hp h 0xab9af4a7ca904753038ac8989678dc72b27a6a55ad4944ac5760f16b58ed1aba3d9a124677362c535 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section288 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 288, Sat v (unpack (saved i))) :
    ∀ i < 312, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 288) hp h 0xab8ab9af43849691fb8842049223fb80c1ab3ce91482c62c97953576e (by decide +kernel)
  have h := advance (base := 2747) (i := 289) hp h 0xab9af42e09628847ca6e0a764a0593bd744caa4bda5461e0bdb9b5bdc72b814a285ad5eb4ac4b073c1685ec17c2045c5a3d4b49a1120 (by decide +kernel)
  have h := advance (base := 2747) (i := 290) hp h 0xab8ab9aba2e09629608846e096ba764a0593a2fbdd48448848a66066180c9a23ca3cb1213d509844caa48149693c53fb85d3ce0cb13871982c97976e61e2682c27b4 (by decide +kernel)
  have h := advance (base := 2747) (i := 291) hp h 0xab8484486755a6e61b6446424b4bca77368724e89a8934927613fba765c33cea7ca4b2895709066a42f68e334c3939db995a9f980 (by decide +kernel)
  have h := advance (base := 2747) (i := 292) hp h 0xaf461d30325c68d289492570 (by decide +kernel)
  have h := advance (base := 2747) (i := 293) hp h 0xab8ab9af43037554b4bdf5426467df1d27d83fb761a763ce5c397ba7c8f2a4b940209b5883b6257916a4be077d76f8b42f634c (by decide +kernel)
  have h := advance (base := 2747) (i := 294) hp h 0xab830f30cbde95d2dd8832dc7c93ca3d5be1aa447544d (by decide +kernel)
  have h := advance (base := 2747) (i := 295) hp h 0xab8ab9aa447544d3d53597123ca2fc4a595d58f6e0 (by decide +kernel)
  have h := advance (base := 2747) (i := 296) hp h 0xab8ab9abbaf4a0b72395d8d480c5032e06e07916a55ff5ebb353022de9a16e4303979a3d4385ec50438560097443e20415b285a90a2e1382644a558f5957e1a0d2fc35994086c1080d049a48cb1b53668d61e77e19969f37734e (by decide +kernel)
  have h := advance (base := 2747) (i := 297) hp h 0xab868789a523563a2803549a00b1085ac154 (by decide +kernel)
  have h := advance (base := 2747) (i := 298) hp h 0xab9af47619223fba289b89149a24b63ce3847760416844935750ff1384a558c9798f527728579126453661e (by decide +kernel)
  have h := advance (base := 2747) (i := 299) hp h 0xab92e08846e09148439a2554be5773684493575be69696ba8dc7a179127a62d536 (by decide +kernel)
  have h := advance (base := 2747) (i := 300) hp h 0xab92e0884a6e9149a2bcaa7fbe748548c48761a62c0d06467747a77df6849224930ff579 (by decide +kernel)
  have h := advance (base := 2747) (i := 301) hp h 0x19276f2f634c8b4 (by decide +kernel)
  have h := advance (base := 2747) (i := 302) hp h 0xab8ab9a6e3ca9a2bca30fa743d5a7f44f94086ca4bbe88832dc6df4a15926f41296f73fb15d0d01083ce4ad74a48c49a5ac50397b8f282956f54d6a566001b7901f2be94e877762624e289 (by decide +kernel)
  have h := advance (base := 2747) (i := 303) hp h 0xab9af4bd630fbcaaad47da7fab6a61a94a68a8e9b2be2be3be4914bea9a2a7cbaa8dca2879127a89a7df6846464934875755366ba62d7a1 (by decide +kernel)
  have h := advance (base := 2747) (i := 304) hp h 0xab8ab9abbaf44029269bba0ca0b95d3be8d47239d543b2e09603e479127a14fb353d8a993028889a430377777d68e4936e45796aa79862d5364870ac7fb7104a5595 (by decide +kernel)
  have h := advance (base := 2747) (i := 305) hp h 0xab8ab9abaaf4a6e9d543c95d8d42e09639608847912796a5b353b7a722833022de9a1419aae303979385935beca2e43e43886e9e9aa4943678710a77a656d048c71b49a53656357363368d29951177e26a50b (by decide +kernel)
  have h := advance (base := 2747) (i := 306) hp h 0xab8ab9abbaf4a6e43c95d2e0960b353b72de9a199f888419979428385a99bed00353553b7b994343843ea2e9bb777 (by decide +kernel)
  have h := advance (base := 2747) (i := 307) hp h 0xab8ab9abaaf4a6e72380c8d495da0c7261f366027a6a52e088443b3b7201b359a42de99f979428385a99bed4944885765586ac29c7969d543c8609a14194f3bee61a77d68e5682649e963043892643ea2e (by decide +kernel)
  have h := advance (base := 2747) (i := 308) hp h 0xab8ab9abbaf49442cb29b2787969139242a18d995f3b89ab6e041f3007bc6d458449a4a05935996f3704bebbefa0b29e2c6a99a8c45a2cd2812a0a0e80d442660a324882b753b632 (by decide +kernel)
  have h := advance (base := 2747) (i := 309) hp h 0xab8ab9af491329e7593d878326626c9f9a729e39e2a8fa8e9f1bf07ba09b14f7257241492a13d02a04b40590645db273271a04a02a97 (by decide +kernel)
  have h := advance (base := 2747) (i := 310) hp h 0xab8ab9af4a723b743b7c9a689f9469aaea0c2df4141e669a26c788a44a97a6e4933a3ab3286a8898b20a00354e53565f6255eb791b8b (by decide +kernel)
  have h := advance (base := 2747) (i := 311) hp h 0xab8ab956a56456c8832df9607ca3d89195766b9bf16ac62c4f83d01a77a250f3c00196bb1ad6adbf29819e39e27ba8fe3eca8e2cb5703d26a4791625288a47ab7a04a4437c287271 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section312 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 312, Sat v (unpack (saved i))) :
    ∀ i < 336, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 312) hp h 0xab8ab9a113567ba3d6a743d830e75978909b40277614fbf372414968469e9a44b4a00059a97064a025db6a0 (by decide +kernel)
  have h := advance (base := 2747) (i := 313) hp h 0xab8ab9abb9e9783bf36846940e62dd9ec14f9619606e075a7257241491483b80df9a59a44b46a473f0597913a56252872cd2882cbbf4a72469aae9f9a9769aab35d9a880647c1 (by decide +kernel)
  have h := advance (base := 2747) (i := 314) hp h 0xab8ab9abbaf47103553579e4305a6b88b6845645684930e48838bd8bb8c05822df9639629609857b93b93b73d39178fa92989557657057dbeb6b5ba7a6eaa672b6cb427a90a895ad76c86c9217194ac1892358162680f115c1b3660287a41488a44aa853ba466373d12c43e226a71b (by decide +kernel)
  have h := advance (base := 2747) (i := 315) hp h 0xab8ab9af48bd35c2de2dd99fa992f33093528846e0a36a10725a0e4415ad307aa65b035f15b6951381085635a149a4a0 (by decide +kernel)
  have h := advance (base := 2747) (i := 316) hp h 0xab8a0ea97307aa635f (by decide +kernel)
  have h := advance (base := 2747) (i := 317) hp h 0xab8ab9af4785568bf6684690a9999f9a3a361947babf7aa4a96a9dbf89a435272436f5ad4ac15b0e8789 (by decide +kernel)
  have h := advance (base := 2747) (i := 318) hp h 0xab8ab98d527a5766ac (by decide +kernel)
  have h := advance (base := 2747) (i := 319) hp h 0xab957857691d27a9658de (by decide +kernel)
  have h := advance (base := 2747) (i := 320) hp h 0xab99a43d0a70845960a7ea723d84759e93efbfb6b90961ab7a25541e09af3ea54631ca9d646a817e3 (by decide +kernel)
  have h := advance (base := 2747) (i := 321) hp h 0xab8ab9af4bf5bf98bd692264aa456a5648839617cabf6a998c729c62cbfabfca97aa68c091a5766b91ab7a21e0a1c5e8ba7067049 (by decide +kernel)
  have h := advance (base := 2747) (i := 322) hp h 0x1381e05a154635f6412f2 (by decide +kernel)
  have h := advance (base := 2747) (i := 323) hp h 0xa02aa6bfe9e37f83ec0ac40e54a8e71eb1ff (by decide +kernel)
  have h := advance (base := 2747) (i := 324) hp h 0x475938a971061b487d23d23f5600d8 (by decide +kernel)
  have h := advance (base := 2747) (i := 325) hp h 0xab8ab97c9aa62df9619606e096591aa724a091d0fc9811ab0ff20954e65fbff (by decide +kernel)
  have h := advance (base := 2747) (i := 326) hp h 0xab8ab9abbbebab7c017ca5422dd6467db3e63ba421a8aa1b8947d41cda727f8 (by decide +kernel)
  have h := advance (base := 2747) (i := 327) hp h 0xab8ab97ca542beb95e2dd88364677352276f61b7db18d03698809791d79100a0ff5b215da49a4a8313ea3ec1f33d03d165fc00552a6240e2128e71d61b48a2939a34 (by decide +kernel)
  have h := advance (base := 2747) (i := 328) hp h 0xab8ab9bebc00aa6c0230fa72c037c96e09654a091d1ab0ff1e01385465a164135f2f2 (by decide +kernel)
  have h := advance (base := 2747) (i := 329) hp h 0xab8ab9abb8d4790beb9bba6e5378e28f661cc04a994699f9a57aae938a972c1106ab31041b31e620d23554855065f1f38108118129173b8a760fca880ac83980013b71755c0d186f8c098878376f3578832ea (by decide +kernel)
  have h := advance (base := 2747) (i := 330) hp h 0xab8ab9a60aa4ab33d860c72681096008a14b65f8837c948955054220d1b36cb93704a4920e30918b077034d2fa (by decide +kernel)
  have h := advance (base := 2747) (i := 331) hp h 0xab8ab98109607d46681f12dd7c9646554542 (by decide +kernel)
  have h := advance (base := 2747) (i := 332) hp h 0xab9a99a57469c06aab95aa191c489222855766ac073d886e9e92357f71d4546646 (by decide +kernel)
  have h := advance (base := 2747) (i := 333) hp h 0xab8ab995a482ab6aabb0e2457739bb1171c4939a1953517e2283d18925c14b63ea91dbfd1ab4946a58e255766ac073d8a72a4da9d20940954e81e65f (by decide +kernel)
  have h := advance (base := 2747) (i := 334) hp h 0xab8ab9abaaf4776303beb4849b989cbef77da0bbfd49649849449f0950976a56a78d68d58e00a2c059a43d0a707577b64b4c08c09a60aa4a713d88b781096065f8837c95507705422112fa1de352651 (by decide +kernel)
  have h := advance (base := 2747) (i := 335) hp h 0xab8ab99607d42dd7c9646542 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section336 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 336, Sat v (unpack (saved i))) :
    ∀ i < 360, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 336) hp h 0xab8ab9abaaf4303beb77d776484bef8b0c0a402a2d9bb76438b31e3044b78903da3e4684aa6a99c0b3b73d8758929aa4a4d86e9e95bfa77a977418302357f774b54e1dc5466513522f776f8837ca64197d6632068f16a749457d5686cb1b36372c426a71b710 (by decide +kernel)
  have h := advance (base := 2747) (i := 337) hp h 0xab8ab9abaaf47d47db6487df5e47c9303beb641a7e3fb0676e0befab73d14a0a0b3c0427a901cf8077d11204b41cd7fba287611710585d1ba76a70498f84982f297d9382c11061041411895a6a9936b (by decide +kernel)
  have h := advance (base := 2747) (i := 338) hp h 0xab8af49b8922303beb62f7a47a21abbefa994841e0a0b9e23c03eaa8e3d0a0493837c65d1ed1eb5421b11b47c96c2097bfb498 (by decide +kernel)
  have h := advance (base := 2747) (i := 339) hp h 0xaf43db91a3c3576a906b79b5 (by decide +kernel)
  have h := advance (base := 2747) (i := 340) hp h 0xaf404a303bebaacbef6cbc0f4579ecaaa2661e2a8e2bc1b3634 (by decide +kernel)
  have h := advance (base := 2747) (i := 341) hp h 0xab9af49c4484beb30ca744fd9629618847caab761aa76774684c0d64654880331c9bbc0e969605a1c0849b27a2c104946a58e28de96d9b5a903c33db4579ecaaa1e29271ad (by decide +kernel)
  have h := advance (base := 2747) (i := 342) hp h 0xab9af4a72484beb963961c11a7ea93a775c53c675c3dd6050840429b242aad68c01e2aa622eab4673a6c (by decide +kernel)
  have h := advance (base := 2747) (i := 343) hp h 0xab8ab9af4aa3a7ea9347aa0b62d5dfa68a1342947048484443a9a3a429d7a998f48b38479a66255d65557747914ef8958dc7df9696467c94ec (by decide +kernel)
  have h := advance (base := 2747) (i := 344) hp h 0xab94984941046a59368e2405 (by decide +kernel)
  have h := advance (base := 2747) (i := 345) hp h 0xab8ab9af4484c0c30c303beb7762df9637ca6e0a74bef77d88b6844a098524659362c4fc1204b4c0d64654a5465488095aa69f196327c12a68a78aae9f9a9942713f26c9178fa830a901a754e7bd65fc131e61fd7f79e62c935a9f73e23d1c145706a4791625286287a41a46ab1 (by decide +kernel)
  have h := advance (base := 2747) (i := 346) hp h 0xab8ab99f946947138aa43a997418fa7585706a47916252862c626c7bd5d909b06414f0595ac1494b44ad (by decide +kernel)
  have h := advance (base := 2747) (i := 347) hp h 0xab8ab9abaaf46a73022dd99f6a43039608846e0a3627aa722858ed62d9e2a9061a26484d77d6b791fa1c7965755686901a87c72d46da28749ca44c0c4a09a4a0f7243531543770e85aa8ca71c (by decide +kernel)
  have h := advance (base := 2747) (i := 348) hp h 0xab802e0650184e508e (by decide +kernel)
  have h := advance (base := 2747) (i := 349) hp h 0xab8ab9af4a699949e2428a36427909a9057184d6a46b779191f625a1c285264568690617c1762c5d750bc187c72d42a0a0f7243531543770e85aa8ca71c (by decide +kernel)
  have h := advance (base := 2747) (i := 350) hp h 0xab8ab92782a18d92cf27375b58456c6920e69e614f7436d25ac1494ad7ba4b40595db064 (by decide +kernel)
  have h := advance (base := 2747) (i := 351) hp h 0xab8ab9abbaf49e67f89e2a67a1146a6d2a852c944430e0993039b563abef193a0b04354a0ac14f7241492a062c9184f95756b749a7a2c0c4b43c075c3ea4765c5a8e3d0a7e3f9a64a446c22871b16252147915526a465f5701f38fc831 (by decide +kernel)
  have h := advance (base := 2747) (i := 352) hp h 0xab8ab9af4484a74a0c9629617ca6e099fa6e4a0427429a93437ab7a10a90309c16a72bfb6b76b209466e6c2c19a8eaaaa0436375b7855a1c1a62c0fa4f87a21a750f4b475c7ba05c1b101905923a4f41ed54ac1b65371286c0754d34c45e8 (by decide +kernel)
  have h := advance (base := 2747) (i := 353) hp h 0xab8ab9af42df9606e02e3c0c303beb4844a0a74bef985a0b77dc1599f4279a3429a93932ab7a909b54378b73089c4c1c4984940971036a51b28d59a49382c11061b41048d730a3775aa13f1419f9a728070af5461e09e2a8ea0437c1eb54a (by decide +kernel)
  have h := advance (base := 2747) (i := 354) hp h 0xab8ab93ea2df5033d095d5ac9383c0106a8eaaaa6498a2145b255216065f83b1f3 (by decide +kernel)
  have h := advance (base := 2747) (i := 355) hp h 0xab8abba99ab73e6a1c74d3baa89c1ea498412091f854e65f (by decide +kernel)
  have h := advance (base := 2747) (i := 356) hp h 0xa571621049362c1ab1939 (by decide +kernel)
  have h := advance (base := 2747) (i := 357) hp h 0xab8ab9abbaf4776484303bebbefc1d95e2dd8837c968452276f77054256403664649800a7db1d25ad502c0c9995b67dfa7e3fbab73d1c203e63baa89a198923f97d4a728a31d8c1f (by decide +kernel)
  have h := advance (base := 2747) (i := 358) hp h 0xab8ab9a72a987268108d8a1214965f1f22786a444519262c5754955344b45525bb75a79d6b238fa19a89a33a626c02121af (by decide +kernel)
  have h := advance (base := 2747) (i := 359) hp h 0xab8ab9abbaf4484c2130361a61d18f25c68d8841d27db49295e2dd2dc6df91d3e63e45783ba96ac22a11a9da496ae2092895df54e57065f6a481e7914096250613d105197e4a32871312d409e7c7 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section360 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 360, Sat v (unpack (saved i))) :
    ∀ i < 384, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 360) hp h 0xab8ab9af4aac6b79b162f3ea303beb63a3d08ac8aa4c29dca90a8e261780aaaa642c961a5341934573b686c8845462940756df4d323867d1dd1af48c0a857b4a35720516a4061791 (by decide +kernel)
  have h := advance (base := 2747) (i := 361) hp h 0xab9af49b43f0a19beb6b279d3db3c3430a90ab7a9344e44c86e6c00751af2384d3 (by decide +kernel)
  have h := advance (base := 2747) (i := 362) hp h 0xab8ab9abbaf462cc21303beba1918f61a62361d3b97db88425c68d91d75c95e95f2dd2dc4925787a46b2c225df0fa4b4c233ea3d097c1a77ba4bd05cc24a978d2aa6c25aa12c926128734f6259df7913d26a43ec570a4a289 (by decide +kernel)
  have h := advance (base := 2747) (i := 363) hp h 0xab8ab9aa1a5da7d94ba522c929128c7ba93e6d18fb53a09b1b958583214f57154e72d6a465f8dd1ff3ec73540e (by decide +kernel)
  have h := advance (base := 2747) (i := 364) hp h 0xab8ab97ba9406e0a1109b9a79822dd12458d592 (by decide +kernel)
  have h := advance (base := 2747) (i := 365) hp h 0xab8ab9aba625c216a761a4948842dd6dfc27a97aaa2cf584c2863a10851312902c4fc025 (by decide +kernel)
  have h := advance (base := 2747) (i := 366) hp h 0xab8ab99b43f096679095d2dd6df810815a6e96e6a53c01ff494427a90aa6aae94b2cda721b95845137ba10802c1290254fc (by decide +kernel)
  have h := advance (base := 2747) (i := 367) hp h 0xab8ab9abbaf4a19303bebc214843b961a61d88468d8aa95e95f2dd7c96df49268454289a24b6469685781d2c22c262789162a02a17912798df27c2d48fb20954e65fc2ac29a8e90c9917c72f44fb4fc12909e (by decide +kernel)
  have h := advance (base := 2747) (i := 368) hp h 0xab8af4387281303c212a08d66a461d62c25c68d26118f49234f7db5709df2893d2a4a3ec (by decide +kernel)
  have h := advance (base := 2747) (i := 369) hp h 0xab8ab91b61086e05131292dd02c4fc025 (by decide +kernel)
  have h := advance (base := 2747) (i := 370) hp h 0xab8ab9abbaf4303bebc2161a4e862361d88468d95e2dd7c96df4926844ec89a24b8966463e61d23bac2ba89aa6ab7a62a708d2a7e421a8aa1b578c22a1130c3df96ec2c2cd2945845726a47912798fbc2d9437ba98409b4fb1244fc (by decide +kernel)
  have h := advance (base := 2747) (i := 371) hp h 0xab8ab9abb38a9823d59a66e04fb58d3ba2dd4fc4a3a8912409b7bd7c23d810b3d01359dc (by decide +kernel)
  have h := advance (base := 2747) (i := 372) hp h 0xab8ab97900618d80513d84a33d01359dc (by decide +kernel)
  have h := advance (base := 2747) (i := 373) hp h 0xab8ab9abba19a0149609a4846e095da6e7c26b210b29a57d6cbc307912786a462c57104779d28f5ad25f1499d79d634a70a4b49dc3d03d860c8105bb08a65f75a05355045c45d4aa20d4521b36372c4293a60a05467147a1b178 (by decide +kernel)
  have h := advance (base := 2747) (i := 374) hp h 0xab8ab97bd09a4846e04e82dd7c94ec6465e1193195c31a769f24598128da7d82699aa65f27838b55062ca2d20d2b11ad (by decide +kernel)
  have h := advance (base := 2747) (i := 375) hp h 0xab8ab9af48d56a4484303bebc21c2ebef61a62161daaea5788468d25c2dd49268457157004789a28f2895ad25f1499d79d634a70a4b4ab19dc9de11f3d03d13fba4d3d860c8105bb6ea08a65f04a0535506cb4a44aa20d1b36372c4293a60751a0516214713a178a1b4679f645d3609a98d0a16aa9 (by decide +kernel)
  have h := advance (base := 2747) (i := 376) hp h 0xab8ab9abbaf4484303bebbefc3379127927a6a58d98d86276254943b8576c2161a62161d8848ac95e2dd2dc6df978286c2ea9946990aaae9502c6a9063e5829401a355065f1f38cfc2f8ff3d84023d096aa971fdab3a88839c3209b1b714f9455ac7475b1 (by decide +kernel)
  have h := advance (base := 2747) (i := 377) hp h 0xab8ab96e04a153648c48e48995e2dd7c996a03c65f3c959218d12409109b7baa7267823651202c00b5ac1560d6878a94b38 (by decide +kernel)
  have h := advance (base := 2747) (i := 378) hp h 0xab8ab9af43d85366253b744c4023d0487a85aa0a97a442872c9a7487da0023f65b80826ec356df8847ca61a6412f235978326850c02c00b5ac14f0ac800 (by decide +kernel)
  have h := advance (base := 2747) (i := 379) hp h 0xab8af4a90303bebbefa0b4273c099f7db646 (by decide +kernel)
  have h := advance (base := 2747) (i := 380) hp h 0xab9af414d15416da6c9b59e64b5a1c96639f5c25ba7db75e8847ca2858eb646a8e541264309aaa48536361a785 (by decide +kernel)
  have h := advance (base := 2747) (i := 381) hp h 0xab8ab9af4a44a97c37812287a6ca7639f8ebc385ac4af00b74d02c841513a8e2cdaaa457 (by decide +kernel)
  have h := advance (base := 2747) (i := 382) hp h 0xab87245ac91600b5de02c50f (by decide +kernel)
  have h := advance (base := 2747) (i := 383) hp h 0xab9af41f4bebc3453662548748c002555c379b594086c66e63a0d04c21f6678a9916dc39c3a14d1544b5a1c5b97db9a4646 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section384 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 384, Sat v (unpack (saved i))) :
    ∀ i < 408, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 384) hp h 0xab8ab9af48967db6f00465736a4494303beb4a786fb1b5927918d8a7868d6952de99f3d335f2f2a36a8e3075af15b872a0e363309352334a103c477f25261e57b5366b648c2ae0d029986a86b42d42f442443a65 (by decide +kernel)
  have h := advance (base := 2747) (i := 385) hp h 0xab8ab9af4a72303beb6a48697ba86a7f8befa0b44567967d86b6d249a5738bb7124a55a7099c3c3c0a1c3ea3eca8e42f8e13d040e87295e88461a77678588b363309a10443a65a7e29986e2cb (by decide +kernel)
  have h := advance (base := 2747) (i := 386) hp h 0xab8ab9af414d14f7297287265ad303beb30cc34a7679127a6a54b509b3b7bef536625041a0b48748c48e8f70b5c370ac3865afc3b9b5a32a8567a5c21df808c3d8780d615c16ea415b9ab1c36a4686e3d13fb3e217f0d487647a470a42 (by decide +kernel)
  have h := advance (base := 2747) (i := 387) hp h 0xab8ab979127ac34c3e724c3a9165df62c (by decide +kernel)
  have h := advance (base := 2747) (i := 388) hp h 0xab8ab979127a8da8d8a76beb30cc3453662548965f1f3c3fa0ea44287c36835c3b7432c94ad7bd5ac09b14f (by decide +kernel)
  have h := advance (base := 2747) (i := 389) hp h 0xab8ab9af45415457ca2dd88324577376f5f807703f6605ea51b5ed51d38a982988a723d3a688958a9bebbef7eeaa68b0a901dc86c235 (by decide +kernel)
  have h := advance (base := 2747) (i := 390) hp h 0xab8ab9abbaf48842dd7c96df5426426440a46600b95ea51b14e5ed51d38a982984988a729a63d3a6830068564d8957737ebbeb18d61bbefaa686f791c345394277f155d4a14ad4b5a9067c5925ac5c076c2356f41511891b31561339362c18e259c9384053523fb2fa751 (by decide +kernel)
  have h := advance (base := 2747) (i := 391) hp h 0xab8ab9abbab714c14f7277265ad8d55fe2786a462c09b3b80477ba7bda723d88784699f94023d0ab38e29dca887331567499bf9270d613f1ad48e4a720a534780778566c41c428832ea3576541e29ec71790105407a (by decide +kernel)
  have h := advance (base := 2747) (i := 392) hp h 0xab8ab9abb93b4ad4699f95acab37273b8a8874935713f4a76541e29ec71790105407a (by decide +kernel)
  have h := advance (base := 2747) (i := 393) hp h 0x67e99490904407c (by decide +kernel)
  have h := advance (base := 2747) (i := 394) hp h 0xab8ab9af4a8ea814098e48d42782777275adbeb3c099fab73c71566f072c8f05928de7389b54aca904a53c31393db9ec (by decide +kernel)
  have h := advance (base := 2747) (i := 395) hp h 0xab8ab9af42e09629616e02e37b61b448714c8d45fe278277638647beba76441538a6e74a2c120b1b31d39bb8e27331562ea8f9c44a9983123dc45c46a04881aaa4573db3c3a909b58de72c91d1ab37c5621eb0b24a958c2f33636551e09e67118fc05407a (by decide +kernel)
  have h := advance (base := 2747) (i := 396) hp h 0xab8ab9af4648c4014c14d728303bebc348d44b5a76bef487c4374a5345391b420b2c11b3c472dd8837c96df51576f7704a10a403059266051d1226f26f05ea98a0aa5c23c05edaaa151984a8e67c750235991a99 (by decide +kernel)
  have h := advance (base := 2747) (i := 397) hp h 0xab8ab9abbaf45344845395415453007741b47ca7e9c412382dd8836dfa8783152264676f0364a17d69889849825923db51d3c351b66001c03f4f407755b5fa86c86e6f4a90a7eab7 (by decide +kernel)
  have h := advance (base := 2747) (i := 398) hp h 0xab8ab914c14f727726c438d52780acaacab3aaa62c9b14693ea45791bc37a7291d3d05df7427f8a449dc1ab209c4948c0d086c2c99823592612f25d664176f7ca883 (by decide +kernel)
  have h := advance (base := 2747) (i := 399) hp h 0xab8ab9af400248e48c487a698d479014c7265ad4c00ba0d0a6e86942793b2c6aae25fa905d686c8780d615c5af1568e24023d883598276f8837ca6412f23597fb (by decide +kernel)
  have h := advance (base := 2747) (i := 400) hp h 0xab8ab9af414c14d14f728726c40303bebc344b5a7630c8d4278277bef74a8f1c43c48c370ac9b55c28de72c1543c0151c4aa8e750c4b5345395417761b47ca20b883c41a99991770 (by decide +kernel)
  have h := advance (base := 2747) (i := 401) hp h 0xab8ab9abbaf453448453903e303beb5ad4af4ada667764b17b61b46600bebef7239dc43b1f121234a55499b3b6a649371b31fca2d22a0c8162a572ef2de1c97ca6df4a15926f01293c03e615da8e3baa49a89a72a196ea892 (by decide +kernel)
  have h := advance (base := 2747) (i := 402) hp h 0xab9ab384114c1f381074d162a9910174192783581e3d8730402 (by decide +kernel)
  have h := advance (base := 2747) (i := 403) hp h 0xab8ab9af4a979389dcc34c40303beb2786a4bef49534a575c4c5ac4b34af4ad0f8912c4d487489c3765f9b51f381072d8151f8c4e469a7291d8310ff15d (by decide +kernel)
  have h := advance (base := 2747) (i := 404) hp h 0xab8ab9af47db6f0c34c40c4fbeb8d5278a783d09a462c6465927a24874a54a127b53c0ab6df9099612e39659943dd8de9b5ab4a90aaa3c39513db1bd9ec1e2 (by decide +kernel)
  have h := advance (base := 2747) (i := 405) hp h 0xab8ab9af42e59629607ca6e09659698d68d52786a4277303beb3cf3d0495bef96f3d83ea575aa46c13fb9222a53d10ff5858f89397b76d597d64158c4874a51389e293bab18e885322155e67c2351b3936 (by decide +kernel)
  have h := advance (base := 2747) (i := 406) hp h 0xab8ab9af4aa4a132df4763fb9b83b795f9383d1303beb3d0939bef3c59322b87b7633c34c40c506a43ea495580aa2982a49745a7214c5ac4afc20 (by decide +kernel)
  have h := advance (base := 2747) (i := 407) hp h 0xab8ab9534484539beb8d68d58dc3cf7767b69a43d03eaab3c518836df76f4a15926f46fc6f58a23f4c523d86ea89289038f38ba34a2d93989c3d16f9409 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section408 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 408, Sat v (unpack (saved i))) :
    ∀ i < 432, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 408) hp h 0xab8ab9af4303bebc348d68d58d42786a42778dc3c0befab73d0495427a903ea575c5348748c48965f1f38108128193d8aa43fb3d13cf6c12a55856d581f2808359220ff0d0869a722c68f897d6417ca88386c98276f61d26125f9de9d6ab1 (by decide +kernel)
  have h := advance (base := 2747) (i := 409) hp h 0xab8ab948c489beb6a549565f2788dc5758108193d8a7e86ea4d0d00ff15491d5aca994ad741 (by decide +kernel)
  have h := advance (base := 2747) (i := 410) hp h 0xab89696df4a15926f4 (by decide +kernel)
  have h := advance (base := 2747) (i := 411) hp h 0xab8af495e2dd8836df3fb5238992283d04a1773303beb0c666d3ea59276fbef6ee8b0a772236683d876da4d15d74b2f734d352a9659ca9d133189 (by decide +kernel)
  have h := advance (base := 2747) (i := 412) hp h 0xab8ab9af4303bebc34befc50c4fc402786a42778dcc54aab95aa198d53d09a43ea8f1c56a7e482845c555345395545407762455227b61c42280c68929393d1c579606e03d89e9a4d13815d4a54ad58c97d5af73e15ca96a9d18976d (by decide +kernel)
  have h := advance (base := 2747) (i := 413) hp h 0x1380ff608aa1920 (by decide +kernel)
  have h := advance (base := 2747) (i := 414) hp h 0xab8ab94a14a50074a97626df71514417d4e4c599e97f89e37440ac4ad4875ac5367918e09653ec40e8e7158 (by decide +kernel)
  have h := advance (base := 2747) (i := 415) hp h 0xab8ab98bd35ca111382f33d89a83d64a5a475238999a53d2773beb5923ec785402a9f86a35f89c0d02f26fa48c386a4540b5364107918e7 (by decide +kernel)
  have h := advance (base := 2747) (i := 416) hp h 0xab8ab92df2e09619608847ca6e0a72c34a7ec58981b353da91a75a61a4b57745c452224589c24688ba7068449357588d0fcc5a59258c6f01291223c071192c6fac5b86e0d048c5365395417911b21e065535f2f23863a5a45a473d23eca9f40b4108e7 (by decide +kernel)
  have h := advance (base := 2747) (i := 417) hp h 0xab8ab986e9e9a13a4dbebc58c348841380d030caae95d95e2dc4a548ca7097c5925345396f076f7743c098852292c0361b220951d51b66001c54d2072384f4 (by decide +kernel)
  have h := advance (base := 2747) (i := 418) hp h 0xab8ab976f77488498489524595ea4aa703ec8b540e8311f365f48974214c5ac4b10be16721212d1dd7e4545648 (by decide +kernel)
  have h := advance (base := 2747) (i := 419) hp h 0xc346f0129c5830fa7230c12409b7bac5e53461d48c0d086a2cb2629df3d23ec (by decide +kernel)
  have h := advance (base := 2747) (i := 420) hp h 0xab8ab9abbc58c34a7ec5c95e95f8836dfa704a15921296f075c3e63ba421a8aa1b4b65be122c5dc5f711a727268105ac65f1f11f24b14895540be16753466821213c1927838488c48b56eba191dd7d7545648 (by decide +kernel)
  have h := advance (base := 2747) (i := 421) hp h 0xab8ab98ba71114f0e64937f80ac4875367912785755fec5a05407a (by decide +kernel)
  have h := advance (base := 2747) (i := 422) hp h 0xab8ab9af42de2dd99fa02aaeab7aa62df960884a36a7261a9817448fe4ad5acc6135c2f35b0a4715b9a58d679153662548c2850d026478535f307a0e44242d86a (by decide +kernel)
  have h := advance (base := 2747) (i := 423) hp h 0xab8ab9af448548c3022de2dd99faaeab7aa60d0961884a3615b75a61a97614a4b5a935b99b930735f7852646922854936257912788e05759650ff91d (by decide +kernel)
  have h := advance (base := 2747) (i := 424) hp h 0xab8ab9af4bebc58aaeab747ea62aa6a02a7ec34c602dd99f9619607ca76792c75aa724b5a9d5c42dec629e986ec635365395417911b21e06550ab35f4a5307a0e9dd44259c42d13071f36f2f3a479a58d6 (by decide +kernel)
  have h := advance (base := 2747) (i := 425) hp h 0xab8ab9af4303bebc649b9c58ab7a62aa6476a93aa38aea1361d3b7a85aa14303c33443db2fb961772883 (by decide +kernel)
  have h := advance (base := 2747) (i := 426) hp h 0xab8ab9af4a93a7eaa3476bebc6547e89aa134713b742aa8599faa177343061b3c38833db961 (by decide +kernel)
  have h := advance (base := 2747) (i := 427) hp h 0x6f25924a917d144 (by decide +kernel)
  have h := advance (base := 2747) (i := 428) hp h 0xab972da1cbebc65727896ab7aa677324591ac6609024662d9b94937a55756b6 (by decide +kernel)
  have h := advance (base := 2747) (i := 429) hp h 0xab8ab9444359a65485883a1c3e4b351389af2f22df9617ca3c04a59815415928fc6486267e07d079012ba706a527e3a5264a4761e3d27733de687b1b49a10810993e949a8f (by decide +kernel)
  have h := advance (base := 2747) (i := 430) hp h 0xab8ab9af4303bebc654852e09619608847ca6e0ab7957aaea02aa6541647c66a7275a91a1cc9b94b562d5547d25c4c67c6896584b0c61384a558c05059259099ec69aa13f07e412d11349e56368768d77324661e5de26406227e790 (by decide +kernel)
  have h := advance (base := 2747) (i := 431) hp h 0xab8ab9af46553556df9651e02e52181fb1d2bebc655545ea80ca990c63c013892c5004a56350240500104c10627906a527e264695b1b49a1089437fa (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section432 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 432, Sat v (unpack (saved i))) :
    ∀ i < 456, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 432) hp h 0xab8ab9abbaf499f4852e09608847ca6e0aa6aae541300647428a7284ba1c64d7f1c6b8c035f61e30718ea0e7247909dd4421546a577f42d68f93eb1b10849a (by decide +kernel)
  have h := advance (base := 2747) (i := 433) hp h 0xab8ab9abbaf4303bebc654852e09608847caaaeab7befaa6541300647a7264d7f1c66c6a99fa3692c6359b9c6c9658e08186a566054d03e1a22042851e026465561e35f76e3072f2a0e5af9dd44215b77f42d68f93eb1b10849a (by decide +kernel)
  have h := advance (base := 2747) (i := 434) hp h 0xab8ab96221971f55ea06d0eb4a9054 (by decide +kernel)
  have h := advance (base := 2747) (i := 435) hp h 0xab8ab9abaaf438472c7277262878eba7b3b742d480a84442a9da0e97c82d3a59b12a0661a47bebc65799aa63d29a53de2dc9f19498c07bf8ba53bc6d488 (by decide +kernel)
  have h := advance (base := 2747) (i := 436) hp h 0xab8ab9af42df963961960bebc65aaeab7aa6a0247ea72a7791aa9d98162dc6d8ba7118c0ad63dd3c6a939e93d77a58fe6267906a58349e37444ad5ac14f0e6493c6e56f271c6fa1c6b65759132a042da0e442 (by decide +kernel)
  have h := advance (base := 2747) (i := 437) hp h 0xab8ab98d86a44955756af (by decide +kernel)
  have h := advance (base := 2747) (i := 438) hp h 0xab8ab949a49749549380d65f80c1f12a03c01086a448955493d93e7912798d92810969b142aa8f5368fb1fe799bebc7009a090ab7aa62dd7c97bfa937739499432543de98440e3d26423329df54534f1dd (by decide +kernel)
  have h := advance (base := 2747) (i := 439) hp h 0xab8ab9abb539bebc70aa695e95f2dd2dc6dfa707734a124e8966875923e61293ba421a8aa1b2a07a0c7130ca7289197c2871a254d660c7256f56656d6a52618d279034f6269df9012893d23dea51a7ba4a (by decide +kernel)
  have h := advance (base := 2747) (i := 440) hp h 0xb1b1d21b66d194304b984082 (by decide +kernel)
  have h := advance (base := 2747) (i := 441) hp h 0xab8ab9af4303bebc65485a62ab7aaebefaa6957a0bc7060195f2dd8837c96df61b4a177359224b89689a62f3c0a7e92c687129635c7329462a7902796a58d98d8a728fb2cd63cc7449a49e1080a093e9431c1a8f9493de40e3d29df9846425456461dd1d634f332 (by decide +kernel)
  have h := advance (base := 2747) (i := 442) hp h 0xab8ab9abbaf45b995e7243873c180d14a7532e07ca14f6605410e64886478ba7dcbebc75a99a32a3615b10894335c3346898887d0 (by decide +kernel)
  have h := advance (base := 2747) (i := 443) hp h 0xab8ab9af4a97a7ec763d03d89431080c65542181f11b666009a03e5365ac7911548e0 (by decide +kernel)
  have h := advance (base := 2747) (i := 444) hp h 0xaf41081b62185540c6 (by decide +kernel)
  have h := advance (base := 2747) (i := 445) hp h 0xab8ab9af43e684ba1c9afaad53a0902798d83c38e1303bef8fba90a0b3c075c1714b5c7893d940a8e3ea982c779592db1c17434ad5ac14f0e68ba35993f42f443a101151705b93d0a449dc2f21dd76e5458846427c9 (by decide +kernel)
  have h := advance (base := 2747) (i := 446) hp h 0xab8ab9af4303bebc65c7548527a090befa9962da0b09a0a0c798968dd6897732dd99f7ca427a36541a909b57a381672d91f1f566014da8e19754d4b58ba2041b61e09403593075b938716ea32109334948363655 (by decide +kernel)
  have h := advance (base := 2747) (i := 447) hp h 0xab8ab9af465f303bebc65a991f4810bef917a0b2194ef55548854d2063a3a41a44ab19a43d0916a463d83d19436d53fb0fb89a575773493090 (by decide +kernel)
  have h := advance (base := 2747) (i := 448) hp h 0xab8ab9af43d0916a7065f27927a8d8a723d33ea3d8a94489a689509436d58ff8be4274710fb741a908515756b54ad9409218e549c5ac98281681b1fc10f1548e115c1383fb5af4a540597d58c9d66e01dc7c9545642 (by decide +kernel)
  have h := advance (base := 2747) (i := 449) hp h 0xab8ab9abaaf449549349a303bebc65c756a4090bef4852798d8a0b49e49c09cc7a6d0a72758847a689504694b54271bca902199405544f00c40e610f16e0c85b9c7b660661828c7ca44a979dcab334a1dc5458518e581b4023d88ff8be9823596422f27c976e884 (by decide +kernel)
  have h := advance (base := 2747) (i := 450) hp h 0xab8ab9af4a136d5943a723d30fb3b79a604b583a686db57508508b41427860b2796a59168ff0468305ac06d14f5ea1f52ca2d6471a888397bd09b604beb9f994543b988a0c08229e60126c8846205631970e40e5 (by decide +kernel)
  have h := advance (base := 2747) (i := 451) hp h 0xab8ab904b58338c9459a98379880826018845636850e424a0e5c656201971f55ea06d (by decide +kernel)
  have h := advance (base := 2747) (i := 452) hp h 0xab8ab92796a58d863b34039c90449456fa724852868ed8f7aae26ca90a0e620940c7f6d77bf1b79ec1dc2665456477e0b1b688693773359307 (by decide +kernel)
  have h := advance (base := 2747) (i := 453) hp h 0xab8ab9af43b7917a7230cc75303bebc65c7d62da689504699f9a57bef414587c7e3d84023d07a6a44a979dc3a3ab334aa88c8027879057550e5de6286261016be06228f1629bf25f4af5665ac68814c7499019ec1394a50506e02dd883773509 (by decide +kernel)
  have h := advance (base := 2747) (i := 454) hp h 0xab8ab9abb7268d8c75bebc65c7d5ac2784af575c719602dd88361b77389624b62f79c38ba2d7a6101162a573e63baa89a1979e (by decide +kernel)
  have h := advance (base := 2747) (i := 455) hp h 0x6d1c82c81 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section456 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 456, Sat v (unpack (saved i))) :
    ∀ i < 480, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 456) hp h 0xab8ab9af46bc1016be57aa49a7f3b7917a690481624146b350f6a84afa760955ac14c74a28c7453d83d0a979dcab32619bfa885667496889019ec1394a50506e02dd88377361b (by decide +kernel)
  have h := advance (base := 2747) (i := 457) hp h 0xab8ab993b9a62c64976263d3917469a578fa62d50e5de7a10626bac847a64023d8985a4d2df3fb2dd88340561b9d677325f685566 (by decide +kernel)
  have h := advance (base := 2747) (i := 458) hp h 0x3e47a662f91d (by decide +kernel)
  have h := advance (base := 2747) (i := 459) hp h 0xab8ab9bebc65c867db31e9bb81b7a618f61b88396196d9653dd927816aaa9b5ab4 (by decide +kernel)
  have h := advance (base := 2747) (i := 460) hp h 0xab8ab9af49b5303bebc75c37a90bef3c34273db341a4e9ec2f51396424a57c90506e0 (by decide +kernel)
  have h := advance (base := 2747) (i := 461) hp h 0xab8bebc65c82c7dc75575628a99626909c8710163179a5de6b1062c887a36b63eaa499942892e324e2dd88377361b (by decide +kernel)
  have h := advance (base := 2747) (i := 462) hp h 0xab8ab975090ca5ba4993da1117307b15d1084b55ff4ad49a05b2785ac04c75e5036dd0293937339279bf31dbebc65a996317c450e02f (by decide +kernel)
  have h := advance (base := 2747) (i := 463) hp h 0x83215d76c15e0604bc (by decide +kernel)
  have h := advance (base := 2747) (i := 464) hp h 0xab8ab9af451c303bebc65c82c7dc7562862662a80cbefa9963130c57590979a5de1016b14c00624ccc887a30ff6b63c084b427a90072c8aa8eaaaa649033b629426156668551dc8b9812df2dd88377361b (by decide +kernel)
  have h := advance (base := 2747) (i := 465) hp h 0xab8ab9a11bebc65c7551b53730cc894023d081ba979dc938c8c7a62b162d26124889c63819154564a18f61b88396196d91b927aaa (by decide +kernel)
  have h := advance (base := 2747) (i := 466) hp h 0xab8ab98d42786a4790c7dc75bebc65a6e09357566080d1f1c82c8dc85c81 (by decide +kernel)
  have h := advance (base := 2747) (i := 467) hp h 0xab9af4303bebc65c75c8ec7dbef27a6a58db8d857562d56f5733d3a729a67987a1c816ba2c62863a3a41978a44ab19a43d0a462dc3d83d18843e23fb563aa4685a6577329961e26a71b0ff1389e9 (by decide +kernel)
  have h := advance (base := 2747) (i := 468) hp h 0xab8ab9af4303bebc65c8ec7dbef27a8d8a0ba729509f9587c8f29e26c2c6620c7ec81a0e95e80d8841f556319768d69377f35c352 (by decide +kernel)
  have h := advance (base := 2747) (i := 469) hp h 0xab8ab977f19977c69b33f36b428a0b09135369f356782699367a1b31a68564777318f30779891536fa9da96377aa435c (by decide +kernel)
  have h := advance (base := 2747) (i := 470) hp h 0xab8ab995e38780da369c74962e0884a3266048556354d68568d204a0f60b57b2b725233408b04b6d11b663c2cfc9161e2642669e29f0a8e (by decide +kernel)
  have h := advance (base := 2747) (i := 471) hp h 0x61e622273a04a8e9e2264 (by decide +kernel)
  have h := advance (base := 2747) (i := 472) hp h 0x9e68ba7110e6832c6e (by decide +kernel)
  have h := advance (base := 2747) (i := 473) hp h 0xab8ab95686956a456f35f7918d98f72f29a9a0e58c6853076e07737c918d (by decide +kernel)
  have h := advance (base := 2747) (i := 474) hp h 0xab8ab9af4aaa959a04c90c8ec7dc65c75a6c2796a58da04656f8fba765ac8f745714fa0e39f8eb2cf63c58b273c930ecc947824a9c95563884601b1b1d21b6c8394098208204b (by decide +kernel)
  have h := advance (base := 2747) (i := 475) hp h 0xab8ab9abbaf429b6aa913278c90c7d303bebc65c756a58daa9904656fbefa76a365aca0b42728514da904b59b529e27cc92916a44a972872d490e5c24415b4a102a1c96a8e75075e9e26dd99183ea1c15413871926861e04c08306f5ea1fb1990e7563884601 (by decide +kernel)
  have h := advance (base := 2747) (i := 476) hp h 0xab9abbaf46856956976aaaad3037739f2277bef68d99f3079a427a50a42735fa44a9750fa904572879b5aaa2d47a3a8e0fd6dd (by decide +kernel)
  have h := advance (base := 2747) (i := 477) hp h 0x2878f79dc1dd2d41be514 (by decide +kernel)
  have h := advance (base := 2747) (i := 478) hp h 0xab8ab9af449256356656f0206a4303bebc65a994858845098ac27a2dd7c92dca9062d7730319b58965157a33e464796a5458e50fd6dec99a443d03eaa9d4093d197e (by decide +kernel)
  have h := advance (base := 2747) (i := 479) hp h 0xab8ab9aaac6562d61b535ab48839b57a39fb3ea6b6965816660488c97c7d575 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section480 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 480, Sat v (unpack (saved i))) :
    ∀ i < 504, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 480) hp h 0xab8ab9abaabba44bebc656aa27a6a58d98d80ef3d09a462d576890a723ddb3577356f53561e386a325de5d96c18c71ae31c9bb7a66be3ccc9b409a433d128682e26666171754f210a5c9b57a36b6a1c3ea1549e2138 (by decide +kernel)
  have h := advance (base := 2747) (i := 481) hp h 0xc6561ec98 (by decide +kernel)
  have h := advance (base := 2747) (i := 482) hp h 0xab9af4303c65bebbefc97c90a11a99c8e27a6a58da8d962d50ec7d56f5750ef4f9c75a7679830c0fbc9a685c9dc83c9c3a32872862682669ec3db3c3a909b57a36b6a1c1542c99e6138719 (by decide +kernel)
  have h := advance (base := 2747) (i := 483) hp h 0xab8ab9aba6a76a449427a576 (by decide +kernel)
  have h := advance (base := 2747) (i := 484) hp h 0xab8ab97732dd88418e (by decide +kernel)
  have h := advance (base := 2747) (i := 485) hp h 0xab8ab99b52df9616e0c9ec65beb4697235ac72dbd4965a723c03ea981857a8e3d00cb864a9715d0ceaaaa045b21579036267906a528149411c1418cb0e856e56c8d127137a (by decide +kernel)
  have h := advance (base := 2747) (i := 486) hp h 0xab8ab9abbaf45766b36aac9ec65494492a7662d6a550e79002d62862653700a90948d48a4865ad64814b7d7098685ca061b8832df2e398e99428c5b3ca1a9087a2bd0d97b01573c796f40d (by decide +kernel)
  have h := advance (base := 2747) (i := 487) hp h 0xab8ab9af4c37a90aa0ab487aaad303c9ec6527a648707a1223b7904a37d379a53759318f63148d61b0d788312a9619bb91b81baaa96d927 (by decide +kernel)
  have h := advance (base := 2747) (i := 488) hp h 0xab8ab962f62d27a8d46a427b09390966080d18f61b8839619652e591b91a3c0beb2e3aa69943eaa8e3d0aaaa97 (by decide +kernel)
  have h := advance (base := 2747) (i := 489) hp h 0xab8ab9abb6aaaadc9ec65ca227a6a4790093537660486648ca39b5816ca479c50e38b961a2d8837a67e050957aca0492688 (by decide +kernel)
  have h := advance (base := 2747) (i := 490) hp h 0xab82dd88377356461b686c65 (by decide +kernel)
  have h := advance (base := 2747) (i := 491) hp h 0xab9abaaf4896c9ec65ca6961bd4a729659b58161f31f566020148855853553b77319799f3078baa363599401b62040b74ac5ad72d (by decide +kernel)
  have h := advance (base := 2747) (i := 492) hp h 0xab96601fb48853b1b69403598ba1f5197 (by decide +kernel)
  have h := advance (base := 2747) (i := 493) hp h 0xab8ab948a48884d0ce66017c14180c1f11278cb554beb69a66d9f93c08570cb0e8 (by decide +kernel)
  have h := advance (base := 2747) (i := 494) hp h 0xab8ab9af46826834a03849720df6a45ff0907739a4307a9786436b5a69986a9ca9555ca865f1f10405504ef07683e01d90c013a8e4d9a0478e (by decide +kernel)
  have h := advance (base := 2747) (i := 495) hp h 0xab8ab9af4303c9ec65bebca59626e0bef496a764a0a0bca75683c03e478285753548a4880cb66013881b5a18c026645727f6a45719092e39943eaa8e3d0aaaa97 (by decide +kernel)
  have h := advance (base := 2747) (i := 496) hp h 0xab8ab9af42df961303c9ec65bebca5bd4bef496a72a0bca756c9813c0cab56e9e23eaa8e3d0a44a97864a0478e53548a0ce9e68fc6265707908d137a2712812871570f15ad4ac (by decide +kernel)
  have h := advance (base := 2747) (i := 497) hp h 0xa9d8ca4093d136b2f282e (by decide +kernel)
  have h := advance (base := 2747) (i := 498) hp h 0xab8ab9abaabbaf448a4864884849af84ba1c3e6a11661303ca521b3843ba6ae2ed972a896448577c90cb8846e04a0caa2478ba1385a1cad3eaa8e3d0a44a972f2aaa35f457 (by decide +kernel)
  have h := advance (base := 2747) (i := 499) hp h 0xab8ab92e09618846e084bc9ec65bd44a0a72593cac682a1c3e46f621bcaa2472495f989f8ba076cae04053b65f1fb1b694093d3593ea2f23d0a44 (by decide +kernel)
  have h := advance (base := 2747) (i := 500) hp h 0xab8ab9542c9ec65b5853753f9407901c12791dd0a84a358d9828fb (by decide +kernel)
  have h := advance (base := 2747) (i := 501) hp h 0xab8ab946a6e0c9ec6595d8833c061ba8e7733ea3d0864a979dcaaaa649592dbcb048a4860ce64864251598a03100a5b21603ad906390279a357907e562a256296 (by decide +kernel)
  have h := advance (base := 2747) (i := 502) hp h 0xab8ab9abbaf4a67a11303c9ec65ca56ae49662dca77a13e63baa89338caf2dd7c96dfca624ecb1a4993d2896267905ff2498ca803b5848600164d4c606b07b90c991644 (by decide +kernel)
  have h := advance (base := 2747) (i := 503) hp h 0xab8ab9abbc9ec65ca5496ca7cb2a72bd48d8961790ca65378914866487d7a19a893e63ba (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section504 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 504, Sat v (unpack (saved i))) :
    ∀ i < 528, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 504) hp h 0xab8ab9af4303c9ec65bebbefa0bca5496cb3a90ab487aaa04273c370723ba1299f4a3c376487d35931210983c0896ca677396296153561ea763db48848d9ec4576600d7266aaa12a2bc9bb7b081b3c796d409 (by decide +kernel)
  have h := advance (base := 2747) (i := 505) hp h 0xab8ab9abbaf4aad303c9ec65befa0bcb495e80d7242e06e01f46608105ad4a0488093a724ac59353d53b5355554947c46662182198421b61b7a3693d15ba8e9486e7888387a3214f5881990e76890e68ba1385a1363334 (by decide +kernel)
  have h := advance (base := 2747) (i := 506) hp h 0xab8ab9abbaf430230799f2ddcb5303c9ec65beb2e09618846e0a99aaf469bef53553b5373003b84a04277b9790599a9027970a9403593049bb9a4a97a45ab33a3a882069040b74ac5ad7301fd65f54e01d8370359ec784526 (by decide +kernel)
  have h := advance (base := 2747) (i := 507) hp h 0xab9af42f29a735930b8ba303c65a72bef950aae3a397d8640ce48a53d1bc2060b74ac5ad7304023d88be (by decide +kernel)
  have h := advance (base := 2747) (i := 508) hp h 0xab8ab9af42e08846e0523241774a6876e0354a08d842701d593a9065f940aaf77199b1fd396a328a112ccb7a453d03d89433fb3d1a46ab1a41206663 (by decide +kernel)
  have h := advance (base := 2747) (i := 509) hp h 0xab8ab93886a85036a48dd8ff3d84023d0730a978e59bfab34699b1cb5 (by decide +kernel)
  have h := advance (base := 2747) (i := 510) hp h 0xab8ab9af4cb5c9ec65beba68a9953753b5357907b927927a8d83b784785455555853d303bef427a909509401bca0b2194ef666cb677324789acb82dc7c96df9784ec2066460b74ac5ad5021d4cb998258d4a30a81dc9d634aab19dc9de3d03d13d83fb943 (by decide +kernel)
  have h := advance (base := 2747) (i := 511) hp h 0xab8ab9af438a8fa9a63d351c5e43b77da854c65beb558626aae7908e183049103300d5d118915c0cd4ac8618625adab12308663d13fbaa49432c627f81b8824074128e91590de (by decide +kernel)
  have h := advance (base := 2747) (i := 512) hp h 0xab8ab9a13c9ec65beb5e451ca99aae46980c1f1758847cbaa6e55466bcbba4d9852df2dd8837c951561b03177300a5ad1494b40585d11890cd3aa4718633cc89f7e08614053e2a5547a470862 (by decide +kernel)
  have h := advance (base := 2747) (i := 513) hp h 0xab8ab92786a4790a1617516262c50e09362a02d66000a80d5ad5b61491501554b45c35bb0587dcbeb3a7a72189aae4695d13d83d0a97ab3628293911398a357e5256ca061b8832df98b15f5b1 (by decide +kernel)
  have h := advance (base := 2747) (i := 514) hp h 0xab8ab93889bb51c81b5ea5edcbd2796a58dd27f90449431d837aa6945cb5109a995822c6 (by decide +kernel)
  have h := advance (base := 2747) (i := 515) hp h 0xab8ab9abaabbaf43b7cb5c9ec65beba68a57a99a784694149a630091762d7a1cba48a48600148848f64864d4c66606617eb80d51bbef828427a909218168540c99296334c19f941ba8968080ccbc3d844c4023cd3d07e081b82da97ab3a888630cdcbe8fa9826266427907c96a588449427f26c2c65d976e2f256a0e68c235f945109582 (by decide +kernel)
  have h := advance (base := 2747) (i := 516) hp h 0xab8ab9c9ec65bebcb5a57cbf7268d85ac6a479053762b48648b912648469bd438b961a16a2d2dd8837e061b7738916887d7492a19571aab3aeab3390871a350d27e51622565b6293 (by decide +kernel)
  have h := advance (base := 2747) (i := 517) hp h 0xab8ab9abb685248891cc0c9ebeb247aa63da7e08881cb6468a02547e440e3de8c37fd54648a48866080d5eaa705ed7f4837261a510e240b4a341059686512c0ce (by decide +kernel)
  have h := advance (base := 2747) (i := 518) hp h 0xab8ab902dcc0c9ec65beb00a62662a537aa6ab7a625ad90129448a4867255b2648cc1ca061b883963961a772df99098c1613de0cf3d2867 (by decide +kernel)
  have h := advance (base := 2747) (i := 519) hp h 0xab8ab9388cc0c9ec65beb62a537ab7a62aae294486648ca450e02d00a5ad14b0a9cc22e07d788338f61ba337e4314269787319a1ba8a4217f426177a33a2fb244 (by decide +kernel)
  have h := advance (base := 2747) (i := 520) hp h 0xab8ab9af42786a4790cc0c9ec65beb093626537aa666090148a80da70cc32898fcaa124eca061b88396191a3db62d3c350e85b02d0cb00a15d5b2 (by decide +kernel)
  have h := advance (base := 2747) (i := 521) hp h 0xab8ab9aba53561e6a58d948848648a8c049466066109280d81b56ca7082d8e62712812870f14ac5ad73515740e0ce3de8659f140b410 (by decide +kernel)
  have h := advance (base := 2747) (i := 522) hp h 0xcb0c91388ba0e6 (by decide +kernel)
  have h := advance (base := 2747) (i := 523) hp h 0xab8ab9af4686a0e883a99aa6ab7a02957cc49613dacc56897739c230735f99f8575a1cc648a55553f1c121a4ef6679a5a473a52070b74ac5ad7351ff65f01d0400130764d9 (by decide +kernel)
  have h := advance (base := 2747) (i := 524) hp h 0xab854604065f1e01fb (by decide +kernel)
  have h := advance (base := 2747) (i := 525) hp h 0xab8ab9abaabbaf42e09618846e0cc4cc0c9ec65beb3b84a027a6a58d85ff494aa647eaaea02593a728483dacc5a9d78d76ea0e85556ccc75f907689688c6464fc247a1e3849728578bacc848a488661cc682d5002f235f (by decide +kernel)
  have h := advance (base := 2747) (i := 526) hp h 0xab8ab995f7c9cc4cc0c9ebeb2798db8d9aa6ab7a779082dd64664254298848a9053de3d28670cf16151503100a5b2 (by decide +kernel)
  have h := advance (base := 2747) (i := 527) hp h 0xab8ab9abbaf4cc4cc0c9ec65beb8db8da8d98d8aa6aae7d73b8a723db3da3003c3cca6e04a0599706a023bbcc9a7044241fcc59dd77f68d8aa42d93e4229f36968c37fd80d66048854653b6511b61db (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section528 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 528, Sat v (unpack (saved i))) :
    ∀ i < 552, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 528) hp h 0xab8ab9ccbcc48d98d8cc0c9ec65bebaa6ab7aae9a964748653b7bf1d21b67dba7295753f93ea7b9493de1c11d640e6fb5934a04a36e00a895f1dd3d29df34f332 (by decide +kernel)
  have h := advance (base := 2747) (i := 529) hp h 0xab8ab9abaaf4a3d825a6c4753fc661aa63e165fa565eb3a15ee20e1b79465f322f1b994cab0 (by decide +kernel)
  have h := advance (base := 2747) (i := 530) hp h 0xab8ab9abaabbaf4ccca8b9af6f16f33b851ba699723bea7da871f3660a3a662201488558ccd3c63dd3e0aac94bab21b9a6f9486761b7231206a40 (by decide +kernel)
  have h := advance (base := 2747) (i := 531) hp h 0xab9af4ccc3026f16f31251282dca7d1272e07ca647643cceaa6ab73db7bf3c3430a3aa9397215b3fc4ac3de5ad949150a8f74d996 (by decide +kernel)
  have h := advance (base := 2747) (i := 532) hp h 0xaf4ccc3db3da6ef6f13c36f6a907e33f33e73dd7bf948a8e4099723f6a3b (by decide +kernel)
  have h := advance (base := 2747) (i := 533) hp h 0xab8ab9abaccca9051b2e21f35eb6608112e06e02014884a05580565936731276f122e3f3a363dd15b4ac5ad15074d99420ea8e42a5eeaaa99aa93 (by decide +kernel)
  have h := advance (base := 2747) (i := 534) hp h 0xab8ab9af4ccc3026f1120128a9451b6602271d607112ccd09451b7cd1a6c974a5c6621642064ae73b5ad148 (by decide +kernel)
  have h := advance (base := 2747) (i := 535) hp h 0xab8ab9abbaf4ccc302427a6c3c33b8913a689b4ab44759fd3db3c194e9b8369a4e9459ec9ae3e23c41b73c73d122e1e785d3c63dd459aaa3bc2ba2a65e25df62c6337b02bc28b26690661e22d5f44cf4c85e41cb6467f03442f66427c988476e974284827206a43a4143baa88f7a46 (by decide +kernel)
  have h := advance (base := 2747) (i := 536) hp h 0xab8ab9af4ccc30253753b9af6e96f1128b0e5352dc79077588427a5f94d54dcccfaada76a6e5f5cd21b92d1cd3a903f39213dd07ecd11b79489453da6f67e33e7409a8e3f6972a3b (by decide +kernel)
  have h := advance (base := 2747) (i := 537) hp h 0xab8ab99c792c857a3625c1030cb28550a49848a0495356a4625791 (by decide +kernel)
  have h := advance (base := 2747) (i := 538) hp h 0xab9abaaf4ccc302913a699722dca3aa3b8ec9633f33f66a7c9f3dd3e24940f9ad65686c82662bc (by decide +kernel)
  have h := advance (base := 2747) (i := 539) hp h 0xab8ab9af4ccc3024946a456556879127a24526624629050e62762d (by decide +kernel)
  have h := advance (base := 2747) (i := 540) hp h 0xabaaf4ab4a76a36457a69aaa951a5acd76a704949b11012a7e34093c78f0 (by decide +kernel)
  have h := advance (base := 2747) (i := 541) hp h 0xab9abaaf4ccc2e09639629618847ca6e051654430b30d5e46436414a06530675936f11284c44cd4cfcd461a77424d68602acd5972cd6a6c3c33db7fecd8aa694fa56cd76a70498ee49b3c611040112a7e1 (by decide +kernel)
  have h := advance (base := 2747) (i := 542) hp h 0x40194f81c110155 (by decide +kernel)
  have h := advance (base := 2747) (i := 543) hp h 0xab9af45640e39c78113dd49ba6952403600a5adcdaaa6ab4aaa95140911081e155 (by decide +kernel)
  have h := advance (base := 2747) (i := 544) hp h 0xab8ab9af4ccc302aa6a6e9459cc1f31f48112dc6df4f0838ab4978427aaa20682b8429d84091b755425f81e53b28b2a496a62c5705765df7a76a410079113306159a051 (by decide +kernel)
  have h := advance (base := 2747) (i := 545) hp h 0xab8ab9af4ccc302a361f31f466081181295d2dc8836df842913a694886622ee9779759735553c73c6a6c3c30c13de3dd3e03dbcdb83a49268c4efcdcaad9f8401aac81cab296ca6f94885297a0c72068291401b79d44a653b25f05162c28b2a45df5700616a4791 (by decide +kernel)
  have h := advance (base := 2747) (i := 546) hp h 0xab8ab9af4ccc05158d0535174a12f570e49200134154470864e68c3c61dd2613e083b94b28c1b95704c26a4061791 (by decide +kernel)
  have h := advance (base := 2747) (i := 547) hp h 0xab8ab9abbaf4aad9f8a8b4866e01f35eb8118128eb82273895e3b806c4cb4aca70a875ad838cde4a64a30ae1407050e21e715581c3c94019d43c625f9d028b3fc5704046a49467911b762553b (by decide +kernel)
  have h := advance (base := 2747) (i := 548) hp h 0xaf4ab7aa63db3c39cc430a933fc84e3de0c583a1319884a358d (by decide +kernel)
  have h := advance (base := 2747) (i := 549) hp h 0x3417052f54a358d (by decide +kernel)
  have h := advance (base := 2747) (i := 550) hp h 0xab8ab94a370a9471f305168f1dc25f8394921b728b4c25700616a4791 (by decide +kernel)
  have h := advance (base := 2747) (i := 551) hp h 0xab8ab9af4ccc5641f31f45eb8118129af4863be555cdfa6ece0a90ab49fda764273c38ed8243699137383db06c4ac8389454575adaaa4cbce164e68cce20534a60ae1401e71551b781e53b3cc9276259d857a79125f4f86a428b4f7 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section552 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 552, Sat v (unpack (saved i))) :
    ∀ i < 576, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 552) hp h 0xab9af49cc6608113c38243db0b80e38ad3c6cdb3c78af (by decide +kernel)
  have h := advance (base := 2747) (i := 553) hp h 0x705707131709a8ba900c5ab784ea93 (by decide +kernel)
  have h := advance (base := 2747) (i := 554) hp h 0xab9af41f31f4660811486555ce34944984926a509327d097ce425c19076fce54a304e5ad15310392c9303413c32f53db838 (by decide +kernel)
  have h := advance (base := 2747) (i := 555) hp h 0x84137006e71c056 (by decide +kernel)
  have h := advance (base := 2747) (i := 556) hp h 0xab8ab9131a90aad5ea6e0817a168394a3921bef66088305158d70a0a49882f534192ca8c103aa8498a925643f63e283d2f7ce7a8eaaaa9735269065125c25f1db27d2a41aa7915df061 (by decide +kernel)
  have h := advance (base := 2747) (i := 557) hp h 0xab8ab9abaaf4ccc1f31f45eb51c6608118139af488815555544201cd98832e27c96df968966991030558cddce6a6ca7d3f384d3dd0c583915b4ac5ad14b673ce88ab9ce9c70e33f6a698228eb22e4923e206c04a6c82bc28b5706a479162553b1b79482ceab294e (by decide +kernel)
  have h := advance (base := 2747) (i := 558) hp h 0xab8ab9af4ccc30220aa69b0e1f3a6e22e1e72065ea65f1f29fa33f34036d82303d4898ab9d68eb5ad19214b0e3492837aa645c463457aaaa059ffa6d6740420795ff6a479057053728b6232bc2762bf (by decide +kernel)
  have h := advance (base := 2747) (i := 559) hp h 0xab8ab9af4ccca50913a6ba903dd9b338b60d8d9a3008a79004a53762c7a279d6c87ac6372c42b357a6b76aea24389 (by decide +kernel)
  have h := advance (base := 2747) (i := 560) hp h 0xab9ccc3dd45f30e3d84519e544f9a7a197d63d47dc (by decide +kernel)
  have h := advance (base := 2747) (i := 561) hp h 0xab8ab9af4ccc9dc913a6ba693d09b3cebab2a9ca11ceca169043ab91a75a279a555765bf7903e25373f662c7a26b7 (by decide +kernel)
  have h := advance (base := 2747) (i := 562) hp h 0xab8ab9af4ccc3028237ed8ab3429ce9cc9af9c766039d7381cb245753913a6aa691f24ac1c64b41925ad14b0a90e348649255054e3436599cf46a46dceaa4fceda70ab5a5daa1a7d20f9668dd61139279008a53704a62c6236ce7a28d21b434f6399df2c5476a296b957657a2482b59a7a31a11a9e (by decide +kernel)
  have h := advance (base := 2747) (i := 563) hp h 0xab8ab9af4ccc3027ac2bd52c91362c3c35396393db2c5961a177c95426467d6294a62a98401a117a79a82b32b52c0a319d2462455 (by decide +kernel)
  have h := advance (base := 2747) (i := 564) hp h 0xab8ab9af4753a696ce4843c34b4ab23dba3060d81108a65f55270e0534a652d34f9dfcef6346c91b4a6d2129ffa621434011825c6 (by decide +kernel)
  have h := advance (base := 2747) (i := 565) hp h 0xab9af4ccc302913a697ec62c1cb3c3ab23dba30a177d6cf01dd212a62a98401a117a79a82b32709ffa6d4539d245b455403462a31 (by decide +kernel)
  have h := advance (base := 2747) (i := 566) hp h 0xab8ab9af4ccc3029c71cb3c39133db52f8d9a177d603b7905371a562c61f4e879d01e60d08a04a6238d2cf13c63469d26746c99df7ac6392c522f212a62a98a119a86ae45557a4622b5a31 (by decide +kernel)
  have h := advance (base := 2747) (i := 567) hp h 0xab8ab9abbaf4ccca15748a4fa4e9029af9c714c9f8279913a6914b790ab2a5075b3dd9aa91b4b53c63007087ef8ad9d264d5990e34864a649253714057662c1007a27a76b94063fd (by decide +kernel)
  have h := advance (base := 2747) (i := 568) hp h 0xab8ab9af47ef8ad3c31923db72714b0a90e3486492552cf2 (by decide +kernel)
  have h := advance (base := 2747) (i := 569) hp h 0xab964e7e664a54232f48d33ba8aa1b1780da (by decide +kernel)
  have h := advance (base := 2747) (i := 570) hp h 0xab8ab9af4ccc30277c9c71cb3c3913a69ce93dbab265f1f27278d9a30cf414b790a6d0a90e3aa39ff486492a1353762c61f79d2706ae2b357a (by decide +kernel)
  have h := advance (base := 2747) (i := 571) hp h 0xab8ab9abaaf49c7ce9753a691c665f1f24b4ab295e7c9661a70cee3c3cf33db38b7275bca3014bcf4a6daa387ca133b7cf50a9486552cf61928a48b57e91dda87212a62 (by decide +kernel)
  have h := advance (base := 2747) (i := 572) hp h 0xab8ab9af4ccc302a873dbaa51cbaac7e97278d97d68a414b6a47909ac9a80e30a960eaa449248608a9d004a5745375536cf2982161b52c0634 (by decide +kernel)
  have h := advance (base := 2747) (i := 573) hp h 0xab8ab9abbaf49c79f8a98753a67a114b4cf8a15748a4f14c46f14b47b0a99d04863c65533e021660e5bd1de08a17570f1400534a6 (by decide +kernel)
  have h := advance (base := 2747) (i := 574) hp h 0xab8ab9abaaf4ce91c665f95e95f8837c9661cee3c3cf7ab7a66aaca71cf97ef64e7f63c65423e04848da61b79077c62b262298 (by decide +kernel)
  have h := advance (base := 2747) (i := 575) hp h 0xab9af47ef7eb64e54238c3c675348d3e04b40d75bd175 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section576 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 576, Sat v (unpack (saved i))) :
    ∀ i < 600, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 576) hp h 0xab8ab90a964714b9ac728 (by decide +kernel)
  have h := advance (base := 2747) (i := 577) hp h 0xab8ab9af4ccc302a66aaca71cfbcfc48655354e21620a1de1e770f0ae11f4a65930539ac08a60e (by decide +kernel)
  have h := advance (base := 2747) (i := 578) hp h 0xab8ab9af4ccc30248666054e5ea20a03d1dc1e75ad8b29d49d870c65914b1928f247d11f0e34920ae4a659305308a07960e5ff9ac6a4790a5257053728c61f26f (by decide +kernel)
  have h := advance (base := 2747) (i := 579) hp h 0xab8ab9cfe6500a99d414b73c5ad4ac (by decide +kernel)
  have h := advance (base := 2747) (i := 580) hp h 0xab8ab9abaaf4ccc3029afce99c73be1c665f1f2a6995e95f2dc8837c9661cee3c3cfa38c3dbaa68779f8cfdab2a6f97acff7ef51864e7f23c603154240100a48448d5ad61b0d777c15568f25f8e349228b6a4570 (by decide +kernel)
  have h := advance (base := 2747) (i := 581) hp h 0xab9af47ef7f03b73c63c77e651803100a5ad64e54264a48d0d7155a2d32c33aa89a190d91771805bc5c83dd409aaa (by decide +kernel)
  have h := advance (base := 2747) (i := 582) hp h 0xab8ab96500a914b7275ad3dd4acaaa73e9d8 (by decide +kernel)
  have h := advance (base := 2747) (i := 583) hp h 0xab8ab99d81f21dc20a1fca4ea2d3db8d9a16790a8853762c79d6ae7e98a41920e361f49226f57a2b1 (by decide +kernel)
  have h := advance (base := 2747) (i := 584) hp h 0xab8ab9a64aaaa664862143dd47d1de8118d93b68b71f27902121921a55371e929661f2708cb809475 (by decide +kernel)
  have h := advance (base := 2747) (i := 585) hp h 0x140155a2d180142 (by decide +kernel)
  have h := advance (base := 2747) (i := 586) hp h 0xab8ab9abaaf4ccc3029c79afce97539133be1c65ea65f1f24b495e95f7c9661d00aada6e828ceea6c3c3aa09fdab4a12a713b74759d03c687a36923bd01d0248655254e55303d5ad14b1ca99dd04d033cc8f45c87f38b070a0e3192492d0572011f4a659305308a07960f5ff9ae6a4790a5557053728d61f270 (by decide +kernel)
  have h := advance (base := 2747) (i := 587) hp h 0xa6444321470f1de (by decide +kernel)
  have h := advance (base := 2747) (i := 588) hp h 0xab8ab9abbccc71c9af2e58dd611a2139265895e6df27879008a1271307087eca8fa31d07a93a29a4d6f332817e5a95934a19a8486a11537a8462c7e77a27037022ae6b94263b994da1910eaab499a70a6204a57a6ce2122b51b41916392622c570f (by decide +kernel)
  have h := advance (base := 2747) (i := 589) hp h 0xab8ab9abbaf4ccc4a39afaa35930523be2e09a85c1a6e95e38960c8d8a1170aa21392a2908a278790a84a9e65017e7e7a314867025373b962ca197a22ae6b970342694d10e49904a57a2b5aaba70a626ce2121b41916392622c570f (by decide +kernel)
  have h := advance (base := 2747) (i := 590) hp h 0xab8ccc9af7ec2e58dd152a21a1f392a8b95e27879014ba8f42a0a9a31a93486a4da2953717e62c7a2d091311360530fe9df4aa147a05a70a622121dd8b568d49204a6ce57a2b52c51b4639 (by decide +kernel)
  have h := advance (base := 2747) (i := 591) hp h 0xab8ab9abbaf4ccc3021cb7ec1db7ee9afa8b1c665f92c8571fa95e95f8dd61172ca21a22a1f79008a14914b42da8e42a4b40a95c148655254e5371a52091d976742f3a6a50d08125d0aab7a71a64a902143b6296a2421217c1dd9dc3d02c43dd6375bc1b56cf10304a173492499a110e310ca8494a7e7a198a73b9 (by decide +kernel)
  have h := advance (base := 2747) (i := 592) hp h 0xab8ab9a64aaa9aa7278d91491537904b4a241a55c117c29613526277f (by decide +kernel)
  have h := advance (base := 2747) (i := 593) hp h 0xab8ab90a81317058846477c954248461b707a90d0ca8ea1f7501534ae5ad (by decide +kernel)
  have h := advance (base := 2747) (i := 594) hp h 0xab98579a73412e9313a2da1632c45f34445185c (by decide +kernel)
  have h := advance (base := 2747) (i := 595) hp h 0xab8ab9ccc8aa3419bf2e0672a122e93138836df30e6e9a2d8e5a164a105232c7909ef45f48a5bc34453745117361d931785103692498564 (by decide +kernel)
  have h := advance (base := 2747) (i := 596) hp h 0x69a3702eca3569c375337 (by decide +kernel)
  have h := advance (base := 2747) (i := 597) hp h 0xab8ab9ccc2e09af1fa1f7389bef3d383e88e6e9597596d0e0cb48ad0fa8ca8e42792c447103a164989a9565aa8a92d1019a8ca90c71c05607b5ff79027d53725c61d (by decide +kernel)
  have h := advance (base := 2747) (i := 598) hp h 0x3f64743e2a552f720c3731ea51a (by decide +kernel)
  have h := advance (base := 2747) (i := 599) hp h 0xccca8ca8e4276f33e9a927e3a806f6 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section600 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 600, Sat v (unpack (saved i))) :
    ∀ i < 624, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 600) hp h 0xab8ab9abbaf4ccc389388153ce9d06bef1c665f8161fa8186df1db3d658daa4982d117d66477d95933b8545a8854e516125720d12d138aa3412e92f5a2da4e9046f63db2793c379093153710361d498778ca6 (by decide +kernel)
  have h := advance (base := 2747) (i := 601) hp h 0xab8ab9af43c33448ac7ee3db32c8d97d664a79088e54577853761d (by decide +kernel)
  have h := advance (base := 2747) (i := 602) hp h 0xab8ab9af4ccc47e9afd06ce916c1c64b46df58dd148dda1f392790a9ca8ea2da118aa34130e2f5a4ed15a90a248976f15939a7313a165bc45f9ef17345185c9310cb10348a49853756561d692785 (by decide +kernel)
  have h := advance (base := 2747) (i := 603) hp h 0x173759aa485d7200cb1ea48a659542 (by decide +kernel)
  have h := advance (base := 2747) (i := 604) hp h 0xab8ab9ccc64f65154564c65334c35233a30b30ea94938a893897268108d8a12a11a1914965f6a47903d43164895378974b45bb17710649856557169678361d25f8a528fa84a57a219af (by decide +kernel)
  have h := advance (base := 2747) (i := 605) hp h 0xab9af4a6b33f344348a903735a6501141d17a1144a9e44684ff71a1e5d1854248448a61b0ce77f864352 (by decide +kernel)
  have h := advance (base := 2747) (i := 606) hp h 0x48448a61b0cb77f153352a2486417c0ce (by decide +kernel)
  have h := advance (base := 2747) (i := 607) hp h 0xab8ab9af4ccc3027278118d99615bc9af2143447908837c9a901c82fd3731a5296262d19857d1a54253764665164c61d7d635233a1a0a89a191773166591d8938106498ca65656a36967831ea69e19a1faa229e4a119a8aa49b8395a35336 (by decide +kernel)
  have h := advance (base := 2747) (i := 608) hp h 0xab8ab9cccab79afd06ce91c695f8832e27c96dfa71991d0b7f61c8d0d11a4a314a4ac58d4b45ad5c1d16a64aaa3b698a2fb344a90481a51d1b9ab3dd5933f36f1 (by decide +kernel)
  have h := advance (base := 2747) (i := 609) hp h 0xab8ab9cccab7d06ce91c665f95f8832e2a71991d0b7f6d1c55248648448a64a64761b2e751b51f99c2fd3b6aaa2fb9aa7278d91497904b462a5bc29626277f77a35233aa89a191778640ce (by decide +kernel)
  have h := advance (base := 2747) (i := 610) hp h 0xab8ab952f8d9a1503b6a47909eb01e69578556661d49553748a (by decide +kernel)
  have h := advance (base := 2747) (i := 611) hp h 0xab8ab9abb93085b6c767249848aca65655426924edd1e3b8313a8777490261d279537790 (by decide +kernel)
  have h := advance (base := 2747) (i := 612) hp h 0xab8ab9ccc3db9022797903136477d85934863e16f31285373fc61d932774103ca6498 (by decide +kernel)
  have h := advance (base := 2747) (i := 613) hp h 0xab8ab9af4cccd06ce91c62e27c96df991d0bd1daada8ba98a66ab5aac4838aa705341a114a330e59158d2ff2f534898dd1f3c3a54d207d68d9a159a888e7909ebaa493285d6c767249848a56553769261d785 (by decide +kernel)
  have h := advance (base := 2747) (i := 614) hp h 0xab8ab9ccca98a8bd06d2138b7d652f8d9961a17a16a15a1103b790883aa99eb30e9a888e01ea3048a53761d77878532f9ba692348564a934984536c745b933403455a31462 (by decide +kernel)
  have h := advance (base := 2747) (i := 615) hp h 0xab8ab9ccc6ca6c7103107724136a931281530a6119817a263948dfa24a2965f278ab48993290f9a706b82ae7a52628b50e11dd68868568a54564f64c2e754e34da96676231427a92a343353547b81b2209a4d9a8a123d4a85450a1979f6c446091b92aa1533a41c2fb339a62320a8ba1d (by decide +kernel)
  have h := advance (base := 2747) (i := 616) hp h 0xab8ab9af4ccc3029b4ab4a62aae2e0724646ce9486a7065f54e7722122fb34433a930421a8aa1b31931a178348a93d23498ca65656987839e5a129a8a4d78536437869e19a209 (by decide +kernel)
  have h := advance (base := 2747) (i := 617) hp h 0xab9ca656577832f35233ba97a8aaa1a7da1b9a7966319a11a229e4783698 (by decide +kernel)
  have h := advance (base := 2747) (i := 618) hp h 0xab8ab9cccaa1a7da5d14d8976f132411933a966a218dd6a40f52912610e16859a7a11448a844646c492a (by decide +kernel)
  have h := advance (base := 2747) (i := 619) hp h 0xab8ab9cccd069afce9d2138b727961a17a1665f1498832e27c9aa94b461b991a305c15bc484d0b15054265164c7d65524ed652d22d24d25492498d26a9735232f68888e897389a24 (by decide +kernel)
  have h := advance (base := 2747) (i := 620) hp h 0xab93d3389a21a9e (by decide +kernel)
  have h := advance (base := 2747) (i := 621) hp h 0xab8ab9ccc38b7278d9a17a169afd21d06149790aa94b4a30d2777577a61d89153748648a64a32f34833ba8aa1b7815bc1780cf867354331a31462d28a119a81734550cb85e (by decide +kernel)
  have h := advance (base := 2747) (i := 622) hp h 0xab8ab9af4ccc30238b7278118d99619afd21d061495272e27c94b4991d0b38e529d292458aa25c8ae89128927da93a4da21a299a842da11a848a564c54248b5c117e0d57ea426875 (by decide +kernel)
  have h := advance (base := 2747) (i := 623) hp h 0xab8ab9af4ccca697058aa341ab24a32e9a3058d2f5a503dd9aa3c63f3647593a935451283fc3de90527979053761d774ca689e4987e11039339303fd3c34063dba4f (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section624 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 624, Sat v (unpack (saved i))) :
    ∀ i < 648, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 624) hp h 0xab8ab9ccca4e95d7eb3da9a95e47d97ab3d76474c60a84a3593128103498ca67746f67e33cc429a93a4d3fc3de90527928979025c4c05d6 (by decide +kernel)
  have h := advance (base := 2747) (i := 625) hp h 0xab8ab99885eb7ca64265f6df5450a848958d4a3 (by decide +kernel)
  have h := advance (base := 2747) (i := 626) hp h 0xab8ab948648448a7ca6726470cb95e8839667eb31aa7061b35277f8ac25c68da9027d49292127a0fe576 (by decide +kernel)
  have h := advance (base := 2747) (i := 627) hp h 0xab8ab9d21ce9d06d2a5ea1fa1db8188161c67c96dfd2ba8b42892c8577f11b2d2ca8dd2daa645da97467a1bd2e54203d6510a85ad3524a315331a58d1035e42f74984c6908ca627928b77479025f4c05d6 (by decide +kernel)
  have h := advance (base := 2747) (i := 628) hp h 0xccc352a7031aab4593a246f1 (by decide +kernel)
  have h := advance (base := 2747) (i := 629) hp h 0x9882f5aa6341a8b (by decide +kernel)
  have h := advance (base := 2747) (i := 630) hp h 0xaf4cccd30a97d31a503dd9aa3c6593a936f3a29 (by decide +kernel)
  have h := advance (base := 2747) (i := 631) hp h 0xab8ab95427ca6510a86df4a358dd32 (by decide +kernel)
  have h := advance (base := 2747) (i := 632) hp h 0xab8ab9abbaf4ccc9af3bed21ce9d2f2e58dd392a1f95e8832e27c9790ab2993a6fa30d06d2a3b841da8aa1bd0b7f2d3348648464a64764262661b32f9aa9a9a502f528b34125fa8b77faa6352a97 (by decide +kernel)
  have h := advance (base := 2747) (i := 633) hp h 0xab8ab9af4ccc3022e59afd3495d8837c9a1f3927dc7de646642542ab2a26a2948448aa6fa30a93aa361b4297e23c6675a1377534189d85c7d32f54013c3891a4e3db (by decide +kernel)
  have h := advance (base := 2747) (i := 634) hp h 0xab8ab9af4ccc3022e59afd348837c98dda1f7dc7de646642542790a2439548461b775d35a3562b62a7e5256296298a64a66a8ea9caada90341a113c32f57d3a4e8913db (by decide +kernel)
  have h := advance (base := 2747) (i := 635) hp h 0xab8ab9af4ccc30298b7493aba50a16d34d3614c390a557dc7de646389388149153a357d36e34b43fa6e08837c954248448a48d61b0cb77585785d893a693c68793e00d7aac175aad5bfa4e3e23db3f63c385c (by decide +kernel)
  have h := advance (base := 2747) (i := 636) hp h 0xab8ab948448848a6266600cb79081b8e54093f685c (by decide +kernel)
  have h := advance (base := 2747) (i := 637) hp h 0xab8ab9abbaf4ccc9883db3b86423c3a887c99636e04a05931289013dad385467fd8c278253577424d3623619f73e23f6a3b9312851036254987915706a4 (by decide +kernel)
  have h := advance (base := 2747) (i := 638) hp h 0xaf449b49848410393292c3c6a693e0879951aac560aad09d9ec1bd1e2 (by decide +kernel)
  have h := advance (base := 2747) (i := 639) hp h 0xab9af4ccca699943b2ab39afa8ba8c2eda60a1f9bb4054de3896033e230e2e09628846e09f76534e031076e6824fa4870867fd5354fd128d3a56804d26a6da2d7 (by decide +kernel)
  have h := advance (base := 2747) (i := 640) hp h 0xab9af4ccc302bef9ec2e096360273b1e22061ad92796d730d3ba8e9512bc1bd6341b36cb04a0840814e097201466201d4eb (by decide +kernel)
  have h := advance (base := 2747) (i := 641) hp h 0xab8ab9af4ccc302791537d34d362786a48e07dc64638962c03c5465427d33d67a47c9593aa427b962120128909d3a57028b0475ad148d3ca8baad2bcaac9323e03c6 (by decide +kernel)
  have h := advance (base := 2747) (i := 642) hp h 0xab8ab9abaaf45366256274875426a78eb7c9494a3d8843c661a3e00925682902669ec35eaad9f3 (by decide +kernel)
  have h := advance (base := 2747) (i := 643) hp h 0xab8ab9af4ccc302753a69a68341b0ed36d37a5a879d342f5389d3d7de6462e164230e7903d65467c98daaa4884560d3e53577576e7825f99728c2076a3d1e20403c620e6623e00bc206aac4aeaad5ada6e14873b (by decide +kernel)
  have h := advance (base := 2747) (i := 644) hp h 0xab8ab9af4ccc302d34d36d377dc64638903c5427d35937c91201288844b45c3d3dd3fa36a8e15b4ac5ad15074d9946832ed68576e24d535285625 (by decide +kernel)
  have h := advance (base := 2747) (i := 645) hp h 0xab8ab9ccc8579c7d340cbd365171281535935ad4a000a6e00317c9 (by decide +kernel)
  have h := advance (base := 2747) (i := 646) hp h 0xab8ab9abaabbaf4ccc302d36d343b83897dc7de646a8830e7d33d6aa4d37d39d4048448848a48d660661d41753a697053416724b48794a32f585d0d759358d3c617512a1216df5bd0988843e0aacaad9bb9ec81b96d4093c782797276e61e2662bc7b0 (by decide +kernel)
  have h := advance (base := 2747) (i := 647) hp h 0xab8ab9abbaf4ccc913a689728eb2bc6c722e3b838ad344987d37dc5764f867248a03c5465425931e27c91288846e00b076e6e31da535d426259f07913dd6a43f34f728b9893dba873c3ab7a90 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section648 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 648, Sat v (unpack (saved i))) :
    ∀ i < 672, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 648) hp h 0xab9af4ccc302d36d343893887dc7de6463d6aa4d42aaa3dd3c63f3932a3d85d91bd43a8b428427ab7a90 (by decide +kernel)
  have h := advance (base := 2747) (i := 649) hp h 0xab8ab9ccc9618918837c977554261b484 (by decide +kernel)
  have h := advance (base := 2747) (i := 650) hp h 0xab8ab9ccc0cb1281535935ad4a000a6e00317c9 (by decide +kernel)
  have h := advance (base := 2747) (i := 651) hp h 0xab8ab9ccc7757825f96858c36831e299a20e0765ee5eb65f040 (by decide +kernel)
  have h := advance (base := 2747) (i := 652) hp h 0xab8ab9af4ccc302b357de646a6e3fa3fc6425467b13de7c998c884970d4777453524d2856257916a42825702c3903a969f07fdaa6a972c4637 (by decide +kernel)
  have h := advance (base := 2747) (i := 653) hp h 0xab8ab9af4ccc302a8ba3692c857d343893887de1d164651730e7d31b2d45d4648a03c5425937c91201289638846e04b415b103a776e35c54ac4989905ad15074dd48a938ef9762c076e28d5355706256a4791 (by decide +kernel)
  have h := advance (base := 2747) (i := 654) hp h 0x68276e08156853504a2666cc2bc1b3634 (by decide +kernel)
  have h := advance (base := 2747) (i := 655) hp h 0xab8ab9af4955a5f87ca93a96883753a692d63c63dd9f01e21bd22e3b120e5617fd0ca4b90bc4ae5ad14873d20609d49bd4a972979662823660a6cab4aa685f40176a96b05f81d1559c00cd0874f24e001d014 (by decide +kernel)
  have h := advance (base := 2747) (i := 656) hp h 0xaf404a9130810f9972c9f8ee (by decide +kernel)
  have h := advance (base := 2747) (i := 657) hp h 0xab8ab9abaaf4ccc302399a3d8257dc7de646546842913a1738a3fc66130e65f1f45550c067422e1d31e29c09f08c36bd3dd7823f3535a3a62c3c37a73db4049ed (by decide +kernel)
  have h := advance (base := 2747) (i := 658) hp h 0xab8ab9d4c6c92bc2a428b5765706a4791d4d9728eb76e625535 (by decide +kernel)
  have h := advance (base := 2747) (i := 659) hp h 0xab8ab9af4ccc302a68a967dc7de6463c1d455427c98846e06026e3546d4ba6d3fa3fc9703de98cd4e49649b49f498c9f6c78ee7af9337383fd4ac5ad15911795aa7d9303c33dbaa694f11015596b3c94069349ee1b31e2 (by decide +kernel)
  have h := advance (base := 2747) (i := 660) hp h 0xab8ab9af4ccc3020817235aca6fa172a44f904f6df58c2e02e588411905338815388668276e6f170c6e368568f98c24d25024628b2859c05755707325684936a496b2667914069f06259ee3dd5353db3f348a3c30cb85b (by decide +kernel)
  have h := advance (base := 2747) (i := 661) hp h 0xab8ab9af4ccc30285d85e7af6f1913a683413fc3fd2bc6c7d343de2a44986465764f8d506027c92e9ca6642a302f57e2a5089d3dd4063f3a4f85b3db3c3 (by decide +kernel)
  have h := advance (base := 2747) (i := 662) hp h 0xab8ab9af4ccc3027389726ef592880a69a683414ac3bea6fd34d365ad3893887d3d4f484d513c6a6d3dd9f0a502f558d6df88476e87c61e2662bc23e0d715596b4018c0aa6ab4a6c7ad (by decide +kernel)
  have h := advance (base := 2747) (i := 663) hp h 0xab9abaaf4ccc3029afd343be7de646d363893887d3d45d44d49a69705ab24a3a6f593121128d4f48f48448848a48d0986606610cb681d522ee8252dc3c6823a6c3c3ab43dbaa640187796b0d781d12a9c0 (by decide +kernel)
  have h := advance (base := 2747) (i := 664) hp h 0xab9abbaf4ccc3022dc2e06e06023006474a064d1d35937eb12012a1631834ae4b95ad14873d20697966285f0cd4f201d0144e008705f76a (by decide +kernel)
  have h := advance (base := 2747) (i := 665) hp h 0xab8ab99c0a30d548868847c954203148d00a0d75ad155 (by decide +kernel)
  have h := advance (base := 2747) (i := 666) hp h 0xab9af4ccc3027e289d24577524618211249bca696b81d66048853562c7a76bd57627a8e4 (by decide +kernel)
  have h := advance (base := 2747) (i := 667) hp h 0xab8ab9af4ccc3021cb646517753a69a687f27ef7ed4b43403c6a6da6c3c36583dd3db1daaaa9f0ab4955aa62d6a564015c6d569c0a301d3877d557389724ac5ad1551100d749b48d5427c9884602d4a (by decide +kernel)
  have h := advance (base := 2747) (i := 668) hp h 0xab9a13a12a11aa3aa0a98ab7 (by decide +kernel)
  have h := advance (base := 2747) (i := 669) hp h 0xab8ab9af4ccc30231daa6a789bbab4a5cd34aaa6464095c81801644ae5ad89f77573096d8837c961b542484 (by decide +kernel)
  have h := advance (base := 2747) (i := 670) hp h 0xab99625bd175104498ca6893 (by decide +kernel)
  have h := advance (base := 2747) (i := 671) hp h 0xab94ec4f20cd1555ad00a031 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section672 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 672, Sat v (unpack (saved i))) :
    ∀ i < 696, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 672) hp h 0xab8ab9af4ccc302d34d536469c7753a694b41cb7f27ef7f03403c6a6d3c76581da5177eda6c3c3d587d3d453db3ddd57879ab2951a43863937d5a3e0aacaad9ec76bd591d32067e0a2dd5b7c98846e06024a059312a1830d71100cd48d49bd4a9726624b94f205f01d0144e0087 (by decide +kernel)
  have h := advance (base := 2747) (i := 673) hp h 0xab8ab9abbaf4ccc3029afd5cd34d533be6469c73cda6fa69a9cab2951a111107d330064d7f03c787949b0d748d5427c99639623e23e09f7aacaada6e7f18b377c09256826a2c36cb04a0844e04e1607 (by decide +kernel)
  have h := advance (base := 2747) (i := 674) hp h 0xab8ab9abbaf4ccc3029afd5dd5cd34646d539c7753a694b43be3cc3cda6f5c8ab2a9ca117d330064d7f03c7d451755bf5bd3e23e0a55aacaada6e7f134d70d8b32f74a38ab642593a6c7c912aa5c96d9bb1551805ad1644ae (by decide +kernel)
  have h := advance (base := 2747) (i := 675) hp h 0xab8ab9cccd5ea57a99a781627da6472e09a695d2e2726a6e5ac14b5b60a92fa7f134d (by decide +kernel)
  have h := advance (base := 2747) (i := 676) hp h 0xab8ab99d07eb73a0a906914a14b05714d5ad4b54ac (by decide +kernel)
  have h := advance (base := 2747) (i := 677) hp h 0xab8ab9af4cccab6a01aa5aad2e0a15a687c91755425bb5bf5bd48a3d831a317aa434c9b877e5c517a91ea1d65c4cad6034868d25c85d49227d0cb27a0fe576 (by decide +kernel)
  have h := advance (base := 2747) (i := 678) hp h 0xab9af4cccaacab5a683e09b442b5bd5c317517aa16a1d4473893d3 (by decide +kernel)
  have h := advance (base := 2747) (i := 679) hp h 0xab8ab9cccd5e7ca54288348448a61bd62aa9a161755bb5bf5bd3d531a317aa134d3449b477e85b5c368d25c0cb17a49291ea1d0fe27d57627a (by decide +kernel)
  have h := advance (base := 2747) (i := 680) hp h 0xab8ab9af4ccc647d5e542d5fa6843a001d61d637eb0a914b7287265ad9ac3d500a4ae4acaacaa173aa03a939b49cc7515c38ed17a0f291e6a579027b02d29350d274 (by decide +kernel)
  have h := advance (base := 2747) (i := 681) hp h 0xab8ab9abbaf4ccc30295d2dc8837c9d5fd5e3cd756a6f54243aa684014b44843ca97161b77589d12ad647da91ea1d3897d330024868559364d4924a37eb5761310fe (by decide +kernel)
  have h := advance (base := 2747) (i := 682) hp h 0xab9abaaf4ccc302d5ea68d5fd652e06e0b354a03cc9153cd59396d40112812a15589d5ad7754ac15b8218ea661c9f4881005357a762c (by decide +kernel)
  have h := advance (base := 2747) (i := 683) hp h 0xab9af4ccc3027285ad7310b50c7d5e88485000a4ac96c660852a6803615b488a8e5222486854925761000fe7a791f62c96453b72f72e7b99b89b4444aa1ab6a76aa444c (by decide +kernel)
  have h := advance (base := 2747) (i := 684) hp h 0xab8ab9af4ccc30230dd5e4866463d8a687e37d81ce7d912a3e05556eb5930c71754a04a38520586e0a8e5d12dc883189971a9993da49401d6715581e65f54e55022c20c21122b20ba5274aab615da60a551319b83e29ca5c53ed17a (by decide +kernel)
  have h := advance (base := 2747) (i := 685) hp h 0xab9a52a663e0aa95bda16175 (by decide +kernel)
  have h := advance (base := 2747) (i := 686) hp h 0xab8ab97235ac1553cc3cda6f81e65f55055361308a04254e0cc23321121620c5b6162a5743a23120bd69ab6aa5a55a159ae1755bf (by decide +kernel)
  have h := advance (base := 2747) (i := 687) hp h 0xab8ab9af4ccc302d5ea6842bd66486646b0e3cc3cda6f9157564b47e3844d682e02dc8836df2e797199cd6a14c7297287265ad7339ae31a3e09a600a4b04ac04e96a34d74aa9993d03615b4a85253b510803d5ea1f46605550bd0c12130e34920ea6d92d11b953b62c7a7100c9f5760f12a757027428ca03272aaca01 (by decide +kernel)
  have h := advance (base := 2747) (i := 688) hp h 0xab9aa547da949d8a1534c1753175bd (by decide +kernel)
  have h := advance (base := 2747) (i := 689) hp h 0xab8ab9ccc3e09f2a94d5e791a60ab360e81296213c459a786a4a8808a65f2e24a43208953392fa05337e70a94a10c4995655716a028f25f77a09219d48620d550 (by decide +kernel)
  have h := advance (base := 2747) (i := 690) hp h 0xab8ab9abba969d8a889bf7913396a45c8180d6da193b98a70e325f49228f571 (by decide +kernel)
  have h := advance (base := 2747) (i := 691) hp h 0x489550542d6b20d2111f06511dc70c0534aa0b4 (by decide +kernel)
  have h := advance (base := 2747) (i := 692) hp h 0xab8ab9ccc2e0d5ed6b95d8837c9d6ca6ea78a99a579b131d32017a9a61625c560c7268108d85bb9b832908a14b15565f6a4790175751a2da16d6eab3a97a05352d6f4864840a961b7f277f0e325f49228f571 (by decide +kernel)
  have h := advance (base := 2747) (i := 693) hp h 0xab9af4ccc30273cb35d6bd5e4aca6ea685ad40147d1559379d896b2bb70b4a359312812a10389d498ca6 (by decide +kernel)
  have h := advance (base := 2747) (i := 694) hp h 0xcccd5ed7030d3d8d71a94a997581890585d1 (by decide +kernel)
  have h := advance (base := 2747) (i := 695) hp h 0x685248492576 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section696 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 696, Sat v (unpack (saved i))) :
    ∀ i < 720, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 696) hp h 0xab8ab9af4ccc30dd73d5ed6bc9faae895775a688ea4013d3416a87a15d5a3e0a52aaca96a9d24a8c936c2f676f8836e096b4a01555935ad1284ac15b (by decide +kernel)
  have h := advance (base := 2747) (i := 697) hp h 0xab9ccca11d5ea9d2e09a79b12e2446a1d993a1574e1754ae5bd5ad31715515336c61213171e08d4a3056 (by decide +kernel)
  have h := advance (base := 2747) (i := 698) hp h 0x54255020d1dc64c (by decide +kernel)
  have h := advance (base := 2747) (i := 699) hp h 0xab8ab9af4ccc2e0d5e4018837c9a6833dd759a63897268108d85bba1d14b65f6a41759b1320a15a5ba87339d7648461b77a0e325f49228f571 (by decide +kernel)
  have h := advance (base := 2747) (i := 700) hp h 0xab9cccab5aac9b43e05c35bd17a175a1da153894463d3444 (by decide +kernel)
  have h := advance (base := 2747) (i := 701) hp h 0xab8ab9ccc30d38960c72681047dd5ed6ba1d08a14b65f17a5c39b4a5dd777f29d40a948604255067620f231 (by decide +kernel)
  have h := advance (base := 2747) (i := 702) hp h 0xab9af4ccc302d5ed6bc9fa688f3d72aae401d78a96d793b73d8414a87a151750585d1189a9d9c992dd75d732458b2d746cc93410370b1284a3593 (by decide +kernel)
  have h := advance (base := 2747) (i := 703) hp h 0xab9af4cccd73d5ec9f9b1775a68a1d53592d62579127b90b74e4ae5ad15515396b103ca6498 (by decide +kernel)
  have h := advance (base := 2747) (i := 704) hp h 0xab9af4ccc2e0317d5e2e236ca6899371e9c974e4ae5ad15515361213108d4a3056 (by decide +kernel)
  have h := advance (base := 2747) (i := 705) hp h 0xab8ab9af4ccc6b63ebd5ea683e3a1d8583e53f338930e9e5446a151755bdd7cd73775d7b48448a61b0cb8831286e05934a0 (by decide +kernel)
  have h := advance (base := 2747) (i := 706) hp h 0xab8ab9d5ed6bd6caa1a5dab59a73b0a8a7268108d85bba1b14b1f26a4175319a15a879eb3398a80e319249278757126728f (by decide +kernel)
  have h := advance (base := 2747) (i := 707) hp h 0xab8ab9abbcccd5ed7a3bdd7d9b131d32089517ad735c32e09b495e3d0d7eaae402a999dca979a6ab35bb9bf1756bea162b1a882613398a8 (by decide +kernel)
  have h := advance (base := 2747) (i := 708) hp h 0x55053762c7a79baa5720d1ad (by decide +kernel)
  have h := advance (base := 2747) (i := 709) hp h 0xab8ab9ccc25f38b8d9a16a150e26905666a40a6495092d5e77a339a87a88aaea78a309b131d32fab3352a97 (by decide +kernel)
  have h := advance (base := 2747) (i := 710) hp h 0xab8ab9ccc7278118d9a15686492d5ed6bd7f14b65f2786a47901005718914469a7389a1d31d32017ad805c348648a9b40a97f2d8128fa573b0d6ca5d (by decide +kernel)
  have h := advance (base := 2747) (i := 711) hp h 0xab8ab9ccc2e0d6bd5ed7f883100496564d821755bd5bb9ac9a79a6a993119bad6ca52aa1aac9b4a965c392817a96c2a98e32d56a428c570 (by decide +kernel)
  have h := advance (base := 2747) (i := 712) hp h 0xaf44a3d5e131a6833d9c99d8952 (by decide +kernel)
  have h := advance (base := 2747) (i := 713) hp h 0xab9abaaf4ccc100d6bd5ea6891e29b5770fe3e33e52a97a762cd8459312a89d775ca653596b4881556615ad8214ac15b (by decide +kernel)
  have h := advance (base := 2747) (i := 714) hp h 0xab8aaea5dab59ba3b0a9692896c73181c8e314b65f2786a4790d8049557148628f0a925f7f2 (by decide +kernel)
  have h := advance (base := 2747) (i := 715) hp h 0x3ff8529d834ca94850 (by decide +kernel)
  have h := advance (base := 2747) (i := 716) hp h 0xab8ab9ccc6ef17a9b131d9af8957dad83d7fd6b5935c55c36856471ce30d4a04a34a49b83299b43213244924866e012395e1000e25550c7058d869c1d87a7f96aa99a571629bcab11897513b45d23d93d19de352261a97291ab35719bf6a48e5 (by decide +kernel)
  have h := advance (base := 2747) (i := 717) hp h 0xd83d7fd88d85 (by decide +kernel)
  have h := advance (base := 2747) (i := 718) hp h 0xab8ab9ccca949dca9760c4e676434aab396a9bf7335ac1490094b4d5ed89a78a991336ef9a64a3593 (by decide +kernel)
  have h := advance (base := 2747) (i := 719) hp h 0xab8ab9af4ccc302d5ed6bd894b416c120a0c7554b714950375d9b131d0524a06e095e96472e9b40087574e5d8aaaeab59baa9673176596c (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section720 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 720, Sat v (unpack (saved i))) :
    ∀ i < 744, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 720) hp h 0xab8ab9ccca949d485f934a56d8b6608840cd1042e27c948a498993542550537d76ca656557128f25f61d77436e69e19a1faa1d320339a87a1531269478365d20d19d0ea6a07211eca9d20f9a6a5da129e5 (by decide +kernel)
  have h := advance (base := 2747) (i := 721) hp h 0xab9af4ccc302b0e550d8bd5ea6e042d806762316bdd739a6a1220fa5d9b4a264504609aaa15a879eb33913ad764a470c053 (by decide +kernel)
  have h := advance (base := 2747) (i := 722) hp h 0xab8ab9ccc7e289ed5e8837c996496c320aae73181c8e314b65f2786a479032ed8c61208ad8d4864840a9647abc61b7f29a6a5d8b1a129b477aa26339450a87460a159aa (by decide +kernel)
  have h := advance (base := 2747) (i := 723) hp h 0xab92e06e05934a0 (by decide +kernel)
  have h := advance (base := 2747) (i := 724) hp h 0xab8af4ccc30230db356ef8957dad8bd8f593d736479644a36b54861339d89d447d3ca3d5aa19b48df7a479062c537 (by decide +kernel)
  have h := advance (base := 2747) (i := 725) hp h 0xab8ab9abacccd5e66179182a8d4a6e3a43b0abc48479328e63e5501a390d2912c26cc93704a47d492a7d0e33248b234c (by decide +kernel)
  have h := advance (base := 2747) (i := 726) hp h 0xab8ab9af4ccc302a5bd8bd5eaaea9da7a6ef895d8f95d2dc883964a6f97a15c4ac5ad14bd8ea3038b38d3dc4609f092829dd909a638a60c8108d8a14a1208a65f6a4790450a269b4a5d6a828bd919d485f93425f0cd10448a49853756561dd8c38035d694783 (by decide +kernel)
  have h := advance (base := 2747) (i := 727) hp h 0x69a36c2eb69e378a34335 (by decide +kernel)
  have h := advance (base := 2747) (i := 728) hp h 0xab8ab9af4ccc2e08409b1a68883a57a1d56438930e3d3692416786a87a159aaaaaa93314d938c819a71e1fa0565eb06e (by decide +kernel)
  have h := advance (base := 2747) (i := 729) hp h 0xab8ab9af4ccc791537d8bd5e9b11046a4a68a1d49857042a9c938827d25c61d2edd94774ca689e9626e060240a6e34de3e198f4e028c0862d504d6dc (by decide +kernel)
  have h := advance (base := 2747) (i := 730) hp h 0xab8ab9ccca949d4a4085f9349b1d8bd5e13315c0cd10491ea1d4a314a4ac48a4983894b45ad3d3444aa19b45c3a79a9515074f99283fd9579027927a8da5ff8e373240a3e190790a6275357755656838846df58d2f636c4da4dc07e71e056 (by decide +kernel)
  have h := advance (base := 2747) (i := 731) hp h 0xab8ab97902798da8e39073e173240a (by decide +kernel)
  have h := advance (base := 2747) (i := 732) hp h 0xab8ab9af4ccc30295d2dc8832e26df9b1d8bd5ea6fa6e97a993a1da6847d15c83f3898589c992d4ac30e5ad1530cb13110348a4a349858dca656469270c8b134c2f6a526ccd9753761d7747869aca1ad959f4 (by decide +kernel)
  have h := advance (base := 2747) (i := 733) hp h 0xab8ab9af4cccd5ea68aaed929b1a3742b85892da1d388d96d982e0d8f9628847ca6e096b1286e315b0cb1034ac48a4985ad73240a3e198f73d8f297976e6415356476251d17911b26a47b35702c228c (by decide +kernel)
  have h := advance (base := 2747) (i := 734) hp h 0xab8ab9af4ccc302d8bd5ea68d9912b31d7e1128a7a646a3785815b0cb4ac48a5ad5427c996b9c0732 (by decide +kernel)
  have h := advance (base := 2747) (i := 735) hp h 0xab8ab9af4cccd5e9b456404a568565a683e58836c68c4899d8f9631282682bda3aa9076815bd9aaac05e4aca96a774ba5ad18718813b15971b97026a3fa2c0a93 (by decide +kernel)
  have h := advance (base := 2747) (i := 736) hp h 0xaf4ccc49dd5e4982e5116a6872b15315910397092f4123ee (by decide +kernel)
  have h := advance (base := 2747) (i := 737) hp h 0xccc6820814de4e0086d9b (by decide +kernel)
  have h := advance (base := 2747) (i := 738) hp h 0xab8ab9ccc24d25538539d2852c338b6c657f890ca67ca6005ff6a479004902d0675115e41b21d1 (by decide +kernel)
  have h := advance (base := 2747) (i := 739) hp h 0xab8ab9af4ccc723d8bd5e2e02e5d8f884602a6f16ea6815372b6f3ab214891f737d9cd9d979974976930a931033fa9701591884ba76805e08607e4e0606014d9e2485f94dc4d5 (by decide +kernel)
  have h := advance (base := 2747) (i := 740) hp h 0xab9abaaf4ccc2e0d8f96396288447ed5e6ef6f1128a6891ea7da8e29b3eb3e09f3aaca63958a96a7743a94bd9f5ad4b04ac15b8218eaa3a661c9f4880bd5750f96c63b516821313b1b971b53b61a77468656826a2c36367ae (by decide +kernel)
  have h := advance (base := 2747) (i := 741) hp h 0xab8ab9af4ccc30214c7297285adca6565d8bd5e95d2dc6df4ac04ea6815c4a897197897a0ea15ba6ea6f3cd3e074a15296491e0fed73c9f9ae0f174b57028d28c274272a03a01aac (by decide +kernel)
  have h := advance (base := 2747) (i := 742) hp h 0x880a039ff274a2962117e5370dd48f (by decide +kernel)
  have h := advance (base := 2747) (i := 743) hp h 0xab834d2c3da049895fda1ca656514b68e262192da2a71a667f60a94865375536362166cf1b5 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section744 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 744, Sat v (unpack (saved i))) :
    ∀ i < 768, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 744) hp h 0xccc0fed8bd5ea1d49857c31f2aa2532b669a333270da38639d8a960cd25f34ca6648a324537553a2761d21678b1a03766a3382 (by decide +kernel)
  have h := advance (base := 2747) (i := 745) hp h 0xab8ab9abbaf4cccd8bd5eda09b449814b153a68883817394a1da268dfa8e65f1f2a337da6a4790570da47a450e62c50953748b48648a0d20a964764b0cd8717eb333863a1634d3b877e7e88a525ca85289a12a499a6 (by decide +kernel)
  have h := advance (base := 2747) (i := 746) hp h 0xaf448648ad8bd5e0e90a90cd0cba687eb86385b8ac68e34d33364b (by decide +kernel)
  have h := advance (base := 2747) (i := 747) hp h 0xab8cccd5e4989b4a1da278df81731f7da79065f1f269a394a33da653755362c7a46b557c2533332aa2b6270da39d8a9625fa6661d21678b1a03766a3382 (by decide +kernel)
  have h := advance (base := 2747) (i := 748) hp h 0xab8ab9af49d8d5eda0a9648670b8b1a686dfaaca664a3a8e3e05918128da2ff1fa79037053769a61d19a (by decide +kernel)
  have h := advance (base := 2747) (i := 749) hp h 0xab8ab9af4ccc3022460e168ed5e49268695d6df3ca75570d34c34da68a6f3d54b44a3324aa15c3591da12ff14ba66da5da79643d32eba3333325357c6ae58d2f6a523e079f8da7d862c79031a537a1b48a4670cb44b85a (by decide +kernel)
  have h := advance (base := 2747) (i := 750) hp h 0xab8ab962d79f3e0aaca5228c4f76a47918e96253fa8efa93 (by decide +kernel)
  have h := advance (base := 2747) (i := 751) hp h 0xab8ab9af4ccc68a25332157c4f86aedaa62c485537d5e790a68aae3e58da8e18e9d9a3e03fada0aaca93964412a963ee43ada99cb8ae (by decide +kernel)
  have h := advance (base := 2747) (i := 752) hp h 0xab8ab9af4ccc302329ca695e7c9a705426462ec351261dab333a3338f2803e07918e18e9aac9644123fa3eea938ef8ae6259cb485a68d5e (by decide +kernel)
  have h := advance (base := 2747) (i := 753) hp h 0xab8ab9af4ccc302790d5eda027a8da5ffa682dc6df3e0971aaca039c38e91591464a80510615df1aa1db9cc7040530798ed (by decide +kernel)
  have h := advance (base := 2747) (i := 754) hp h 0xab8ab9af47915373898dc6a427d3d349557057425cd5e9cca6891e2bd9cb62e28c44ba523e08121fa1b26362c3298a66467a1b2a779f (by decide +kernel)
  have h := advance (base := 2747) (i := 755) hp h 0xab8ab9af4ccc30229bd5eda0ca6a1272ba687c9565542646da8da98b164f259dae7908da5ff3e0aacdacdad3268cda938ef3480797049cb0533ee5924126fe (by decide +kernel)
  have h := advance (base := 2747) (i := 756) hp h 0xab8ab9af4ccc302498d8bd5eda09b4ca6565a6895d2dc7c96df6c6a8e97116e9143ca4b45c3da114bda5da73899643d591e3d33ebdaf48648f48a0a96420920cd0cb7eb86385b1318ac3444a377e2f659134da522ff3e0a665bd8800dd178a1b46744b85a (by decide +kernel)
  have h := advance (base := 2747) (i := 757) hp h 0xab9ccc0e177e77569768a34c34d31733338fa19a339f2 (by decide +kernel)
  have h := advance (base := 2747) (i := 758) hp h 0xab8ab972814b0e349204a08a60e (by decide +kernel)
  have h := advance (base := 2747) (i := 759) hp h 0xab8ab9af4ccc48648443bd8bd5e9b4c9f40161ba680f0d9a7756a547cd7379062648b0b30d280a871a16312784db1db23e0a5228c2723d43a828925c7eb0a914b5ad00a02d50d (by decide +kernel)
  have h := advance (base := 2747) (i := 760) hp h 0xab8ab9af4ccc3027265035ad245d8bd5e9b48d42787902774ac2413c172e24215c73a15b2dc96496827d97897a91e3d625c3cda6f0fe9d09ccaa4824ab45eca70db05ebdb365f1f253701b1924e8 (by decide +kernel)
  have h := advance (base := 2747) (i := 761) hp h 0xab8ab9abaaf46a56a7d8bda027879024210495e0f9934937a70db3537db23e0a52aaca0337bdb414b0e349204a57057d08a28c60c2723b76212b81929301f28245eb06c (by decide +kernel)
  have h := advance (base := 2747) (i := 762) hp h 0xab8ab9af4ccc302aac873a5247eb0ea969582f63cd91543a2da11634c3440f9114a3a9300d31036ca48ca93da0c9f8830f0db552503600a5ad153a2917e (by decide +kernel)
  have h := advance (base := 2747) (i := 763) hp h 0xab8ab9abbaf4ccc3029b4d8bd5e47eda03c1a6895d2dc8837c9a709147559714b4db01049373cd5c30f9c9f0f06a5790db3537636db51908a976f5426460e156449d49910adb63e05bd812947a163b88a638f7d8a3389068a33334d64f1db1faa267ee930103173a127e7a85 (by decide +kernel)
  have h := advance (base := 2747) (i := 764) hp h 0xab8ab9ccc8a668e8b08b214d33b723a8aa6ea6fa1bab6178db7a7d89756549d116 (by decide +kernel)
  have h := advance (base := 2747) (i := 765) hp h 0xab8ab9abbcccda095d3cadb7aa1a7dab53d5324966aa9a0395860c7268108d8a135bb34ca1637b08a14b1f26a4790aa33b8a29329a5d880db80e31924925712912726210ea5374a848f05370033ba8aa1b1780dd (by decide +kernel)
  have h := advance (base := 2747) (i := 766) hp h 0xab98da8df3e072b3eb (by decide +kernel)
  have h := advance (base := 2747) (i := 767) hp h 0xab8ab9af4cccd8bd5eaaea68d9aa8eda095d95f6df16e4b4db99d4a4043a85f93413315ca960cd1044a34acaaca71ab5a6648a4985ad70f9b4ca65655912ff370dba6a479057453729826261d7749ac81265f55321669a1a019a1fa78b6a3a27376382 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section768 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 768, Sat v (unpack (saved i))) :
    ∀ i < 792, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 768) hp h 0xcccd8bd5eaaedbb3e59ba6f112b (by decide +kernel)
  have h := advance (base := 2747) (i := 769) hp h 0xab9af4cccdbca69a769f2463aa0962a1230e17375844992e8591030cb49848aca653756561d692786 (by decide +kernel)
  have h := advance (base := 2747) (i := 770) hp h 0xab9cccdbca76a8933a3245bddbda243f344f3893d8 (by decide +kernel)
  have h := advance (base := 2747) (i := 771) hp h 0xca656577468e31734c (by decide +kernel)
  have h := advance (base := 2747) (i := 772) hp h 0xab8ab9af4ccc302177dbcd5e2466a4790277114a688ea49d0491760dc76648f53761ddbf2e02e59637ca60296f8e03d7067280aa45e42c21d16361b26c693204a976081 (by decide +kernel)
  have h := advance (base := 2747) (i := 773) hp h 0x4a103932976081 (by decide +kernel)
  have h := advance (base := 2747) (i := 774) hp h 0xab8ab9af4ccc2e02e59637ca6e0dbcd5e7232786a4790277a6e3881536e3ab6a685708ea98e28c2c2602241686568049067dc16c65e41d11b26cd3ce3e29f726a2c085d0cb48a537636 (by decide +kernel)
  have h := advance (base := 2747) (i := 775) hp h 0xab8ab9af4ccca19dbcd8bd5e6a4790a68570574912dc2883243dbf77e61d13334c5374a32f631748a5933ac6ef128a550cb3e28593ed (by decide +kernel)
  have h := advance (base := 2747) (i := 776) hp h 0xab8af4ccc5f9dbcd5e895775a68a1d15715310392e9323ed34840d3e296fa558832f776f (by decide +kernel)
  have h := advance (base := 2747) (i := 777) hp h 0xab8ab9af4ccc8d4790dbcd8bd5e3caa6e755a01a684b48a9a8edbea195d3dc05bb5bf3d544caa49b85c5dc34924986a110400549d4d811417cdc42e031731a88334c34434877ea90932509a241035111b21fa0b60c584d (by decide +kernel)
  have h := advance (base := 2747) (i := 778) hp h 0xab9af4ccc30231724657534c68e493565d5e89588ea1d389 (by decide +kernel)
  have h := advance (base := 2747) (i := 779) hp h 0xab8ab977452377e61d34c62d2f61aa2045f94fb6df88476e0354d59799764dc5ec20585d07e0100734d1 (by decide +kernel)
  have h := advance (base := 2747) (i := 780) hp h 0xab8ab9abaabbaf4ccc3027235acdbcd5eab6aa5956a7fa9447da68a157558a93b81484b48a673787e5c63ca1744bbdc579127927a6a58db8da8d80ef046a763d528357d906dc644caa49b88e172b91e0fe1314a35936c64fcdc724d77568628562556853548a0cb85985d3ed2c03e29f726a (by decide +kernel)
  have h := advance (base := 2747) (i := 781) hp h 0xab8ab9abb30077a2e08837c961bd76484 (by decide +kernel)
  have h := advance (base := 2747) (i := 782) hp h 0xab9ccc9b8452aa333933a3d6a2aab3a88a8930d454a16a199a99ad45c465a95 (by decide +kernel)
  have h := advance (base := 2747) (i := 783) hp h 0xab8ab9ccc8639379d8dbcd8bd5edc9660104133a015ea4a3a78a996ef3208955933399a6a8838aa169a9a4e0cd4985656a05ed20a48a53761d19d (by decide +kernel)
  have h := advance (base := 2747) (i := 784) hp h 0xab8ab9af4cccdbcd8bd5e723a68dc8a6ea78a99a574278b06ef72b9b1320895a90133d8f118a244a311a32459314a9a64b48108d8a135bb65f790dc9dcaa2932933b37e34ddcbab3a97a8a352a1b17895a69011756549f (by decide +kernel)
  have h := advance (base := 2747) (i := 785) hp h 0xab98d88e99a65934aa147159 (by decide +kernel)
  have h := advance (base := 2747) (i := 786) hp h 0xab8ab9af4ccc302dbcd8bd5edcc72372414ba94a680e3a6fa78a99a574924296ef72b9b1d8fab32dca97a05a939783d0a2915c32832914a32637e4b49c3dcd6a457057128f25f70a6a08d08faa4d3d860c5bb08a0534a44aa13a1473601789f6a1b (by decide +kernel)
  have h := advance (base := 2747) (i := 787) hp h 0xab8ab9af4ccc30230d60c7268108d8a13b0e75643aaae9a908a65f6a445c489571452dcc4b48b35bb70a05345d04a6cb2c3293a60a05467a1b1784aa147 (by decide +kernel)
  have h := advance (base := 2747) (i := 788) hp h 0xab8ab9af4ccc302a4daa4943dbc723dcc14bd8fa13ab60e32dc3d39a6a6e4929787da5936ee647dce4a8a77486a03a960ea2748f474174b28d5706a479162553b7b9 (by decide +kernel)
  have h := advance (base := 2747) (i := 789) hp h 0xab8ab9abbaf4ccc3025924a8dcc72414bdbcd8bd5e0e3a944920eaa78a9972b4a313334a7f19dc0a93d04864a413adce9d89efa162659d69d7dcf9a63d83006ee257ab147057d9de3d13e26cb2c3dd09b88e16a457028da5547a (by decide +kernel)
  have h := advance (base := 2747) (i := 790) hp h 0xab8ab9cccdcc14bdbcd5e0e3a94492a78a99a576efdd15939a660c8d808a6a405357128f25f70a (by decide +kernel)
  have h := advance (base := 2747) (i := 791) hp h 0xab8ab9ccc9b86f13d6d8f38972695da2add2a867554b45c517c1454a80538a5700 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section792 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 792, Sat v (unpack (saved i))) :
    ∀ i < 816, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 792) hp h 0xab8ab9389a13a12dbcaa0a2460c08add3a603b42932622912720ea4a805370f (by decide +kernel)
  have h := advance (base := 2747) (i := 793) hp h 0xab8ab9af4ccc3023d39a6dbc7913b76ef31f8958dcb356ec6ee7746a4a8472ea24a76788570574dccdd2ab49fd9128b126f28c3aca53a553e23ce9db479473 (by decide +kernel)
  have h := advance (base := 2747) (i := 794) hp h 0xab9af44a8dbcd5e492a6816c4b468e34ba6e47da8e0ea14527228c17c3aca55dd5a4928925c9ca449463a19a9f1779db5bf3e23ce (by decide +kernel)
  have h := advance (base := 2747) (i := 795) hp h 0xab8ab9abbaf4a995ab279a68ab647d278277a8e242a492436e34a172128925c9d07047eb8260530a948659930008a06c5eb1f219253762127428da559ae60f (by decide +kernel)
  have h := advance (base := 2747) (i := 796) hp h 0xab8ccc8d46a4790dbcd5e0e3492574570571912dd43d8aa49b85c5dd6dd73d39a66ef593 (by decide +kernel)
  have h := advance (base := 2747) (i := 797) hp h 0x1319d08ef053079 (by decide +kernel)
  have h := advance (base := 2747) (i := 798) hp h 0xab8ab9abbaf4ccc15bdbcd5e9b814a4aca683c44b45ad723dd214ba6eab6aa547da71a159d83b83cddd88da8e15abdd93b91327027048ae4fe4ba5fc76905e07e4dc0134d58846e1025 (by decide +kernel)
  have h := advance (base := 2747) (i := 799) hp h 0xab8ab9abbaf4ccc72514bdbcd5ea68723dccdd28b1a6e755ab6aa5a01148a71a153b847d9d83cd4b4737dd879127a8db8da8d8a763d8aa49b88e15ff0ef72b91e0fedda59b1319ca9d07eb3ed8ef0a93e262594e2d14a848653b1b91ec0b1 (by decide +kernel)
  have h := advance (base := 2747) (i := 800) hp h 0xab8ab9af4ccc302592ddbdbcd5ed8f7265ada6811895d2dc8834ac11a97173a15bd8b15c13397a9783cda6e3d8ab6aa49b89d072f96491e00a0fec9f0f16a527d25c525036 (by decide +kernel)
  have h := advance (base := 2747) (i := 801) hp h 0xab8ab9abaaf4cccddcddb729728dbca76d5ea685ad4b004e6df4acd8f6ef128a7891e15bab6a61a388218ea3ed66140d3e294e168c9f4880bd2132d11021b97a962e53b (by decide +kernel)
  have h := advance (base := 2747) (i := 802) hp h 0xab8ab9abaaf4ccc302ddd971a38a362dc3eda782e08843e2ab69f713d1865c94b815a14c5ac00b0355236864930466a78ea (by decide +kernel)
  have h := advance (base := 2747) (i := 803) hp h 0xab9abaaf4ccc302ddd15c978a432dc1882e05cdb354b875615a14814c (by decide +kernel)
  have h := advance (base := 2747) (i := 804) hp h 0xab9af4ccc302ddda692e0963884aaa30b3e295140959ead64a21391219f796d13dddf5ae73b00b0355236860e54932662bc57e1047b193709882b6626604891fc53c1bd (by decide +kernel)
  have h := advance (base := 2747) (i := 805) hp h 0xab8ab9abaaf4cccdddaaa7532e0961884de03c73f6827a3b3c33db9ec1391835cc4b815a14c5ac14800b73b03582b5239376861040e549357e2662bc (by decide +kernel)
  have h := advance (base := 2747) (i := 806) hp h 0xab8ab9abaaf4cccddda3d2e09639618843c63ddddea69a68aada6ede1a77ab4ad6a6c1398ec1836a75ca4b815a14c5ac00b046035493523686 (by decide +kernel)
  have h := advance (base := 2747) (i := 807) hp h 0xab9abaaf4ccc302ddd15c97aa402dc2e0b3575514814c15a4b81875ce (by decide +kernel)
  have h := advance (base := 2747) (i := 808) hp h 0xab8ab9abaaf4ccc302ddda6938b7c9b35ab2963884a6fa77de37395ae3c600b4ab3dd035119ad65235926864a50e54932660462bc6a757e1049349798f3 (by decide +kernel)
  have h := advance (base := 2747) (i := 809) hp h 0xab8ab9abaaf4cccddd399a3d2e09639629618847ca6e06e33c68863e098ede2aac9f3a7d955a7713ba3a9903c31843dbaa640196b35e139de4a365c94b815a14c1615ac11200b0355236864930465870f32d528c (by decide +kernel)
  have h := advance (base := 2747) (i := 810) hp h 0xab8ab9af4cccdddaa3ab6a93a133c69768ef30e3e003959e00c4a14a25c96df6f12e02e59638847caa7d388a776826416e399049348764756f1d16a57909f313b1849301b22c053928d626 (by decide +kernel)
  have h := advance (base := 2747) (i := 811) hp h 0x1fe1c253e0987ab10357f2802c2 (by decide +kernel)
  have h := advance (base := 2747) (i := 812) hp h 0xab8ab9cccddd9712e02e59628847ca6e0a8b38876e6826416e377449348764789724d1d13e528520496b56f54d6a566079081da82a8e3eb3e0aac956a9498ede796f40d3ed92e1b253962628c2bda903f1 (by decide +kernel)
  have h := advance (base := 2747) (i := 813) hp h 0xab8ab9af4ccc302ddd5047c9b355032e59638846e05ac1193884ad00900b6ef6f16f31286e34e63d708d08c08f61439d6e297697439e73ba6e0356193ed3e299052324d68628549356f0f328d2c357f103932930aa4a7dab6 (by decide +kernel)
  have h := advance (base := 2747) (i := 814) hp h 0xab9af4ccc302ddda8b9b815b2e09627ca52b30b59e4a26f13e5de63c4a7196bde8de9979a94aac3e03eba8ea8281d66073f2f332f7e11d164620448754d (by decide +kernel)
  have h := advance (base := 2747) (i := 815) hp h 0xaf4ddd84a3e04f03c60049322bc7ac28b539626 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section816 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 816, Sat v (unpack (saved i))) :
    ∀ i < 840, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 816) hp h 0xab8ab9abbaf4ccc302ddd2e02e59639629618847ca6e0b353883b86e3a87dea842a69a689728ebaad6826410e54934870ab56f5546a579098994fdeb458aaca77ab2ad6a6f1392661e22bc1bd57e53c1040987b3 (by decide +kernel)
  have h := advance (base := 2747) (i := 817) hp h 0xaf4a69a93ab23c63dd9f0715139aa6183ab45caa6c (by decide +kernel)
  have h := advance (base := 2747) (i := 818) hp h 0xaf43dd3f3a903c33db457 (by decide +kernel)
  have h := advance (base := 2747) (i := 819) hp h 0x1392662bc57e1041e21bd53c0987b1 (by decide +kernel)
  have h := advance (base := 2747) (i := 820) hp h 0xab8ab9af4ddda699728eb68203964149300c48756f6a5790dedab7a76deeaaa9510e50ab98bdefad63e23f69ec3db3c39312bc7ac28b539626 (by decide +kernel)
  have h := advance (base := 2747) (i := 821) hp h 0xab8ab9cccddda7892ca8c30b717a3659e4a14a26df6f31287ca3109ed91a9f0a8e3e98c269268549324d5752856be56f0f69099946434876471d11b253962d7a69bb (by decide +kernel)
  have h := advance (base := 2747) (i := 822) hp h 0xab8ab9cccddd5894a12d96df28d2e08846265637906856a524d56f285 (by decide +kernel)
  have h := advance (base := 2747) (i := 823) hp h 0xab8ab9af4ccc302ddda6c4a14a24a5a166df6ef6f11211282e02e59639628847ca52b30db353885413d36e3647de51d1dec204a99a6e54ddf0660a8c92c1f71b283e53909f9217c429bdf1139715aa8a923f63e2110990df2493682683976994a93a8eaaa (by decide +kernel)
  have h := advance (base := 2747) (i := 824) hp h 0xab8ab9af4ccc302ddd4a14a24a56df6ef6f11211282e02e59639629618847ca52bb35388a76dee6e3de5deca6ea78df0427a90df348748564164361a976774a9324d686aaa285493a8e56f9940f6909 (by decide +kernel)
  have h := advance (base := 2747) (i := 825) hp h 0xab8ab9af4ccc302ddd4a14a24a56ef6f1121128df46df2e0963961b35de5decab747eaa6a77a93a7a7153c6ad63dd (by decide +kernel)
  have h := advance (base := 2747) (i := 826) hp h 0xab8ab9af4ccc302ddd64130b30d7c9541a6d59e9618844854a261a6ef6f31287743fc3d66863deaa449364399a6533b4ab41207ff715aa680113b1645b54ab0461480f6739de9972979a8b43a992a9690ba7a (by decide +kernel)
  have h := advance (base := 2747) (i := 827) hp h 0x53e5391c31b295892da7a (by decide +kernel)
  have h := advance (base := 2747) (i := 828) hp h 0xab8ab9af4ccc302ddd4a14a2df54a56ef6f31283fca293fa3893886e13d66e32e09639629618847ca970aa4a773e13de563ab498c68524d28556f6a50f679028290d12198fdf64876471d120454d660200df70986267ab90310357f2c3a96a7aad6715aa6a8b09f7c628c2d5 (by decide +kernel)
  have h := advance (base := 2747) (i := 829) hp h 0xab8ab9cccddd4a14a2df54a56ef6f31289233fca2915b3896e130e3d62e09618847caaa43deab4df84934956926a48c327a68268368677461a48562d1aa20454d6601f7715aa6a8b992840a7aa9643a979de9 (by decide +kernel)
  have h := advance (base := 2747) (i := 830) hp h 0xab9cccddd4854a14a2df56f16f3a243f3a7d3fa3896e13d82e07ca970aa4541a976471d120454d66020055a234 (by decide +kernel)
  have h := advance (base := 2747) (i := 831) hp h 0xab8ab9cccddd4a14a2df56ef6f16f3a293fa3896e13d62e0884aa4df9a7dab6a97a7892c1281039708570cbdfa61a77424d2856257916a42824952c4580 (by decide +kernel)
  have h := advance (base := 2747) (i := 832) hp h 0xab8ab9abaaf4ccc302ddd4a1df54a54a2a6d6f16f3a293fa3896e130e3d62e0962aa4b35dfb8258ee739a37a3639c6616a765f6a41f479127a6efa7a3eba78a96a633e0a40ab6756915873843a7d148a3a14c15a4b85cb1840d348c5545364f062d4ee2151b06c35754936928c513b (by decide +kernel)
  have h := advance (base := 2747) (i := 833) hp h 0xab9abaaf4ccc302ddd399a3e975a3d753a69a1738a3fd2dc30e3d696359eaa4a774a26f18ee27779127a73914814c15a4b85cb183139ad63dd3dc3f3a3a3c33db9ee40612a8c36924935756bc7a862d5364877e1646 (by decide +kernel)
  have h := advance (base := 2747) (i := 834) hp h 0xab8ab9af4cccddddfc913a69df5a6d4a54a24a16f16f33fca293893883d6aa46e19639618847caa773de6e352b98cdfd9728eb82264176e09203900c5cb18315f4ad5ac48754d66049356f6a5790139ad63dd3dc3f39036265397ac9309333c33fd3db81d7314069ee (by decide +kernel)
  have h := advance (base := 2747) (i := 835) hp h 0xab8cccaa394d2e5a2988332822878c1bb61b53a (by decide +kernel)
  have h := advance (base := 2747) (i := 836) hp h 0xab8ab9af4ccc302dfe5920e32e58b095f34069bdffa71a64ab78b7169a89a761366ec5989a833aa12324aa0a24 (by decide +kernel)
  have h := advance (base := 2747) (i := 837) hp h 0xab8af4ccca6ba69a682e59b3a9ca9895d81566d3926b6a6ea2d1f2e005675661925342692b16317a57a3a29a24aa3aa0ab7 (by decide +kernel)
  have h := advance (base := 2747) (i := 838) hp h 0xcccaa3aa9a29a5b2ae9b16b6 (by decide +kernel)
  have h := advance (base := 2747) (i := 839) hp h 0xab8ab9cccddd56735b30b30e9aa7268d8a11a155ac6a44b30f826b29629826728fe02a64a66a9caa5a1fa579af (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section840 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 840, Sat v (unpack (saved i))) :
    ∀ i < 864, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 840) hp h 0xab8ab9abbcccddddfea8ea888a9a1f3b89af727a155ac4b332033959813616aa66aa5befa578b0162133 (by decide +kernel)
  have h := advance (base := 2747) (i := 841) hp h 0xab8ab9cccdfe88495fa718b7e04ab3a649b1169a1d136428a8b598427ab7a90a89a2433a324 (by decide +kernel)
  have h := advance (base := 2747) (i := 842) hp h 0xab8ab9cccddddfe59e30b30e2e03897268108d8a13a12a1195d8835ac14b65f1f12786a44b14af4895544950f70f55755a45a25a0319a1b316a19312a16e01e030e3e05aa394da8aaa9a29a6f3298b233b77a61b53a1bb22866d9b1a5b162133598 (by decide +kernel)
  have h := advance (base := 2747) (i := 843) hp h 0xab8ab9abbaf4ddd3008a42e03b788381065f48977a61b53a8a81bb42694d (by decide +kernel)
  have h := advance (base := 2747) (i := 844) hp h 0xab8ab9cccddddfe53453653c53992ca8b1f47911c01b2e061f26a495521d1fa192495726a11a29a21a225665ac9e44483294b1693a846ff59c352a97a624641678c413c (by decide +kernel)
  have h := advance (base := 2747) (i := 845) hp h 0xab8ab95666859a98111f1554669e0733ba8a71be0861b78c0e915d388a227876939e4a119a8a4d (by decide +kernel)
  have h := advance (base := 2747) (i := 846) hp h 0xab8ab9cccddd25c68d1922628aa9afa8b56d5349df27609862d631a0527a2b5442a6227d2c572c5815ac4b11677b5106 (by decide +kernel)
  have h := advance (base := 2747) (i := 847) hp h 0xab8cccddddfe9b19c942b2e5a2972ca1d8dd8153928838993283295ac14ba8b2786a41f11f24ad49555457566d6b67a52aea21a8fa3122842de0a8b2e09aa6a4ea9715f35213359c (by decide +kernel)
  have h := advance (base := 2747) (i := 848) hp h 0xab8ab9ddd1901915456479a67268d8a145ac6a44af4951625660ee13a78469378e35d380 (by decide +kernel)
  have h := advance (base := 2747) (i := 849) hp h 0xab8ab9cccddddfe2e595d8832e2a6f9918b2e0c77461b9a6539726810a125ac1f14af55416266813a13359c352a97aae9eba159aa2201b393434c324460a26450 (by decide +kernel)
  have h := advance (base := 2747) (i := 850) hp h 0xab8ab97741929a61f2810 (by decide +kernel)
  have h := advance (base := 2747) (i := 851) hp h 0xab8ab9cccddd30d3897268d82e05ac14b8d42786a42e2e064af0e3098a6fc714959911620f556b13a8d0a147b310458058128f25f3609f6a1b2a72622c49dfa972c5aae9eba159aa79c62f9da2b0461a2b456 (by decide +kernel)
  have h := advance (base := 2747) (i := 852) hp h 0xaf4ccc302ddddfe5926c34976b66b89a62451b031d7da9b46eb6856470954855491eea031f0a05aa1aae9ba6bc7a8a303d5b33 (by decide +kernel)
  have h := advance (base := 2747) (i := 853) hp h 0xab8ab9af4ccc302ddd9a63d3245e0e62f68531d56388495e964e105759142788df9b4916a97aa1aaeb389ba9d48e31dc1fc (by decide +kernel)
  have h := advance (base := 2747) (i := 854) hp h 0xab8ab9af4ccc302ddddfe5922e595d95ea6f429a93a298997de3283293269c3e0ba7aa9d31d9afa5be0de0e534e0f30e9a67826eb24864762d5457a135554be1149549a6a46d02798df9439b43d83d0a97aa1aae9eb9ba8e396cb343dc (by decide +kernel)
  have h := advance (base := 2747) (i := 855) hp h 0xab9ccc3899a63d37da9646477ca541 (by decide +kernel)
  have h := advance (base := 2747) (i := 856) hp h 0xab9cccddd49a3891089439a83d67de9686477ca541 (by decide +kernel)
  have h := advance (base := 2747) (i := 857) hp h 0xab8ab9af4ccc302dfe59d38970513179ae140485638842dc7c99689710689231aa5771db2044f94c654d0206600105ea (by decide +kernel)
  have h := advance (base := 2747) (i := 858) hp h 0xab8ab90485638847c99680689231aa2041db54d4c66605ea0100204f9577 (by decide +kernel)
  have h := advance (base := 2747) (i := 859) hp h 0x1aa7a59c91db3fc5453de0b080571fa8f949109140 (by decide +kernel)
  have h := advance (base := 2747) (i := 860) hp h 0xab9cccddddfe42a9c9a9325a25c68d8cd27d79127a6a58d953662de155a9e1649a8b8e1415b740e179233299682f36e058c (by decide +kernel)
  have h := advance (base := 2747) (i := 861) hp h 0xab9af4ccc302ddddfe7a26b62463895385753b730e49a8a459e0e46922576331915459237de9686472e0 (by decide +kernel)
  have h := advance (base := 2747) (i := 862) hp h 0xab8ab9af4ccc302ddddfe5921192e02e59616e02035ea65f1fa4ab4fd3de58e58c02448999299497601092ce18a931b299a5b5050996a8f4c11630627906a594910949a56656f68528524d (by decide +kernel)
  have h := advance (base := 2747) (i := 863) hp h 0xab8ab9af4ccc302ddddfe5925e57d3e066ee6ec6eb123774685a773e13de4b577f56605b49506b6a48052799089052f7988352a97aa6a8b36c2f6907 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section864 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 864, Sat v (unpack (saved i))) :
    ∀ i < 888, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 864) hp h 0xab8ab9ddd49549a3896a49a88da8d99433179a9108aa60b0a8b36c805 (by decide +kernel)
  have h := advance (base := 2747) (i := 865) hp h 0xab8ab9af4ccc3029b142b92de1885842a389e1341641da933b779aa8aa1b5382b863319154524650ee191aa7a52047623fc54d6601f71a97c6840e1a8837c950964277577fe1b64731a352a97e1c5665756b16b39a9317aa6a8b6db36c0e7788 (by decide +kernel)
  have h := advance (base := 2747) (i := 866) hp h 0xab902f0660174e608d (by decide +kernel)
  have h := advance (base := 2747) (i := 867) hp h 0xab9ccc38930e61883f54f6601fa1b253961b62d7757822486975d650ae1e7c66db0e78c978c36c378317366a1a (by decide +kernel)
  have h := advance (base := 2747) (i := 868) hp h 0xab8ab9cccddd77578277f77e34d566a8b685695352a96a97e12aa63889a9727a175ac3644ad37815d78c0e9 (by decide +kernel)
  have h := advance (base := 2747) (i := 869) hp h 0xab8ab9af4ccc302ddddfe5922e08a9389e1342b92d42a1188832e296860330e41641da93a8a84e762a1b31a993556096497566e1fa8be2061b5391b221d1fa6694f00c36609a901c4b50a4aa601505b545a970887f54e3 (by decide +kernel)
  have h := advance (base := 2747) (i := 870) hp h 0xab961b5391b21fa66007703f (by decide +kernel)
  have h := advance (base := 2747) (i := 871) hp h 0xab8ab9af4ccc302ddddfe5929b192de18e1de0685842aa937a2e2177489924d3fc2850e00e449a56f6a527b90b5fae228837ca5416471d120454d660e1a (by decide +kernel)
  have h := advance (base := 2747) (i := 872) hp h 0xab8ab9cccddde06e12389388e1330ea9d92d41642b41da8aa1be18e23534775782e1d62f62d27a2482a76a427b2e031a2c049590b883a93566695e1fa8b77f352a97aa69a9727a175ac3644ad37815d78c0e9 (by decide +kernel)
  have h := advance (base := 2747) (i := 873) hp h 0xab8ab9af4ccc302ddddfe5928837751192e02e57ca6e0503b35685e1354158e58ca6f563647972a8e49a7da1d193d99420410854d15b6605041f797983e43aa78 (by decide +kernel)
  have h := advance (base := 2747) (i := 874) hp h 0xab8ab9af4ccc302ddddfe49549a38995d2dc7c99686a47569713d63fc2798db8e90579433e29082001081ee15b5496420b02f734d59b1317eb1da0690a95f24ca14b011503028 (by decide +kernel)
  have h := advance (base := 2747) (i := 875) hp h 0xab8ab9abbaf4ccc302ddddfe30030bb357c996859e9153fa1234b5e265755666c38b31b01ee54964d7eb5e725c06827d0486a5 (by decide +kernel)
  have h := advance (base := 2747) (i := 876) hp h 0xab8ab9af4ddd56f56657fa6d6a58ae2c3aa38d47909cb9c77eba13a6f02ba783d3a0351c37bab643a44b65fa527b246748953962628d83d74b20b14c1ec14b5490a9 (by decide +kernel)
  have h := advance (base := 2747) (i := 877) hp h 0xab8ab9abaddd8ae14c14d7290b572c65f1fa1b22c0a7a9cb7eb4b5a77041661539a033ee74b82141228d8ef6267906a58e90f22000a91ee549 (by decide +kernel)
  have h := advance (base := 2747) (i := 878) hp h 0xab8ab9abbaf4ccc302ddddfe59230030bb356ee6ece06e24a96534a8e77512f7829153cda773e0a036852484b862d5c9e258847c996491f1aa20454d66025763350ee27a938ef1867ab6cae284956a42799081614ad5ace2977c1913485452f7642 (by decide +kernel)
  have h := advance (base := 2747) (i := 879) hp h 0xab8ab9ddd77e34d31aa1b8db6a44955666999f6 (by decide +kernel)
  have h := advance (base := 2747) (i := 880) hp h 0xab8ab9af4cccddd78f8d027427928d2a78d42786a46b3c714953e0aaca77ab283da691f365f48953462d6a1566b57aa19b46b87a1a1f27d25c7eb74b14c14b0a95491eca5220b (by decide +kernel)
  have h := advance (base := 2747) (i := 881) hp h 0xab8ab9ddd8d42786a4790485389495626e24575a9627d75625c33e9c77eb788a99ab69cb44b467a1b37be2c56b0e91734b50570695da4c04ca19b (by decide +kernel)
  have h := advance (base := 2747) (i := 882) hp h 0x5750484f90684ca010020 (by decide +kernel)
  have h := advance (base := 2747) (i := 883) hp h 0xab8ab9ddddfee13534e24a96a03ab2e2a2e095d7c9964e2b3cd93d91591fe2d27a6a58db62d31a34d59b3189c31aa20454d6608e95ea2001ee549e2e49a10815b1317eb0a914b0f25038f4504 (by decide +kernel)
  have h := advance (base := 2747) (i := 884) hp h 0xab8ab9cccddd49549a6a48d88e13d89b89436d0444a99ab6aa19b48df (by decide +kernel)
  have h := advance (base := 2747) (i := 885) hp h 0xab8ab9ccc6a456fa6f8d80465ac72e9b48f4978a6eab6aa1b57 (by decide +kernel)
  have h := advance (base := 2747) (i := 886) hp h 0xab8ab9cccddd30d3897268108d8a1314b65f2786a4aa3489c71495a2953479c62fe2b0e356b2742ae (by decide +kernel)
  have h := advance (base := 2747) (i := 887) hp h 0xdddab6a6ea99c85 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section888 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 888, Sat v (unpack (saved i))) :
    ∀ i < 912, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 888) hp h 0xab8ab9af4ccc302ddd775534784e24a96a81a8e9efa03a16e2f2e5a1f95d95e2dc31f9af3cde30e316a52787905756be2a35839b3788e323d86d5e33b57aa19b472e5ac4ad6b87a162d2489a6a4944b15d4670e9a1b56b2a7274 (by decide +kernel)
  have h := advance (base := 2747) (i := 889) hp h 0xab8ab9af4cccddddfe2e5a1da68e068839b18950e461b68549a5399a69a77b2a49aa157f9b472e5ac14b4ad0e315d8a910313192f59b44b34d46731aa1b (by decide +kernel)
  have h := advance (base := 2747) (i := 890) hp h 0xab8ab9af4ccc302ddddfe5925ac11914b3884ad9640e315d8a910313159b34d0b665f1fa4891db54592f3ee4126fe1d764731aa1b44b467 (by decide +kernel)
  have h := advance (base := 2747) (i := 891) hp h 0xab8ab9af4ccc302ddddfe5928832786a47901192e02e57ca6e04957264fd8e08dc58e58c02457557f3d66ba3d397697202d51127b974930a901b21031d164754148c0d086986e90ba93992ab7a8b (by decide +kernel)
  have h := advance (base := 2747) (i := 892) hp h 0xab8ab9ddddfe8a938988476f61b95d9646032f653984334c34455459b8b2930131a6f1b2173a8e21d1fa4b575e4f066005b01c0880154e2 (by decide +kernel)
  have h := advance (base := 2747) (i := 893) hp h 0xab8ab953453953ee13e24958a031c3a9647e78fa8b43a56b5367917b257f444aa18d43cd843554e3614c7283e074ae37e3819268d1f29cc66054d824 (by decide +kernel)
  have h := advance (base := 2747) (i := 894) hp h 0xab9af4ccc302dfe592e24a03a9647e78f43aa8b56be35e3961b8852e06e068558c89789924d976a7d285a9356f3fa6a56fe2552c3e37 (by decide +kernel)
  have h := advance (base := 2747) (i := 895) hp h 0xab9af4ccc302dfe2e02e56e003c43ab35647e1358e58ca6f1d1a99972a8e20499454d83e6601f7 (by decide +kernel)
  have h := advance (base := 2747) (i := 896) hp h 0xab8ab9af4ccc302dfe592e13a9992c9c742868d43b8b070d59c7f5545e3b1188830a461b6605391fa1b2 (by decide +kernel)
  have h := advance (base := 2747) (i := 897) hp h 0xccce24a96a8ea0378f56be3aab6e3ca1f9af895a996859a6 (by decide +kernel)
  have h := advance (base := 2747) (i := 898) hp h 0xab8ab9cccddddfe49549a6a47918d818d30e54159e0e4092 (by decide +kernel)
  have h := advance (base := 2747) (i := 899) hp h 0xab8ab9abbccce06e24a03aa9a167173b8958e3478fe3e56be3d30d389726810a132e014b1f1aa38830e3554a2961b66853e8a63291c3223a1ba8a33b (by decide +kernel)
  have h := advance (base := 2747) (i := 900) hp h 0xab8ab9af4cccddddfe49ae06a6ba6aa69a685669e49b1ab2a9830e69339272ca13a305acaa34b1a6da298ad89970568859c32f352a97a6216713c4488c4464 (by decide +kernel)
  have h := advance (base := 2747) (i := 901) hp h 0xab9af4cccdfea6d453a69a132e19a78ad9339b1ab270534145539259c2f5a30a5032f9aa352a17a15a9746245baa1a3193040334432c (by decide +kernel)
  have h := advance (base := 2747) (i := 902) hp h 0xab8ab9af4cccdfe6852e5a699a895d9b1ab2a6f392a3068832fe419329553482d61c059a1bd70120a41da50a8a9aaa1b669223 (by decide +kernel)
  have h := advance (base := 2747) (i := 903) hp h 0xab8ab9abbaf4ccc302ddddfe592a699b1ab272c5ac4ad0b9392a30e40a67a118a4e4289989e88ea2912b6eb93215f3c6a503dd (by decide +kernel)
  have h := advance (base := 2747) (i := 904) hp h 0xaf4ccc302dfe592932955a693c62d6ab23dd1bda501fc9882f5a3034189e8ab6f7a6c401ab4aa6 (by decide +kernel)
  have h := advance (base := 2747) (i := 905) hp h 0xab9af4ccc302dfe5926eb68520454de3f897660a69972ab258c6e0e44a6d3fc8ad9333417ec3fd2e92f5545a30a5064789e3dd6f73f3404ab49303c33dbaa8aa64114006fd7e4 (by decide +kernel)
  have h := advance (base := 2747) (i := 906) hp h 0xab9af4dfea6da69a132e12e09a78adab270534159c2e92f5a30a5032f9aa352a17a15a97aa1453933455462a3193034432c45b403 (by decide +kernel)
  have h := advance (base := 2747) (i := 907) hp h 0xab8ab9af4ddddfee06e3f842a69972822554ab258c54d6e066095d8837c91f2a6f61b76f18d1928b253c5397917ac6a44955660e4e433898e01fa3b73d68a4e4588e778e46a939552d61bd1fca301c032f34859a70113341da8aa1b8aba6cab42236699aa9a9a50aa615f9ba4ad7315ac (by decide +kernel)
  have h := advance (base := 2747) (i := 908) hp h 0xab8ab9af4ccc302ddddfeaa3a9303c8aea133c634830e3dd3638d99616a42dc4952ee566e47695782 (by decide +kernel)
  have h := advance (base := 2747) (i := 909) hp h 0xab8ab9af4ccc302ddddfe59264a7de3fca293897d36eb6853de5664956a4279905 (by decide +kernel)
  have h := advance (base := 2747) (i := 910) hp h 0xab8ab9cccddd77577c7c933f3417ec2e9545a306422f5a50e48e497e26479aa8d9a176a449556669b78c328a2938930e782695378364 (by decide +kernel)
  have h := advance (base := 2747) (i := 911) hp h 0xab8ab9af4ccc302ddddfe59238927979a8e03d6455462a312b563109b1249ab81165f48953a (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section912 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 912, Sat v (unpack (saved i))) :
    ∀ i < 936, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 912) hp h 0xab8ab9af4ccc302ddddfe5926eb38b7278d9a17913a6914b6a47909b10984956267af5756b66b16c75812c52d063ce4ba297a56312b5a31462d28a119a8455 (by decide +kernel)
  have h := advance (base := 2747) (i := 913) hp h 0xab8af4cccddd913a699b172c8dd14b6a40984957af5752bc6b62a462da297a5 (by decide +kernel)
  have h := advance (base := 2747) (i := 914) hp h 0x28b2a4a5162d7a840b6bf (by decide +kernel)
  have h := advance (base := 2747) (i := 915) hp h 0xab8ab9af4ddd26d2bc27914a9139f827724261b2439fc2bf7af09814b14d4b5057a51988aa6a052760635dc (by decide +kernel)
  have h := advance (base := 2747) (i := 916) hp h 0xab8ab9af456f9136a5575790626e4f28b38da30e4e (by decide +kernel)
  have h := advance (base := 2747) (i := 917) hp h 0xab8ab9af4ddda6da69a687388eb8aa485ab224288495fa6a7ef9d23469df3d2347e4c3de78ce4d9689663fde5049549a6a40f20a954752803800c5cb1831099483dd3f39cc3c33db9459f81e71fc8e3404946 (by decide +kernel)
  have h := advance (base := 2747) (i := 918) hp h 0xab8ab9abaaf4ccc302ddddfe5926a47912798d928a0f156f49a10912b1337f29d80f20a95471e720a31fa7a8dd1a154d6600b91fc1fa15a4ad8e31db4b85ac9ba9c95031830275ca508a6c3c33c63db3ddaa6aaaab4 (by decide +kernel)
  have h := advance (base := 2747) (i := 919) hp h 0xab8ab9abbcccddda16aaaa509485347752423b888441d95ea8aa1b14ae524956a509366079062624328b98825f26d7f256978a0e368514b31a14d3734b5ab4057aa60699d43c97311fc1e74c85d84c0 (by decide +kernel)
  have h := advance (base := 2747) (i := 920) hp h 0xab8ab9af4ddddfee47534e3f913a698227388eb972ab254d58c6606e095de4aa6f8aa59ae51a939ff3c636daa3a13e533dd38b7278d9a3014b6a40e34955755696b127079a2b3631 (by decide +kernel)
  have h := advance (base := 2747) (i := 921) hp h 0x83a3de3d29df26228d529 (by decide +kernel)
  have h := advance (base := 2747) (i := 922) hp h 0xab8ab9af4cccddddfe279e542786a400448927749565f2421f31f48108138844f0a7795f83d24398828d26259d28b9df3d23d98369828460c10e356b56d569274276270a03a059ffaa6aa19b48178e096484ea7a0c51319c9a6826d9f8 (by decide +kernel)
  have h := advance (base := 2747) (i := 923) hp h 0xab8ab9af4ccc9d05088ad9b127872618372c2770d10c78e02423d63fc84e884aa466eab28728523dd96c3f37314048703db3c39cc (by decide +kernel)
  have h := advance (base := 2747) (i := 924) hp h 0xab8ab9af4ddd913a697388aa14d7275036a4e54ab24b549548c48904157565f027e573c6a6d3dd9ff2702828208720d11012b3408 (by decide +kernel)
  have h := advance (base := 2747) (i := 925) hp h 0xab8ab9af4ccc302ddd3c6a6d2787287263e09b827772f2428842dc9649669713d3e5448c8ae9c7a99ab6873a7d0d31849ce474 (by decide +kernel)
  have h := advance (base := 2747) (i := 926) hp h 0xab8ab9af4ccc302ddd8a99c99c7278726245a7aaae2772428849648179b4aa19a7b38774 (by decide +kernel)
  have h := advance (base := 2747) (i := 927) hp h 0xab8ab9af4ccc302ddddfe6a414d726245e544954b548c48904165f56d56be585c9e59a938cd3269c3820282276274262a05a0359de5a1310d00c586e84e9a88e07748178159b49afaa1aaeb38 (by decide +kernel)
  have h := advance (base := 2747) (i := 928) hp h 0xab8ab9af4ccc3020e324514b6857262e09a695d68f68d0c18428439c79d4a99 (by decide +kernel)
  have h := advance (base := 2747) (i := 929) hp h 0xab8ab9abaddd6a7495e5448948565f6251f31f4811813791a7783d24288495f0044f0527e5ce55569e560f315a4ad4b85ace5b (by decide +kernel)
  have h := advance (base := 2747) (i := 930) hp h 0xccc0e90d021c86e84e9a8899685 (by decide +kernel)
  have h := advance (base := 2747) (i := 931) hp h 0x9882f6aa6a8b36c (by decide +kernel)
  have h := advance (base := 2747) (i := 932) hp h 0xab8ab9ddddfe1036a44ab14c14d72872615b154e54e5d4954b58e003c48c4894850415803d63fc84e3fae5e0ba65f61d86e3e166c83ca7a8c90f65b082067a90b2822c4a97e5faa176f8857ca6e064158e90d2f336399a5b51640d3873459a8b992 (by decide +kernel)
  have h := advance (base := 2747) (i := 933) hp h 0xab8ab9af4ccc302ddd0c50d084e86e8999a877461f78a4855545418421f17ca2dc2e2968971817e549b4a603732fa (by decide +kernel)
  have h := advance (base := 2747) (i := 934) hp h 0xab8ab9af4ccc302dfe5926a4729154a6de5d8e08ad13159b2bb3fa6fee60a9634d2c331a255685 (by decide +kernel)
  have h := advance (base := 2747) (i := 935) hp h 0xab8ab9ddddfe6a414c14d729727726503e06e54e5d4954b5a7703c48c4850410bae5e61de6183d15b13115450459b8e03fc84e3de66c718e6257f10392d92ca7aa78a9693434d9792f758c76f6e0885 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section936 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 936, Sat v (unpack (saved i))) :
    ∀ i < 960, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 936) hp h 0xab8ab9cccddddfe8a914c729e54a7703c48c4894850ba65f61d83de639b8a938193482f776f8857ca641976 (by decide +kernel)
  have h := advance (base := 2747) (i := 937) hp h 0xab8ab9af4ccc302ddddfe14de544b5b0e48c48504161de64a69972ab258ca6f6e08b288376f2f534159a8ad1333c60d10c785296c73140186f988 (by decide +kernel)
  have h := advance (base := 2747) (i := 938) hp h 0xab9af4cccddd14c727e5448c0bae6583a8399ab3de3dd6853c6899a933fc (by decide +kernel)
  have h := advance (base := 2747) (i := 939) hp h 0xaf4ccc8388399a93dd6853c6899a933fc83a3de (by decide +kernel)
  have h := advance (base := 2747) (i := 940) hp h 0xab8ab9af4ccc302ddddfe592a6de5414c8ad03c48c4895ac11965f00b1f31f481081181281301ca774f083de672f774715f2f512b341e5ee6113159b34da9659c352a97aa69ba81c96c40a3e13d983c836e5f982aa19b4817964a7a8c9 (by decide +kernel)
  have h := advance (base := 2747) (i := 941) hp h 0xab8ab9abaaf4ccc302ddddfe5926a7495e06e5448948565f6251f3810811813791e5d566a77b0e3b78a412f4b8e665ac1194ad11811b83d1612f7e6715fe68a931863485c959aa69133ab28b2a6f (by decide +kernel)
  have h := advance (base := 2747) (i := 942) hp h 0xab92e088477461a (by decide +kernel)
  have h := advance (base := 2747) (i := 943) hp h 0xab8ab9abaaf4ccc302ddddfe5929c78a933d39c6a79ff245e546a400248c48579127a8d8e6a95e8f29d434aa99a78aae9a69649dc1243d009b3d84c286ec3a0d0154 (by decide +kernel)
  have h := advance (base := 2747) (i := 944) hp h 0xab8ab9af4ccc302ddd1312dc7c97262ee95e0b50c584e8999688178159b49b19afab3e54e6948c6a40d079186e18d3d89a83d0685a97aa1aaeb38 (by decide +kernel)
  have h := advance (base := 2747) (i := 945) hp h 0xaf4ccc302dddb38aae (by decide +kernel)
  have h := advance (base := 2747) (i := 946) hp h 0xccc8178159b49afaa1e6d (by decide +kernel)
  have h := advance (base := 2747) (i := 947) hp h 0xab8ab9abaaf4ccc302ddddfe592a6f4af6ec1182dc2e26a797a9716a4e6be547914856278ace6c11a5af8f7a97e6e966968a7d3fc9973e190fa921640d3874 (by decide +kernel)
  have h := advance (base := 2747) (i := 948) hp h 0xab8ab9af4ccc302ddddfe4ab14d726503b35e54e694b548c4894856a404165f7916258ef8eba9362728591024de6a6857742e261d61f2fa8cd5b5e6fa963cd34d3d859b86e0d015b131504e6b (by decide +kernel)
  have h := advance (base := 2747) (i := 949) hp h 0xab8ab9af4ccc302ddddfe592124e70e54e695ac1190024894856a44ad00b7c965f09b79127a74702c18d4c2c3a62550f775a978eb62e685aa6a8b91e9648179b4aa1e6d (by decide +kernel)
  have h := advance (base := 2747) (i := 950) hp h 0xab8ab9af4ccc302ddddfe5925ac11966000b03e02c485c3aa97aa6a8b50faa19b481796491e62e (by decide +kernel)
  have h := advance (base := 2747) (i := 951) hp h 0xab8ab9ddddfee69e546a448c4894857918db8da8d98d865f6258ebe712e09ac9a89a731a9a97c900227a18d8ef61fa9394386e0d015b8cd63a4c2e724ab14d5034b55041549649685afe6b13159b34d76205a8f7a96a7a5d5a97aa6873a8b0d318b (by decide +kernel)
  have h := advance (base := 2747) (i := 952) hp h 0xab8ab9af4ccc302ddddfe592e696a47912798d9e739029a9e54485e705ac28a12409b00b51302c (by decide +kernel)
  have h := advance (base := 2747) (i := 953) hp h 0xab8ab9af4ccc302dfe592ab3a82aaa14c9b13dd72411981596696c3f381c3c93e5427a8ba90ab7 (by decide +kernel)
  have h := advance (base := 2747) (i := 954) hp h 0xa8c5d440518c3e20d4876 (by decide +kernel)
  have h := advance (base := 2747) (i := 955) hp h 0xab8ab9af4ccc302ddddfe5923893885ac1194ad11896496815d11b3eb75e3d63e005aaa4aac83be762f6a78a9434c59b1319ca9d03ed1863e20d4876 (by decide +kernel)
  have h := advance (base := 2747) (i := 956) hp h 0xab8ab9abbaf4ccc302ddddfe5921f366081081181281330030bb355ac11903e3b859e4ad48c48512f1234b84b55c9e75a88a8e83915f12b9bf81e96ae778158198959b8774aa461d3d83cd4029d88b1a94ab59b4817 (by decide +kernel)
  have h := advance (base := 2747) (i := 957) hp h 0xab8ab9af4ccc302ddddfe592aada7614c0b9dee5ac11965f03eaaa95d81081348ca6e30e59e12f4b85cd83915f2f51833415cc59a3c71333e29d88761880d4 (by decide +kernel)
  have h := advance (base := 2747) (i := 958) hp h 0xab8ab9abbaf4ccc302ddddfe592811812e74e063007255ac1193b8123a714ad11816b11b4b85cf1f3e78a69a689b1815966e79ab7aaca873e03c618518315f838 (by decide +kernel)
  have h := advance (base := 2747) (i := 959) hp h 0xab8ab9abbaf4ccc302ddddfe592ab7aac14c1236ec6eb3e01194b53b83c6883041a8718518315fa4f9022796a449546f47b9d09328aa7ac56653968561b775 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section960 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 960, Sat v (unpack (saved i))) :
    ∀ i < 984, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 960) hp h 0xab8ab9af4ccc302ddddfe3f330bb358977dc22659e7742486471234b53d09dc66e04153454154554962d7ca1ec7a3966a01a6e34a1dc2248dd6b62786a4575495 (by decide +kernel)
  have h := advance (base := 2747) (i := 961) hp h 0xab8af4ccc302ddd9b48977a3a6c77462de6a5344e82dc9664894f097365f66ce7a72c (by decide +kernel)
  have h := advance (base := 2747) (i := 962) hp h 0xab8ab9af4ccc302ddddfe592a4e65f1f130d6ee6eb3db48938d3c3554a2da9066d84891ae7c3d83ddaa4aaa9b83aba553e29042796a44955756b6e7da243f61fa9ce9311b253961b62d7757a66856be5663e98aaa8e (by decide +kernel)
  have h := advance (base := 2747) (i := 963) hp h 0xab8af4ccc302ddddfe842913a69a68b35e74e0665f9b14890b9554e7baada6ee7e15f98a2f520aaaa3419fa59a1e71335477f10a9 (by decide +kernel)
  have h := advance (base := 2747) (i := 964) hp h 0x76005a5c0a78a8caa8a923f63e2a551615d418c (by decide +kernel)
  have h := advance (base := 2747) (i := 965) hp h 0xab8ab9af4ccc302ddddfe59220a30b30db356ee42714c59e1191231184b511b04198aaaaa8e747e808977dc96677424864753462d5457a31dc9d83cd3d8aa49b88e16ba2786a4575495 (by decide +kernel)
  have h := advance (base := 2747) (i := 966) hp h 0xab8ddd8e56be2786a4575495 (by decide +kernel)
  have h := advance (base := 2747) (i := 967) hp h 0xcccab33e79bf31d (by decide +kernel)
  have h := advance (base := 2747) (i := 968) hp h 0xab8ab9af4ccc302ddddfe5928976eb65f88477424848996653462d38da2d7a37a6e82e839b16b68dd2786a4575495 (by decide +kernel)
  have h := advance (base := 2747) (i := 969) hp h 0xab8ab9af4ccc302ddddfe592a6e6ee6ec88465f1f1427a761184890b9554a9011b6ebe81e84a24dee3889641faaaa15da78a8ea8c9c792ce831db1b25455390b061b8037758ca37068525a2f7566a554953e26a44058e596a (by decide +kernel)
  have h := advance (base := 2747) (i := 970) hp h 0xab8ab9abbcccddddfe89589914c3893d75ac30eaa403e59e6601fa88e12316b4b85c977561b5391b292e9323ed1863e2161a55 (by decide +kernel)
  have h := advance (base := 2747) (i := 971) hp h 0xab8ab9af4ccc302ddddfe592a2d5328e330b30d6ee388a66a61a9403b6a415dbe300c4955c9e866855668b159b1319d09ca1863ed1613e2a55 (by decide +kernel)
  have h := advance (base := 2747) (i := 972) hp h 0xab9af4ccc302dfe59216114c3ae1861193ad9d011813111b59b2f634c (by decide +kernel)
  have h := advance (base := 2747) (i := 973) hp h 0xab8ab9abbaf4ccc302ddddfe592a1d5ac11930b65fa643881fa4ad1188837c959e489a8e15d11b12375e16b4b505b4b85c96eee87e88a553e23ed9ca1db13154559b64734c2f6734859073a8f5e54c54d1a5340c40f6fc1d5231 (by decide +kernel)
  have h := advance (base := 2747) (i := 974) hp h 0xab8af4ccc302ddddfe5925ac119b356ec65f4b34b14ad118883a7648911e11d99d30b30de85a8ba94a61a7f458be3aaa9b899c914e898959647748e15346a449557524862d6ba7a1 (by decide +kernel)
  have h := advance (base := 2747) (i := 975) hp h 0xcccddd9b17dae83647a829d8e061234b522466c0415451dc (by decide +kernel)
  have h := advance (base := 2747) (i := 976) hp h 0xab8abbaf4ccc302ddddfe592b356ec7255ac11914be74e06a714ad11888312311b16b4b8e7a65f1f14895547245cfe7fe8aab5ab7aac9b4a8b3e03e53cd6f766fe8ba1d3eb1faa8e9c9a821db7e2545647 (by decide +kernel)
  have h := advance (base := 2747) (i := 977) hp h 0xab8ab9abbddddfe4ad03e6601f15546690c39aaaaaa8ea1f1fa66b31a9ae370a555a51611438090b05451db9d01865c94b816b (by decide +kernel)
  have h := advance (base := 2747) (i := 978) hp h 0xddd8261860325c900c (by decide +kernel)
  have h := advance (base := 2747) (i := 979) hp h 0xab8ab9af4ccc302ddddfe5923893885ac119e74e8c9a84ad2e2aa415de8d48c48965f51c8118128139aa9ac3179aeaaaaac876a8e0d4e8381e96ae8e9d013159b34ca94a78991e7684100e034 (by decide +kernel)
  have h := advance (base := 2747) (i := 980) hp h 0xab8ab9ddde74e8ce8fa1fa8eaaa9aa81166965f1f1489554 (by decide +kernel)
  have h := advance (base := 2747) (i := 981) hp h 0xab8ab9abaaf4ccc302ddddfe5921613ae1f414ca6665f1196614891183ad61646844aa1121d11b2f72f62be825e8c9a79a8aa49d03441dba905453735a71438090b015d3a8 (by decide +kernel)
  have h := advance (base := 2747) (i := 982) hp h 0xab8ab9cccddd9af3d33898108d8a2265f1f26a49e448949569356619253463b93b (by decide +kernel)
  have h := advance (base := 2747) (i := 983) hp h 0xab8ab9af4ccc302ddddfe5923842e572c1f4e74e06118e8c65faaaa6411e4899aa1698d913e2786a44950f7575296a22a1d6b6428427a8bab7a9099d373a243b61672d95a71432ac13c9f2a195892a511258510ee91a559ae8c67c3179e92a119a821d173aa41db8095450b0 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section984 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 984, Sat v (unpack (saved i))) :
    ∀ i < 1008, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 984) hp h 0xab8ab9af4ccc302ddddfe5929b1a8e2e12e01f45acaaaa6411895d88365f4b34b14ad0099aa4898d9a156a44950f729692d9c998a11d4e72fde933891fa30e9a81db1b2aa454553961b78238815d0b080927025a78a5663736959ebab7a6ea90427 (by decide +kernel)
  have h := advance (base := 2747) (i := 985) hp h 0xab8ab9cccddd9af9c7a8ca3614c95d8831dba1faa8e8c5453894830b030eaad803a6e37042731aa92a1b92c1b253961b7828ca25a78a3758db6a4495566699367 (by decide +kernel)
  have h := advance (base := 2747) (i := 986) hp h 0xdfe16a2ff3701435a5 (by decide +kernel)
  have h := advance (base := 2747) (i := 987) hp h 0xab8ab9ddddfe1db13188371154559b0b0809e96a66a9434c8b13178daa196a49f246349544956669778261b53992e1b2 (by decide +kernel)
  have h := advance (base := 2747) (i := 988) hp h 0xab9a011ec222a19463 (by decide +kernel)
  have h := advance (base := 2747) (i := 989) hp h 0xab8ab9af4ccc302ddddfe592e74e065ac11914be8c4b34ad11811ee90e941f465f489a1f9681fa3893d33d6447a49aa4a1615d9a9e95a78e979d09ca7eb4490a9549e98aaca669ac16a53018603b5c900c (by decide +kernel)
  have h := advance (base := 2747) (i := 990) hp h 0xdfe59a9d01368b71925340987b810757e2c0 (by decide +kernel)
  have h := advance (base := 2747) (i := 991) hp h 0xab8ab9af4dddaad913aaca669ac16a81265f1f2489a98a117119a8aa42ff8da6a44955756b30f8298e9a8aa5663489322bc7ac2a4539a1561b7826959eb (by decide +kernel)
  have h := advance (base := 2747) (i := 992) hp h 0xab8ab9af4ccc302ddddfea89a769b12e07282dc3aea559f2a7f4599aa8d9a156a441c49570159a2eee06e998aa56633a6978c613e169a64a9ca1132c64a7d3 (by decide +kernel)
  have h := advance (base := 2747) (i := 993) hp h 0x78278a695373363 (by decide +kernel)
  have h := advance (base := 2747) (i := 994) hp h 0xab8ab9af4ccc302ddda1188430e2dc2ee4479b184952f72781103b5ace8ce9965f00c4b19a84895caaa49a7e9d61b5397ac93145145fa64169186932 (by decide +kernel)
  have h := advance (base := 2747) (i := 995) hp h 0xab8ab9af4ddd7ec3418aa8425542e1883a665452f52e9a4ea2d9a98d9a166696a449556633f70569b12ee9ca19317344a90e9ea9ca6416913e44a9e46938c6468 (by decide +kernel)
  have h := advance (base := 2747) (i := 996) hp h 0xab8ab9af4ddd3d352e7268108d8a1203b72514b65f1f26a4aa000ca714894950f7a6c5caa9ca641692961868ad1925340987b81073425809dc2c4 (by decide +kernel)
  have h := advance (base := 2747) (i := 997) hp h 0xab8ab9ddd45948ca763d83dd72838b8d9a1514ba2d6a44955756b1a8944f9e579a41741c7018a41925340987aa6c557e6312b12bd (by decide +kernel)
  have h := advance (base := 2747) (i := 998) hp h 0xab9abbaf49fa9a61e7a6720aa4e9a9a1645f9c56692221e99fda6c9ce451 (by decide +kernel)
  have h := advance (base := 2747) (i := 999) hp h 0xab8ab9abbddd300e749a8a662e0aa47e60a954795fa71ea2aaaa649aa1698d96a44950f7e9a296 (by decide +kernel)
  have h := advance (base := 2747) (i := 1000) hp h 0xab8ab9af4dddaaa9d03c63dd8d96a4495a640f7296169e9a (by decide +kernel)
  have h := advance (base := 2747) (i := 1001) hp h 0xab8ab9abbaf4ccc302ddddfe592e74e0611895d4b34b14ad842913a69822ab7a6e11e55454d6600b91f2a6b99d66de9f59aea0711a67a119a8aa4ea49d09fa3c621c55bea1a19ea3701a88a169a9a4e20a1e75470a97f113315f (by decide +kernel)
  have h := advance (base := 2747) (i := 1002) hp h 0xab8ab9af4ccc302ddddfe5927255ac11914be8ce74e06a714b311895d11ee99a68822883e9ba6e2e1ea548c48965f8119a99aa86fa4eaaa0d12f534159a1339d851c8139ae8760d41885cd00c032 (by decide +kernel)
  have h := advance (base := 2747) (i := 1003) hp h 0xab8ab9ccca60aa41651072e595d3cd3d88d86a40f529357f2c3 (by decide +kernel)
  have h := advance (base := 2747) (i := 1004) hp h 0xab8ab9abaaf4ccc302ddddfe59238a52e7268108d8a13a1239903b7255ac11914b65f1f11f26a4e74e8cea600ca714b34af95d4894959a99aa9b1964554a698a97eb5c91920a95345490987b8ea79b89d0452a2a67018645c45416aa66aa0a242261eca01a6e459a95a194659ad (by decide +kernel)
  have h := advance (base := 2747) (i := 1005) hp h 0xab8af4cccddd9aa9b19af4b34adaaaa699ca33d9d8ea89a89a6aa4a999b89d043a81984365f4895495546705f144953103b00c5c918616116aa55a669ae5f0e98 (by decide +kernel)
  have h := advance (base := 2747) (i := 1006) hp h 0xab9af4cccddd4b34af9b19afe83a69a827eb0a9ea9a16a159ef13a16217aa573b2aa5a60a669b816a17f (by decide +kernel)
  have h := advance (base := 2747) (i := 1007) hp h 0xab8ab9cccddd727a159b19af5ace834b34afa82a169ef13a1623b2a609b817a17f16aa66a57aa5 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1008 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1008, Sat v (unpack (saved i))) :
    ∀ i < 1032, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 1008) hp h 0xab8ab9abaaf4ccc302ddddfe59238a726810a13a129b848c39911914b1f1ea695d554964a6e670a2aa01a86aa0a2432434c59b2261ec5490a96ff7e8 (by decide +kernel)
  have h := advance (base := 2747) (i := 1009) hp h 0xab8ab9af4ccc3029b814c2dc2eeea69648191f1554670161a5516a5f19aea66a945f0eac9a621de97a4915d (by decide +kernel)
  have h := advance (base := 2747) (i := 1010) hp h 0xcccdfe30e9a659e17321de97 (by decide +kernel)
  have h := advance (base := 2747) (i := 1011) hp h 0xab8ab9af4cccddd49a9b19649b8a69819a2a1f2ead13e17f5c04b510e0c3eaea133d7a1b9ea9447c38c669356619253463b (by decide +kernel)
  have h := advance (base := 2747) (i := 1012) hp h 0xab8ab9abbcccddd9b83b89aa9b13e99a99af81965f1f148955467121fa2a8e12786a449557555d6be2a3583eafbefa994599a6a19a139ad45245445c465a95 (by decide +kernel)
  have h := advance (base := 2747) (i := 1013) hp h 0xab8af4ccc302ddddfe5924af4aba6e1657251192dc2e29782fa20637e2a1887999a6d825e74e06e8cea6aa49a89b1c71eab2a400c5cd1889d893725f1b356653961b78d3b20ee162 (by decide +kernel)
  have h := advance (base := 2747) (i := 1014) hp h 0x9d4934a941b3ab553961b78425f5666939e5 (by decide +kernel)
  have h := advance (base := 2747) (i := 1015) hp h 0x61b0987847b8ea79d88b134c566359693 (by decide +kernel)
  have h := advance (base := 2747) (i := 1016) hp h 0xab8ab9af4ccc302ddddfe59211914be7411895d2e2725a715ac4b34ad11ee8ce06ea69b1964895e83a822404afeaaeab9aa717eb0aa49a8a6052e03b81065f1f24898d8a122fa1651f15542786a4495668220c710f52a4293eb1eb2eb35341925391b39378b734d59b136 (by decide +kernel)
  have h := advance (base := 2747) (i := 1017) hp h 0xab9af4ccc302dddaa47297269a83d730eb357dea6e6475417ca96872e9b4ab5a61be3 (by decide +kernel)
  have h := advance (base := 2747) (i := 1018) hp h 0xab9af4ccc302dfe592a82aaa728727eb53dd3c69d0bef9aa458a76ab59b43c13c96f77317e296c6477ca541 (by decide +kernel)
  have h := advance (base := 2747) (i := 1019) hp h 0xab9abbaf4ccc302ddddfea439d84ad73c97982970b34c5ae58c54d59a317eb46e0660b35727eb5a6e3b89b8a8772f7481fa9647cb1db5456422f62f574a3413e0a8e3eb (by decide +kernel)
  have h := advance (base := 2747) (i := 1020) hp h 0xab9af4ccc302dfe59270b34c7ca59a2f62dc6422ee545eb4e747ec1dbeb5eb69b8a8e72fe831fa6f96602e754d8292f0 (by decide +kernel)
  have h := advance (base := 2747) (i := 1021) hp h 0xab9abbaf4ccc302dfe03c0a730070b7ca2dc971eb4e74eb69d867764d7eb5e77094c585d4d1073 (by decide +kernel)
  have h := advance (base := 2747) (i := 1022) hp h 0xab91db1fa66001c0150884e2 (by decide +kernel)
  have h := advance (base := 2747) (i := 1023) hp h 0xab8ab9af4ccc302ddddfe59295d6eceb4e74a68843eb614c14deb5a8e5544b59b872feb79647cb6033cd75e3e005baac74aeb859beb90a80a55491ce1ec4f0eba9d09ca8263ed54d40d6607361fe (by decide +kernel)
  have h := advance (base := 2747) (i := 1024) hp h 0xab9af4ccc302ddddfe5924fdb356eceb4e7414c14d5034b5eb6eb5eb73cd3e0aacaada01a68a8eebb7ca6e054158c0246479797da50475e73a05b1d185d0732042054d15ec010 (by decide +kernel)
  have h := advance (base := 2747) (i := 1025) hp h 0xab8ab9af4ccc302dfe7f159b7ca95d2dca6e971eb40a803cebc5e706b4c57eb72a8094d170931b37907385e (by decide +kernel)
  have h := advance (base := 2747) (i := 1026) hp h 0xab8ab9cccdfe03c4ec0a70a49b86e0eb4e7466072f95d728727503966603a6eebc3159acaacdee9c1aaa7369d81fe6771ecebd069eba9d04ca73a0280116755f2 (by decide +kernel)
  have h := advance (base := 2747) (i := 1027) hp h 0xab8ab9af4ccc302ddddfe592ebceb4e742e014d72872772611895d4b59ac9a8aacaa4aad9b8a6872f9647cb966603deeaaaa8e75e05b31734c59b315843554755057a01ebe5459c17365491ec1fe66054d2224f08269d0eba (by decide +kernel)
  have h := advance (base := 2747) (i := 1028) hp h 0xab9abaaf4ddddfe9d8eb4e7414c72972872615a3d34b859b3cd3e0aacaada68a8e5c98690d01319d01860d48763e23ed9ca (by decide +kernel)
  have h := advance (base := 2747) (i := 1029) hp h 0xab8ab9af4cccddddfe9b895deb4e7472f14c7288859649663c13c973196ca82ebf48c4852e90baec070b59a341a8e3eb3e083b8b161d76f34c2f6 (by decide +kernel)
  have h := advance (base := 2747) (i := 1030) hp h 0xab9cccdddeb4e7472972630eec1aa43d796872e9b4ab5a61be3 (by decide +kernel)
  have h := advance (base := 2747) (i := 1031) hp h 0xab9af4ccc302ddddfe592eb4e74726503ec22e06e058c972979ebc48c485e6a8958973c13c96f789ea82a8e5043d386915b0d0 (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1032 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1032, Sat v (unpack (saved i))) :
    ∀ i < 1056, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 1032) hp h 0xab8ab9af4ccc302ec3a6e95db352e0 (by decide +kernel)
  have h := advance (base := 2747) (i := 1033) hp h 0xab9af4ccc302ddddfe5921199639629617cae74ab714d726a764b530e59e0aa541485e6a895897899a78deeaaaa8e75e3e905a6f9e7689c (by decide +kernel)
  have h := advance (base := 2747) (i := 1034) hp h 0xab9af4ccc302ddddfe5921192e09629617ca6e0ec4e74ab772fa76ec548c5416477da7dca78deeaaaa8e3e96f91d358ee3ba4320654d6609941f783e (by decide +kernel)
  have h := advance (base := 2747) (i := 1035) hp h 0xab9af4ccc302ddddfe592ec4eb4e74ab714c14d72972872750372fa764b5ec61189649667cb023a78deea8caaaa8ee8373396a4272e29c7991a804053e275e841a92750a5546605b05a20202974ce7648c54d6601fa1db5456422f82f73753705018030ad06b67e4c65f7012 (by decide +kernel)
  have h := advance (base := 2747) (i := 1036) hp h 0xab9af4ccc302ddd3417caa697ec2f52dc9b16422ee545eb448572c4e888576f (by decide +kernel)
  have h := advance (base := 2747) (i := 1037) hp h 0x6509d80696774c85f5011 (by decide +kernel)
  have h := advance (base := 2747) (i := 1038) hp h 0xab9af4cccddddfe59aec4eb4753a6997214d5039b19fa58c4b572c6586e07cb7380a70571da028ec97f15e64c54d07f03c740973396a76405d07486370d (by decide +kernel)
  have h := advance (base := 2747) (i := 1039) hp h 0xab9af4dfea69972822eb4e7414c728727503ab7a7654d66058c6e07cb966dee749aaa9fa01b81aec8eca5471e71fc7334093c73f69cea6c3c39fd3db1e9aa79d33fe40f1fe736 (by decide +kernel)
  have h := advance (base := 2747) (i := 1040) hp h 0xab9af486feb4e74729728727ab73dba763c3dee2398763e23f69ce (by decide +kernel)
  have h := advance (base := 2747) (i := 1041) hp h 0xab9abaaf4ddddfe59aec4eb4e7414c729728727ab715aa764b8deeaaaecc0d11339d833e1835cd1880d48763e23c75cc (by decide +kernel)
  have h := advance (base := 2747) (i := 1042) hp h 0xab9af4ddddfeeb4e7414c72872772fab7ec7a69972ecb03c48c485a766417ca885966deeaaa9fa749ecd3418aa2f561d76f (by decide +kernel)
  have h := advance (base := 2747) (i := 1043) hp h 0xab9af4cccddda69eb49b172c9727ec8aa3414fa6e07cb2f588576f61d485545642 (by decide +kernel)
  have h := advance (base := 2747) (i := 1044) hp h 0xab8ab9cccddd48548965f61d8129ac3e077489589e3eba37a8ee74a82 (by decide +kernel)
  have h := advance (base := 2747) (i := 1045) hp h 0xccc53c5347c577489589e3eba82951 (by decide +kernel)
  have h := advance (base := 2747) (i := 1046) hp h 0xaf4ccc302dfe5923e56f7ed0ed16331915456477da7e23eba82a8e (by decide +kernel)
  have h := advance (base := 2747) (i := 1047) hp h 0xab9cccddd8957da9642e07cae6a647485541 (by decide +kernel)
  have h := advance (base := 2747) (i := 1048) hp h 0xab9abbaf4ccc302ddddfe592ec4eb4e7414c7287273b89b872fecea94934a87aacab53e09b43c6483aa82b97489ac4fd9d0ecfa8ced22453e56f773125aed33eb8c89faa8296c7cae6a4855416477e2 (by decide +kernel)
  have h := advance (base := 2747) (i := 1049) hp h 0xab9ddd7ca541485e6a (by decide +kernel)
  have h := advance (base := 2747) (i := 1050) hp h 0xab9ccced4ec4eb4e74aa47293d77de8997269a8647ed59683d872e72c9b49b1ab5e8373396aa94402 (by decide +kernel)
  have h := advance (base := 2747) (i := 1051) hp h 0xddded648948c6620d182b1339d8 (by decide +kernel)
  have h := advance (base := 2747) (i := 1052) hp h 0xab9abaabbaf4ccc302ddddfe592ed639938a30e59eb356ec0a59719739759772eea82842a69a68a6c3c63c759a9fa3e0aacaad9fda6e978300701a881234b57d93e28762391ceed75545476714f01e71e922aa2d7641fc05d66001c66201582b4e19d8089 (by decide +kernel)
  have h := advance (base := 2747) (i := 1053) hp h 0xab9ddddfe59a13347e9fd1e922aa2d76438b1fc15522066014d4f001c4b501505d4e1089 (by decide +kernel)
  have h := advance (base := 2747) (i := 1054) hp h 0xab8ab9abaaf4cccddddfeed639938a30e59e753a69a689fa1e7ed9aadaac3e072814b1485ae4b311ee9b (by decide +kernel)
  have h := advance (base := 2747) (i := 1055) hp h 0xab8ab9abaaf4cccddddfeed639938a30e59e753a68aadaac3e072814b1485ae4b311ee9b (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1056 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1056, Sat v (unpack (saved i))) :
    ∀ i < 1080, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 1056) hp h 0xab8ab9ddded648948c65f66281182b3db9d886f1330d1 (by decide +kernel)
  have h := advance (base := 2747) (i := 1057) hp h 0xab9af4dfeed69719739752eea82842a69a6c3c33c659a9faed8edba6eab79789fdedc5471e75541e9671eda9d822aa2d1fc66066282b (by decide +kernel)
  have h := advance (base := 2747) (i := 1058) hp h 0xab8ab9abaaf4cccddddfeed639a39938438a30e59e1fc88459a65f03c0aaa30385e825337338e5a2d9687cb39c03b14b6a62b13d67530a96a749526f1485e62845ae4c557e4ad0220b94f520a0e38a477c70161b53c67c4d2a4ea881bf5f6238 (by decide +kernel)
  have h := advance (base := 2747) (i := 1059) hp h 0xab8af4ddded638438539c913e8253303b73314b0e38e56a627749528457e0224f5a2d26f2b1 (by decide +kernel)
  have h := advance (base := 2747) (i := 1060) hp h 0xab814b1550a91337f1 (by decide +kernel)
  have h := advance (base := 2747) (i := 1061) hp h 0xab9af4ddddfeed6a6e59a03c7ca821828a69ab2ab7953ede1bd53c61b77cedf96aee04ab14d5ae4b573e76405d9d86505e64c54d0074863 (by decide +kernel)
  have h := advance (base := 2747) (i := 1062) hp h 0xab9abaaf4ccc302dfe592ed69719739752eea69a68a6c3c6a71a829fa951edd0a4660661203658806ee1aadaac3e0edb6ec (by decide +kernel)
  have h := advance (base := 2747) (i := 1063) hp h 0xab8ab9af4ccc302ddddfe592ed63844ab14d7ca39c5ae4b511895d2dc603a6915c73c05d9758869d43c6a6d40173196c3cbee2ab29ff85236d0c71e704154785f6500745e64d04c5 (by decide +kernel)
  have h := advance (base := 2747) (i := 1064) hp h 0xab8ab9abadfeed659a0a46606611fc203ee314b1551330a97f2 (by decide +kernel)
  have h := advance (base := 2747) (i := 1065) hp h 0xab9af4ccc302ddddfe592ed638411996c7651182dc7cb2eeee41551339d48296626604891fc5471e7 (by decide +kernel)
  have h := advance (base := 2747) (i := 1066) hp h 0xab8ab9af4ccc302ddddfe592ed638495d2dc9739752ee886a6c3c3a6d59a3cb1187cb603971a69ee2ab2ab49ffa30852a6f76536d38b3dbaa621f97aee4ee54ab14d5ae4b515c0d10c748c54773c05d1e79d42201fc0894f06604e101c015 (by decide +kernel)
  have h := advance (base := 2747) (i := 1067) hp h 0xab8ab9abaabbed639a3b852f72781103b14b1f26c570101e7aa8a40981924e8 (by decide +kernel)
  have h := advance (base := 2747) (i := 1068) hp h 0xab8ab9abaaf4ccc302ddddfe592ed6384401a36753a3073111914b1482dc5ae975886a6d53203b8e36a627749528457557e02281c65f661489203559ee7a876bc4ad0b9a153ddaaa9ff2b32704f50e3a50e4a8b220a5095101b393470b (by decide +kernel)
  have h := advance (base := 2747) (i := 1069) hp h 0xab8ab9abaaf4ccc302ddddfeed6384aaaab4a62aa63db52f7278118d9961a1703b14b65f6a695d2dc6614896a74953cc9752ee821203284a6d59a75391355957e9ff148575ee70225ae6b141f41d4b1442a8a167a1b1352a78b52700e34f5 (by decide +kernel)
  have h := advance (base := 2747) (i := 1070) hp h 0xa62ab74421679ff1352708b54f50e3 (by decide +kernel)
  have h := advance (base := 2747) (i := 1071) hp h 0x443ea4 (by decide +kernel)
  have h := advance (base := 2747) (i := 1072) hp h 0xab8ab9abaaf4ccc302ddddfeed6384ee696895d3cc2dc3e9a37a6896c973a6c3c39753c69773c74092ee753913a6d59aee8ee93dd52f7278118d9a18a1703b1485ae14b65f6611f22776a64b148920328449555957e575ee70226b141f41d420eebab4a8aeeaa1b2a7 (by decide +kernel)
  have h := advance (base := 2747) (i := 1073) hp h 0xab9af4eec961a6c3c33dbaa6ab4 (by decide +kernel)
  have h := advance (base := 2747) (i := 1074) hp h 0xab9ccceec2e0897ed56477dc (by decide +kernel)
  have h := advance (base := 2747) (i := 1075) hp h 0xab9abaaf4ccc302ddddfe592ed6eec1192e096188414c14d15a4b54b8eeeeeda3aa7da3c8ec5ca3f33dd760a653f84126fe6a75c0a78a36a69183ab294810949a563685255573299 (by decide +kernel)
  have h := advance (base := 2747) (i := 1076) hp h 0xab9af4ccc302dfe592ed6eec2e06e04fd0241d32501b32862bc79251002d (by decide +kernel)
  have h := advance (base := 2747) (i := 1077) hp h 0xab9abaaf4ccc302dfe592ed6eec963962961eee899a430a5a69a683d703cab2aa4a3d3c63e0aacaad89b937ef06f94093f6a3b3c33db3c7a6caa7a3f82766154fa5c3fe2101d56fc40f (by decide +kernel)
  have h := advance (base := 2747) (i := 1078) hp h 0xab9abaaf4ccc302ddddfe592ed6eec1192e04abb355ae73e3cc0a503c82866154f20e1d36f9 (by decide +kernel)
  have h := advance (base := 2747) (i := 1079) hp h 0xab9af4ccc302ddddfe592ed6eec1192e09639618844abb355aeeee647eefa6e7da7de3d7aa4a3d3c63ddaaaa78a36a69a5aef2ef168556349aa4315c1092ce9453db3c3a3b3f63e294e (by decide +kernel)
  exact h
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem section1080 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1080, Sat v (unpack (saved i))) :
    ∀ i < 1092, Sat v (unpack (saved i)) := by
  have h := advance (base := 2747) (i := 1080) hp h 0xab9af4ccced6eec963961eeeef3eefed58993d7aa4a3d3c63dd2398763e286f3f63dba3b3c3 (by decide +kernel)
  have h := advance (base := 2747) (i := 1081) hp h 0xab9af4ccc302ddddfe592ed6eec1192e09639617ca6e04abb3558f5aeeee3c1ef4ef3ed554189948c3d70d115ceefaa4a3d3c63dd99ba6e67daaa3a2ddf0d48763e2a41aa8a463d1 (by decide +kernel)
  have h := advance (base := 2747) (i := 1082) hp h 0xab9abaaf4ccc302ddddfe592ed6eec11996396214c15a4b8ef53d7aa4a3d3c63e0aacaada68a385c93ed1863e20d4876 (by decide +kernel)
  have h := advance (base := 2747) (i := 1083) hp h 0xab9abaaf4ccc302ddddfe592ed6eec11996214c15a4b8eeea37a7da3a5c93eb3e08730d3184 (by decide +kernel)
  have h := advance (base := 2747) (i := 1084) hp h 0xab8ab9abaaf4ccc302ddddfe592ed639938a30e59eeec1192e09628847ca14d4fd8864b5eee3c1ef50aaa40385ed55413c90416f789eef6ab6a7da3a52c026ef7a69ab28520c7de40d38733e03c6508183 (by decide +kernel)
  have h := advance (base := 2747) (i := 1085) hp h 0xab8ab9abaaf4cccddddfeed639938a30e59eeec2e09628847ca886ef5385ef80aa54149067f8ad3c63e08a9a68aadaac8732370d10d3de4 (by decide +kernel)
  have h := advance (base := 2747) (i := 1086) hp h 0xab9abbaf4ccc302ddddfe592ed6eec1199639629617ca4ab14d3b85ae4b5ef5a87ed55418958993d724504148c490ef915c0d167f39ca69a68aad0c72378708733e03c6a3daa43fcab24046f785289e (by decide +kernel)
  have h := advance (base := 2747) (i := 1087) hp h 0xab9abaaf4ccc302ddddfe592ed6eec1192e09629618844ab8865aeef5efa03c6473e039baac3dd4016f71d320e54f661821a69ab215c979948934109ef049a685563 (by decide +kernel)
  have h := advance (base := 2747) (i := 1088) hp h 0xab9abaabbaf4ccc302dfe592ed6eec2e09613b8ef5a87efa03c6477de39befb3c6a3da3e82566154f20e1d36f73fc3fd4004047e4aa86fd411 (by decide +kernel)
  have h := advance (base := 2747) (i := 1089) hp h 0xab9abaaf4ccc302dfe592eec2e0b35eee3c1ef5efa03c647a68aada69a56efcab2a40a6f3c982a6616f754f1d320e (by decide +kernel)
  have h := advance (base := 2747) (i := 1090) hp h 0xab9abaaf4ccc302dfe592ed6eec2e04fdefa01a6477daefd8216614eea37a39a7a3eea634122156fe1d7 (by decide +kernel)
  have h := advance (base := 2747) (i := 1091) hp h 0xab9abaaf4ccc302dfe592ed6eec2e09639624fdef5efa01a6477da7de3d7efeaa4a3d3c63e0aacaada61a68821a386613ed4ee40d2136fc1d5 (by decide +kernel)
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
  have last := h 1091 (by decide)
  change Sat v [] at last
  simp [Sat] at last

end Hinted

open TwoFour in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro g s hp noRun ends h0 h1 h2 h3
  apply Hinted.contradiction (model_of_constraints g s hp noRun ends)
  intro row hrow
  have v0 : value g s 1656 = g 6 7 8 := value_turn g s 6 7 8
  have v1 : value g s 1657 = g 6 7 9 := value_turn g s 6 7 9
  have v2 : value g s 1673 = g 6 8 9 := value_turn g s 6 8 9
  have v3 : value g s 1929 = g 7 8 9 := value_turn g s 7 8 9
  simp [Hinted.guard] at hrow
  rcases hrow with h|h|h|h <;> subst row <;> simp [Sat,Holds,v0,h0,v1,h1,v2,h2,v3,h3]
