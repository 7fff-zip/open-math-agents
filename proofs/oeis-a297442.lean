import OMAStatements.S_oeis_a297442
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

namespace Conjectures.TernaryVariation

def step (up : Bool) (prev next : Nat) : Nat := if up then next-prev else prev-next

def variation (up : Bool) (x : Nat) : Nat :=
  let ds := Nat.digits 3 x
  (List.zipWith (fun lo hi => step up hi lo) ds ds.tail).sum

def good (up : Bool) : Nat := if up then 2 else 0
def suffix (up : Bool) : Nat := if up then 2 else 6
def gain (up : Bool) (e b : Nat) := step up e (b/3) + step up (b/3) (b%3)

theorem one_digit (up : Bool) {x i : Nat} (hx : 0<x) (hi : i<3) :
    variation up (3*x+i)=variation up x + step up (x%3) i := by
  have first : Nat.digits 3 (3*x+i) = i :: Nat.digits 3 x := by
    rw [Nat.add_comm]
    exact Nat.digits_add 3 (by decide) i x hi (Or.inr (by omega))
  unfold variation
  rw [first,Nat.digits_def' (by decide : 1<3) hx]
  simp [Nat.add_comm]

theorem two_digits (up : Bool) {x b : Nat} (hx : 0<x) (hb : b<9) :
    variation up (9*x+b)=variation up x+gain up (x%3) b := by
  have eq : 9*x+b=3*(3*x+b/3)+b%3 := by omega
  rw [eq,one_digit up (by omega) (by omega),one_digit up hx (by omega)]
  simp only [gain,show (3*x+b/3)%3=b/3 by omega,Nat.add_assoc]

private theorem digit_rules : ∀ (up : Bool) (e : Fin 3) (b : Fin 9),
    gain up e b ≤ 2 ∧ (gain up e (suffix up) = 2) ∧
    (e.val = good up → gain up e b = 2 → b.val = suffix up) := by decide

private theorem small : ∀ (up : Bool) (i : Fin 9), variation up i ≤ 2 := by decide

def Row (up : Bool) (n x : Nat) : Prop := 0<x ∧ variation up x=n
instance (up : Bool) (n : Nat) : DecidablePred (Row up n) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def hits (up : Bool) (n bound : Nat) := (Finset.range bound).filter (Row up n)

theorem mem_hits {up n bound x} : x ∈ hits up n bound ↔ x<bound ∧ Row up n x := by simp [hits]

def Cap (up : Bool) (n bound : Nat) : Prop :=
  ∀ x, 0<x → x<bound → variation up x ≤ n ∧ (variation up x=n → x%3=good up)

/-- The four combinations of direction and row parity. -/
inductive Family | downEven | downOdd | upEven | upOdd
  deriving DecidableEq

namespace Family

def up : Family → Bool | .downEven | .downOdd => false | _ => true
def start : Family → Nat | .downEven => 2 | .downOdd => 1 | .upEven => 2 | .upOdd => 1
def initial : Family → Nat | .downEven => 19 | .downOdd => 6 | .upEven => 33 | .upOdd => 10
def advance : Family → Nat | .downEven | .upOdd => 10 | _ => 6
def extra : Family → Nat → Nat
  | .downOdd, 0 => 1
  | .upOdd, 1 => 1
  | _, _ => 0

def digit (f : Family) (i : Nat) := (f.initial+i)%3
def birth : Family → Nat | .downEven => 6 | .downOdd => 3 | _ => 2

def cutoff (f : Family) : Nat → Nat
  | 0 => f.initial
  | t+1 => 9*f.cutoff t+f.advance

private theorem seed : ∀ (f : Family),
    0<f.initial ∧ 0<f.start ∧
    (∀ i : Fin 34, (0 : Nat) < i.val → i.val < f.initial →
        variation f.up i ≤ f.start ∧ (variation f.up i = f.start → i.val%3=good f.up)) ∧
    (∀ i : Fin 2, variation f.up (f.initial+i)=f.start+f.extra i) := by intro f; cases f <;> decide

private theorem edge : ∀ (f : Family),
    0<f.advance ∧ f.advance≤10 ∧ f.birth<9 ∧ f.birth<f.advance ∧
    f.extra 0 + gain f.up (f.digit 0) f.birth = 2 ∧
    (∀ j : Fin 2, ∀ b : Fin 9, 9*j.val+b.val<f.advance →
      f.extra j+gain f.up (f.digit j) b≤2 ∧
      (f.extra j+gain f.up (f.digit j) b=2 → b.val%3=good f.up)) ∧
    (∀ i : Fin 2,
      let j := (f.advance+i)/9
      let b := (f.advance+i)%9
      j<2 ∧ f.extra j+gain f.up (f.digit j) b=2+f.extra i ∧ b%3=f.digit i) := by intro f; cases f <;> decide

/-- Below the cutoff, every maximizer ends in the good digit. The cutoff
and its successor have explicit variations and final digits. -/
private theorem frontier (f : Family) (t : Nat) :
    let B := f.cutoff t
    let n := f.start+2*t
    0<B ∧ Cap f.up n B ∧
      ∀ i : Fin 2, variation f.up (B+i)=n+f.extra i ∧ (B+i)%3=f.digit i := by
  induction t with
  | zero =>
    obtain ⟨hp,_,below,atBd⟩ := seed f
    change 0<f.initial ∧ Cap f.up (f.start+2*0) f.initial ∧ _
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨hp,fun x hx h => below ⟨x,?_⟩ hx h,fun i => ⟨atBd i,rfl⟩⟩
    have bound : f.initial≤33 := by cases f <;> decide
    omega
  | succ t ih =>
    let B := f.cutoff t
    let n := f.start+2*t
    obtain ⟨hp,cap,atBd⟩ := ih
    change 0<B at hp
    change Cap f.up n B at cap
    change ∀ i : Fin 2, variation f.up (B+i)=n+f.extra i ∧ (B+i)%3=f.digit i at atBd
    obtain ⟨spos,smax,_,_,_,before,after⟩ := edge f
    change 0<9*B+f.advance ∧ Cap f.up (f.start+2*(t+1)) (9*B+f.advance) ∧ _
    rw [show f.start+2*(t+1)=n+2 by dsimp [n]; omega]
    refine ⟨by omega,?_,?_⟩
    · intro x hx lt
      let p := x/9
      let b := x%9
      have hb : b<9 := Nat.mod_lt _ (by decide)
      have split : x=9*p+b := by dsimp [p,b]; omega
      by_cases zero : p=0
      · have low : x<9 := by omega
        have h := small f.up ⟨x,low⟩
        have pos := (seed f).2.1
        dsimp [n]; change variation f.up x≤2 at h; omega
      have pos : 0<p := by omega
      have val := two_digits f.up pos hb
      rw [←split] at val
      by_cases below : p<B
      · obtain ⟨le,last⟩ := cap p pos below
        have rules := digit_rules f.up ⟨p%3,by omega⟩ ⟨b,hb⟩
        obtain ⟨gainBound,_,onlyGood⟩ := rules
        change gain f.up (p%3) b≤2 at gainBound
        refine ⟨by omega,fun eq => ?_⟩
        change p%3=good f.up → gain f.up (p%3) b=2 → b=suffix f.up at onlyGood
        have fin := onlyGood (last (by omega)) (by omega)
        change b=suffix f.up at fin
        have endDigit : suffix f.up % 3=good f.up := by cases f <;> decide
        rw [←endDigit,←fin]; dsimp [b]; omega
      · let j := p-B
        have hj : j<2 := by dsimp [j]; omega
        have par : p=B+j := by dsimp [j]; omega
        obtain ⟨grade,ending⟩ := atBd ⟨j,hj⟩
        change variation f.up (B+j)=n+f.extra j at grade
        change (B+j)%3=f.digit j at ending
        rw [←par] at grade ending
        have tab := before ⟨j,hj⟩ ⟨b,hb⟩ (by change 9*j+b<f.advance; omega)
        change f.extra j+gain f.up (f.digit j) b≤2 ∧ _ at tab
        rw [ending] at val
        refine ⟨by omega,fun eq => ?_⟩
        have fin := tab.2 (by change f.extra j+gain f.up (f.digit j) b=2; omega)
        change b%3=good f.up at fin
        rw [←fin]; dsimp [b]; omega
    · intro i
      let j := (f.advance+i)/9
      let b := (f.advance+i)%9
      obtain ⟨hj,gg,dig⟩ := after i
      obtain ⟨grade,ending⟩ := atBd ⟨j,hj⟩
      change variation f.up (B+j)=n+f.extra j at grade
      change (B+j)%3=f.digit j at ending
      have split : 9*B+f.advance+i=9*(B+j)+b := by dsimp [j,b]; omega
      change variation f.up (9*B+f.advance+i)=n+2+f.extra i ∧ (9*B+f.advance+i)%3=f.digit i
      rw [split,two_digits f.up (by omega) (by dsimp [b]; omega),grade,ending]
      change f.extra j+gain f.up (f.digit j) b=2+f.extra i at gg
      change b%3=f.digit i at dig
      constructor <;> omega

private theorem size_grows (f : Family) (t : Nat) :
    t ≤ (hits f.up (f.start+2*t) (f.cutoff t)).card := by
  induction t with
  | zero => omega
  | succ t ih =>
    let B := f.cutoff t
    let n := f.start+2*t
    let lift := fun x : Nat => 9*x+suffix f.up
    obtain ⟨hp,cap,atBd⟩ := frontier f t
    obtain ⟨spos,_,b9,bs,born,_,_⟩ := edge f
    have inj : Function.Injective lift := by intro x y h; dsimp [lift] at h; omega
    have suffixBound : suffix f.up < 9 := by cases f <;> decide
    have incl : (hits f.up n B).image lift ⊆ hits f.up (n+2) (9*B+f.advance) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨lt,pos,val⟩ := mem_hits.mp hx
      have g := (digit_rules f.up ⟨x%3,by omega⟩ ⟨0,by decide⟩).2.1
      change gain f.up (x%3) (suffix f.up)=2 at g
      apply mem_hits.mpr
      dsimp [lift]; exact ⟨by omega,by omega,by rw [two_digits _ pos suffixBound,val,g]⟩
    let fresh := 9*B+f.birth
    have extraMem : fresh ∈ hits f.up (n+2) (9*B+f.advance) := by
      obtain ⟨val,last⟩ := atBd 0
      change variation f.up (B+0)=n+f.extra 0 at val
      change (B+0)%3=f.digit 0 at last
      rw [Nat.add_zero] at val last
      change 0<B at hp
      apply mem_hits.mpr
      dsimp [fresh]
      exact ⟨by omega,by omega,by rw [two_digits _ hp b9,val,last]; omega⟩
    have notOld : fresh ∉ (hits f.up n B).image lift := by
      intro hh
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hh
      have lt := (mem_hits.mp hx).1
      dsimp [lift,fresh] at eq; omega
    have strict : (hits f.up n B).image lift ⊂ hits f.up (n+2) (9*B+f.advance) :=
      lt_of_le_of_ne incl (fun eq => notOld (eq ▸ extraMem))
    have card := Finset.card_lt_card strict
    rw [Finset.card_image_of_injective _ inj] at card
    change t ≤ (hits f.up n B).card at ih
    change t+1 ≤ (hits f.up (f.start+2*(t+1)) (9*B+f.advance)).card
    rw [show f.start+2*(t+1)=n+2 by dsimp [n]; omega]; omega

end Family

private theorem rowNonempty (up : Bool) (n : Nat) : ∃ x, Row up n x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n<2
    · interval_cases n <;> cases up
      · exact ⟨1,by decide⟩
      · exact ⟨1,by decide⟩
      · exact ⟨3,by decide⟩
      · exact ⟨5,by decide⟩
    obtain ⟨x,hx,hv⟩ := ih (n-2) (by omega)
    have bound : suffix up < 9 := by cases up <;> decide
    have g := (digit_rules up ⟨x%3,by omega⟩ ⟨0,by decide⟩).2.1
    change gain up (x%3) (suffix up)=2 at g
    exact ⟨9*x+suffix up,by omega,by rw [two_digits _ hx bound,g,hv]; omega⟩

private theorem rowInfinite (up : Bool) (n : Nat) : (Set.ofPred (Row up n)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  induction M with
  | zero => obtain ⟨x,hx⟩ := rowNonempty up n; exact ⟨x,hx,hx.1⟩
  | succ M ih =>
    obtain ⟨x,hx,gt⟩ := ih
    obtain ⟨hp,hv⟩ := hx
    have g : step up (x%3) (x%3)=0 := by cases up <;> simp [step]
    refine ⟨3*x+x%3,⟨by omega,?_⟩,by omega⟩
    rw [one_digit _ hp (by omega),g,hv,Nat.add_zero]

/-- The zero-based column number in each increasing row. -/
noncomputable def column (up : Bool) (k n : Nat) := Nat.nth (Row up n) k

theorem column_spec (up : Bool) (k n : Nat) :
    Row up n (column up k n) ∧
    ((List.range (column up k n)).filter (fun y => decide (Row up n y))).length=k := by
  exact ⟨Nat.nth_mem_of_infinite (rowInfinite up n) k,
    by simpa only [column,Nat.count,List.countP_eq_length_filter] using
      Nat.count_nth_of_infinite (rowInfinite up n) k⟩

private theorem count_hits (up : Bool) (n x : Nat) :
    Nat.count (Row up n) x=(hits up n x).card := Nat.count_eq_card_filter_range _ _

private theorem lift_entry (up : Bool) (k n B : Nat) (pos : 0<n)
    (cap : Cap up n B) (many : k<(hits up n B).card) :
    column up k (n+2)=9*column up k n+suffix up := by
  let X := column up k n
  have inRow := (column_spec up k n).1
  change Row up n X at inRow
  obtain ⟨xp,xv⟩ := inRow
  have Xlt : X<B := Nat.nth_lt_of_lt_count (by rwa [count_hits])
  have bound : suffix up <9 := by cases up <;> decide
  have g := (digit_rules up ⟨X%3,by omega⟩ ⟨0,by decide⟩).2.1
  change gain up (X%3) (suffix up)=2 at g
  have row : Row up (n+2) (9*X+suffix up) := ⟨by omega,by rw [two_digits _ xp bound,xv,g]⟩
  let lift := fun x : Nat => 9*x+suffix up
  have eq : hits up (n+2) (lift X) = (hits up n X).image lift := by
    ext y
    constructor
    · intro hy
      obtain ⟨lt,yp,yv⟩ := mem_hits.mp hy
      let p := y/9
      let b := y%9
      have split : y=9*p+b := by dsimp [p,b]; omega
      have hb : b<9 := Nat.mod_lt _ (by decide)
      change y<9*X+suffix up at lt
      have ppos : 0<p := by
        by_contra! h
        have yy : y<9 := by omega
        have sm := small up ⟨y,yy⟩
        change variation up y≤2 at sm; omega
      have pB : p<B := by omega
      obtain ⟨vle,finish⟩ := cap p ppos pB
      have val := two_digits up ppos hb
      rw [←split] at val
      obtain ⟨gle,_,unique⟩ := digit_rules up ⟨p%3,by omega⟩ ⟨b,hb⟩
      change gain up (p%3) b≤2 at gle
      change p%3=good up → gain up (p%3) b=2 → b=suffix up at unique
      have pv : variation up p=n := by omega
      have tail := unique (finish pv) (by omega)
      exact Finset.mem_image.mpr ⟨p,mem_hits.mpr ⟨by omega,ppos,pv⟩,by dsimp [lift]; omega⟩
    · intro hy
      obtain ⟨p,hh,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨lt,pp,pv⟩ := mem_hits.mp hh
      have g := (digit_rules up ⟨p%3,by omega⟩ ⟨0,by decide⟩).2.1
      change gain up (p%3) (suffix up)=2 at g
      exact mem_hits.mpr ⟨by dsimp [lift]; omega,by dsimp [lift]; omega,
        by dsimp [lift]; rw [two_digits _ pp bound,pv,g]⟩
  have inj : Function.Injective lift := by intro x y h; dsimp [lift] at h; omega
  have cnt : Nat.count (Row up (n+2)) (lift X)=k := by
    rw [count_hits,eq,Finset.card_image_of_injective _ inj,←count_hits]
    exact Nat.count_nth_of_infinite (rowInfinite up n) k
  change Nat.nth (Row up (n+2)) k=lift X
  rw [←cnt]; exact Nat.nth_count row

private theorem eventually_append (up : Bool) (k n : Nat) (large : 2*k+4≤n) :
    column up k (n+2)=9*column up k n+suffix up := by
  let f : Family := if up then (if n%2=0 then .upEven else .upOdd)
    else (if n%2=0 then .downEven else .downOdd)
  let t := (n-f.start)/2
  have direction : f.up=up := by cases up <;> dsimp [f] <;> split <;> rfl
  have facts : n=f.start+2*t ∧ k<t := by
    cases up <;> by_cases h : n%2=0 <;> simp [t,f,h,Family.start] <;> omega
  have frontier := (f.frontier t).2.1
  have many := f.size_grows t
  rw [direction,←facts.1] at frontier many
  exact lift_entry up k n (f.cutoff t) (by omega) frontier (by omega)

/-- Kimberling's proposed recurrence holds in every column of both arrays. -/
theorem recurrence (up : Bool) (k n : Nat) (large : 2*k+4≤n) :
    column up k (n+3)+9*column up k n=column up k (n+2)+9*column up k (n+1) := by
  have a := eventually_append up k n large
  have b := eventually_append up k (n+1) (by omega)
  change column up k (n+3)=_ at b
  omega

end Conjectures.TernaryVariation

theorem OMA.solution : type_of% @OMA.S_oeis_a297442.main := by
  intro k
  refine ⟨Conjectures.TernaryVariation.column true k, ?_, 2*k+4, ?_⟩
  · intro r
    obtain ⟨⟨hp, hv⟩, count⟩ := Conjectures.TernaryVariation.column_spec true k r
    exact ⟨hp,hv,count⟩
  · intro n large
    exact Conjectures.TernaryVariation.recurrence true k n large
