import OMAStatements.S_oeis_a297440
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

namespace Conjectures.TernaryTotalVariation

def dist (a b : Nat) := (a-b)+(b-a)
def variation (x : Nat) : Nat :=
  let ds := Nat.digits 3 x
  (List.zipWith (fun lo hi => dist hi lo) ds ds.tail).sum

private theorem append_digit {x i : Nat} (hx : 0<x) (hi : i<3) :
    variation (3*x+i)=variation x+dist (x%3) i := by
  have first : Nat.digits 3 (3*x+i) = i :: Nat.digits 3 x := by
    rw [Nat.add_comm]; exact Nat.digits_add 3 (by decide) i x hi (Or.inr (by omega))
  unfold variation
  rw [first,Nat.digits_def' (by decide : 1<3) hx]
  simp [Nat.add_comm]

def gain (e b : Nat) := dist e (b/3)+dist (b/3) (b%3)

private theorem append_pair {x b : Nat} (hx : 0<x) (hb : b<9) :
    variation (9*x+b)=variation x+gain (x%3) b := by
  rw [show 9*x+b=3*(3*x+b/3)+b%3 by omega,append_digit (by omega) (by omega),
    append_digit hx (by omega)]
  simp only [gain,show (3*x+b/3)%3=b/3 by omega,Nat.add_assoc]

/-- If the old numeral ends in 1, insert the complementary extremal digit
immediately before that 1. For endings 0 and 2 append 2 and 0, respectively. -/
def replacement (e i : Nat) : Nat :=
  if i=0 then 2 else if i=2 then 6 else if e=0 then 7 else 1

def lift (x : Nat) := 9*(x/3)+replacement (x/3%3) (x%3)

private theorem table : ∀ (ee ii : Fin 3), let e := ee.val; let i := ii.val
    dist e i≤2 ∧ replacement e i<9 ∧
    (0<dist e i → gain e (replacement e i)=dist e i+2) ∧
    (∀ j : Fin 3, 0<dist e i → dist e j=dist e i → i<j.val →
      replacement e i < replacement e j) ∧
    (0<dist e i →
      let b := replacement e i
      9*(b/3)+replacement (b/3) (b%3) = 2*b+3*i+2) := by decide

private theorem inverse_table : ∀ (ee : Fin 3) (bb : Fin 9),
    let e := ee.val; let b := bb.val
    2<gain e b → ∃ i : Fin 3,
      dist e i+2 = gain e b ∧ replacement e i=b := by decide

private theorem small : ∀ x : Fin 9, variation x≤2 := by decide

private theorem lift_parts (x : Nat) :
    lift x=9*(x/3)+replacement (x/3%3) (x%3) ∧
    replacement (x/3%3) (x%3)<9 :=
  ⟨rfl,(table ⟨x/3%3,by omega⟩ ⟨x%3,by omega⟩).2.1⟩

private theorem lift_mk (p i : Nat) (hi : i<3) :
    lift (3*p+i)=9*p+replacement (p%3) i := by
  simp only [lift,show (3*p+i)/3=p by omega,show (3*p+i)%3=i by omega]

def Row (n x : Nat) : Prop := 0<x ∧ variation x=n
instance (n : Nat) : DecidablePred (Row n) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
def hits (n B : Nat) := (Finset.range B).filter (Row n)
private theorem member {x n B} : x∈hits n B ↔ x<B ∧ Row n x := by simp [hits]

private def Cap (n B : Nat) := ∀ p, 0<p → p<B → variation p<n

private theorem split_row {x n B : Nat} (cap : Cap n B) (large : 2<n)
    (hx : x∈hits n (3*B)) :
    0<x/3 ∧ variation (x/3)<n ∧ variation x=variation (x/3)+dist (x/3%3) (x%3) := by
  obtain ⟨lt,_,val⟩ := member.mp hx
  have pos : 0<x/3 := by
    by_contra! h
    have sm := small ⟨x,by omega⟩
    change variation x≤2 at sm; omega
  refine ⟨pos,cap _ pos (by omega),?_⟩
  simpa only [show 3*(x/3)+x%3=x by omega] using append_digit pos (Nat.mod_lt x (by decide))

private theorem lift_row {x n B : Nat} (cap : Cap n B) (large : 2<n)
    (hx : x∈hits n (3*B)) :
    lift x∈hits (n+2) (9*B) ∧ lift (lift x)=2*lift x+3*x+2 := by
  obtain ⟨lt,_,val⟩ := member.mp hx
  obtain ⟨pos,le,split⟩ := split_row cap large hx
  let p := x/3
  let i := x%3
  let e := p%3
  let b := replacement e i
  obtain ⟨_,bound,gg,_,twice⟩ := table ⟨e,by dsimp [e]; omega⟩ ⟨i,by dsimp [i]; omega⟩
  change b<9 at bound
  have posGain : 0<dist e i := by dsimp [e,p,i]; omega
  have gainEq := gg posGain
  change gain e b=dist e i+2 at gainEq
  have double := twice posGain
  change 9*(b/3)+replacement (b/3) (b%3)=2*b+3*i+2 at double
  have lx : lift x=9*p+b := rfl
  have xx : x=3*p+i := by dsimp [p,i]; omega
  change variation x=variation p+dist e i at split
  have vp := append_pair pos bound
  change variation (9*p+b)=variation p+gain e b at vp
  refine ⟨member.mpr ⟨by dsimp [p] at lx; omega,by dsimp [p] at lx; omega,by rw [lx,vp,gainEq]; omega⟩,?_⟩
  have div : (lift x)/3=3*p+b/3 := by omega
  have im : (lift x)%3=b%3 := by omega
  change 9*(lift x/3)+replacement (lift x/3%3) (lift x%3)=_
  rw [div,show (3*p+b/3)%3=b/3 by omega,im]; omega

private theorem lift_strict {n B : Nat} (cap : Cap n B) (large : 2<n) :
    StrictMonoOn lift (↑(hits n (3*B)) : Set Nat) := by
  intro x hx y hy hxy
  obtain ⟨_,vx,xx⟩ := split_row cap large hx
  obtain ⟨_,_,yy⟩ := split_row cap large hy
  have eqx := (member.mp hx).2.2
  have eqy := (member.mp hy).2.2
  obtain ⟨lx,bx⟩ := lift_parts x
  obtain ⟨ly,byy⟩ := lift_parts y
  by_cases same : x/3=y/3
  · rw [←same] at yy ly
    have tab := (table ⟨x/3%3,by omega⟩ ⟨x%3,by omega⟩).2.2.2.1
    change ∀ j : Fin 3, 0<dist (x/3%3) (x%3) → dist (x/3%3) j=dist (x/3%3) (x%3) →
      x%3<j.val → replacement (x/3%3) (x%3)<replacement (x/3%3) j at tab
    have h := tab ⟨y%3,by omega⟩ (by omega) (by change dist (x/3%3) (y%3)=_; omega) (by change x%3<y%3; omega)
    change replacement (x/3%3) (x%3)<replacement (x/3%3) (y%3) at h
    omega
  · omega

private theorem all_lifts {n B : Nat} (cap : Cap n B) (large : 2<n) :
    hits (n+2) (9*B)=(hits n (3*B)).image lift := by
  ext y
  constructor
  · intro hy
    obtain ⟨lt,_,val⟩ := member.mp hy
    let p := y/9
    let b := y%9
    have yy : y=9*p+b := by dsimp [p,b]; omega
    have hb : b<9 := Nat.mod_lt _ (by decide)
    have pp : 0<p := by
      by_contra! h
      have sm := small ⟨y,by omega⟩
      change variation y≤2 at sm; omega
    have less := cap p pp (by omega)
    have inc := append_pair pp hb
    rw [←yy] at inc
    have inv := inverse_table ⟨p%3,by omega⟩ ⟨b,hb⟩
    obtain ⟨i,grade,tail⟩ := inv (by change 2<gain (p%3) b; omega)
    change dist (p%3) i+2=gain (p%3) b at grade
    change replacement (p%3) i=b at tail
    exact Finset.mem_image.mpr ⟨3*p+i,member.mpr ⟨by omega,by omega,
      by rw [append_digit pp i.isLt]; omega⟩,by rw [lift_mk _ _ i.isLt,tail,←yy]⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (lift_row cap large hx).1

/-- The alternating cutoff starts at 1020 (odd rows) or 2020 (even rows). -/
def base (even : Bool) := if even then 6 else 5
def cutoff (even : Bool) : Nat → Nat
  | 0 => if even then 60 else 33
  | t+1 => let B := cutoff even t; 3*B+(2-B%3)

private theorem initial : ∀ even : Bool,
  let B := cutoff even 0; let n := base even
  0<B ∧ B%3=0 ∧ variation B=n ∧ 2<n ∧
    ∀ p : Fin 60, 0<p.val → p.val<B → variation p<n := by decide

private theorem boundary (even : Bool) (t : Nat) :
    let B := cutoff even t; let n := base even+2*t
    0<B ∧ (B%3=0 ∨ B%3=2) ∧ variation B=n ∧ 2<n ∧ Cap n B := by
  induction t with
  | zero =>
    obtain ⟨pos,dig,val,large,lower⟩ := initial even
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨pos,Or.inl dig,val,large,fun p hp lt => lower ⟨p,?_⟩ hp lt⟩
    have bound : cutoff even 0≤60 := by cases even <;> decide
    omega
  | succ t ih =>
    let B := cutoff even t
    let n := base even+2*t
    obtain ⟨hp,endp,value,large,cap⟩ := ih
    change 0<B at hp
    change B%3=0 ∨ B%3=2 at endp
    change variation B=n at value
    change Cap n B at cap
    let d := 2-B%3
    have dn : d<3 := by dsimp [d]; omega
    have maxGain : dist (B%3) d=2 := by rcases endp with hh|hh <;> simp [d,hh,dist]
    have nextEnd : (3*B+d)%3=d := by omega
    change 0<3*B+d ∧ _ ∧ _ ∧ _ ∧ _
    rw [show base even+2*(t+1)=n+2 by dsimp [n]; omega]
    refine ⟨by omega,?_,?_,by omega,?_⟩
    · change (3*B+d)%3=0 ∨ (3*B+d)%3=2
      rw [nextEnd]; dsimp [d]; omega
    · change variation (3*B+d)=n+2
      rw [append_digit hp dn,maxGain,value]
    · intro x xpos lt
      change x<3*B+d at lt
      let p := x/3
      let i := x%3
      have xx : x=3*p+i := by dsimp [p,i]; omega
      have hi : i<3 := Nat.mod_lt _ (by decide)
      by_cases h : p=0
      · have sm := small ⟨x,by omega⟩
        change variation x≤2 at sm; omega
      have pos : 0<p := by omega
      have dat := append_digit pos hi
      rw [←xx] at dat
      have gainBound := (table ⟨p%3,by omega⟩ ⟨i,hi⟩).1
      change dist (p%3) i≤2 at gainBound
      by_cases eq : p=B
      · rw [eq] at dat
        have g : dist (B%3) i<2 := by
          dsimp [d] at lt; unfold dist; omega
        omega
      · have smallVal := cap p pos (by omega); omega

/-- Every second extension introduces additional integers at the end of the
interval. Earlier integers keep their relative order. -/
private theorem size (even : Bool) (t : Nat) :
    let B := cutoff even t; let n := base even+2*t
    t+(if B%3=0 then 0 else 1)≤2*(hits n (3*B)).card := by
  induction t with
  | zero =>
    have hz := (initial even).2.1
    simp only [hz,if_true,Nat.zero_add,Nat.zero_le]
  | succ t ih =>
    let B := cutoff even t
    let n := base even+2*t
    let d := 2-B%3
    obtain ⟨pos,ends,val,large,cap⟩ := boundary even t
    change 0<B at pos
    change B%3=0 ∨ B%3=2 at ends
    change variation B=n at val
    change 2<n at large
    change Cap n B at cap
    change t+(if B%3=0 then 0 else 1)≤2*(hits n (3*B)).card at ih
    have eq := all_lifts cap large
    have card : (hits (n+2) (9*B)).card=(hits n (3*B)).card := by
      rw [eq,Finset.card_image_of_injOn (lift_strict cap large).injOn]
    have incl : hits (n+2) (9*B) ⊆ hits (n+2) (3*(3*B+d)) := by
      intro x hx
      obtain ⟨lt,hr⟩ := member.mp hx
      exact member.mpr ⟨by omega,hr⟩
    change t+1+(if (3*B+d)%3=0 then 0 else 1)≤2*(hits (base even+2*(t+1)) (3*(3*B+d))).card
    rw [show base even+2*(t+1)=n+2 by dsimp [n]; omega]
    rcases ends with zero|two
    · have dd : d=2 := by simp [d,zero]
      have fresh : 9*B+2∈hits (n+2) (3*(3*B+d)) := by
        apply member.mpr
        refine ⟨by omega,by omega,?_⟩
        rw [append_pair pos (by decide),val,zero]; rfl
      have missing : 9*B+2∉hits (n+2) (9*B) := by intro h; have hh := (member.mp h).1; omega
      have strict := Finset.card_lt_card (lt_of_le_of_ne incl fun eq => missing (eq ▸ fresh))
      rw [if_pos zero] at ih
      rw [if_neg (by omega)]; omega
    · have dd : d=0 := by simp [d,two]
      have ge := Finset.card_le_card incl
      rw [if_neg (by omega)] at ih
      rw [if_pos (by omega)]; omega

private theorem rowNonempty (n : Nat) : ∃ x, 0<x ∧ variation x=n ∧ (x%3=0 ∨ x%3=2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n<2
    · interval_cases n
      · exact ⟨2,by decide⟩
      · exact ⟨3,by decide⟩
    obtain ⟨x,xp,xv,ends⟩ := ih (n-2) (by omega)
    let d := 2-x%3
    have hi : d<3 := by dsimp [d]; omega
    have gainEq : dist (x%3) d=2 := by rcases ends with h|h <;> simp [d,h,dist]
    refine ⟨3*x+d,by omega,by rw [append_digit xp hi,gainEq,xv]; omega,?_⟩
    dsimp [d]; omega

private theorem rowInfinite (n : Nat) : (Set.ofPred (Row n)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  induction M with
  | zero =>
    obtain ⟨x,hx,hv,_⟩ := rowNonempty n
    exact ⟨x,⟨hx,hv⟩,hx⟩
  | succ M ih =>
    obtain ⟨x,⟨xp,xv⟩,gt⟩ := ih
    refine ⟨3*x+x%3,⟨by omega,?_⟩,by omega⟩
    rw [append_digit xp (by omega),xv]; simp [dist]

noncomputable def column (k n : Nat) := Nat.nth (Row n) k

theorem column_spec (k n : Nat) : Row n (column k n) ∧
    ((List.range (column k n)).filter (fun y => decide (Row n y))).length=k := by
  exact ⟨Nat.nth_mem_of_infinite (rowInfinite n) k,
    by simpa only [column,Nat.count,List.countP_eq_length_filter] using
      Nat.count_nth_of_infinite (rowInfinite n) k⟩

private theorem count_hits (n B : Nat) : Nat.count (Row n) B=(hits n B).card :=
  Nat.count_eq_card_filter_range _ _

private theorem preserve_rank (k n B : Nat) (large : 2<n) (cap : Cap n B)
    (many : k<(hits n (3*B)).card) :
    column k (n+2)=lift (column k n) ∧
      lift (lift (column k n))=2*lift (column k n)+3*column k n+2 := by
  let X := column k n
  have xx : X∈hits n (3*B) := member.mpr
    ⟨Nat.nth_lt_of_lt_count (by rwa [count_hits]),(column_spec k n).1⟩
  obtain ⟨hi,twice⟩ := lift_row cap large xx
  have full := all_lifts cap large
  have mono := lift_strict cap large
  have subset : hits n X ⊆ hits n (3*B) := by
    intro z hz
    obtain ⟨lt,hr⟩ := member.mp hz
    exact member.mpr ⟨lt.trans (member.mp xx).1,hr⟩
  have eq : hits (n+2) (lift X)=(hits n X).image lift := by
    ext y
    constructor
    · intro hy
      obtain ⟨lt,hr⟩ := member.mp hy
      have hy' : y ∈ hits (n+2) (9*B) := member.mpr ⟨lt.trans (member.mp hi).1,hr⟩
      rw [full] at hy'
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy'
      have zz : z<X := by
        by_contra! no
        exact (not_le_of_gt lt) (mono.monotoneOn xx hz no)
      exact Finset.mem_image.mpr ⟨z,member.mpr ⟨zz,(member.mp hz).2⟩,rfl⟩
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact member.mpr ⟨mono (subset hz) xx (member.mp hz).1,(member.mp (lift_row cap large (subset hz)).1).2⟩
  have inj : Set.InjOn lift ↑(hits n X) := fun _ h _ hh e => mono.injOn (subset h) (subset hh) e
  have cnt : Nat.count (Row (n+2)) (lift X)=k := by
    rw [count_hits,eq,Finset.card_image_of_injOn inj,←count_hits]
    exact Nat.count_nth_of_infinite (rowInfinite n) k
  refine ⟨?_,twice⟩
  change Nat.nth (Row (n+2)) k = lift X
  rw [←cnt]; exact Nat.nth_count (member.mp hi).2

private theorem eventually_lift (k n : Nat) (large : 4*k+10≤n) :
    column k (n+2)=lift (column k n) ∧
    lift (lift (column k n))=2*lift (column k n)+3*column k n+2 := by
  let e := decide (n%2=0)
  let t := (n-base e)/2
  have facts : n=base e+2*t ∧ 2*k+2≤t := by
    by_cases h : n%2=0 <;> simp [e,base,t,h] <;> omega
  obtain ⟨_,_,_,gt,cap⟩ := boundary e t
  have many := size e t
  rw [←facts.1] at gt cap many
  change t+(if cutoff e t%3=0 then 0 else 1)≤2*(hits n (3*cutoff e t)).card at many
  exact preserve_rank k n (cutoff e t) gt cap (by omega)

theorem fourth_step (k n : Nat) (large : 4*k+10≤n) :
    column k (n+4)=2*column k (n+2)+3*column k n+2 := by
  obtain ⟨a,b⟩ := eventually_lift k n large
  have c := (eventually_lift k (n+2) (by omega)).1
  change column k (n+4)=_ at c
  rw [c,a]; exact b

/-- Every zero-based column satisfies the proposed fifth-order recurrence. -/
theorem recurrence (k n : Nat) (large : 4*k+10≤n) :
    column k (n+5)+2*column k (n+2)+3*column k n =
      column k (n+4)+2*column k (n+3)+3*column k (n+1) := by
  have a := fourth_step k n large
  have b := fourth_step k (n+1) (by omega)
  change column k (n+5)=2*column k (n+3)+3*column k (n+1)+2 at b
  omega

end Conjectures.TernaryTotalVariation

theorem OMA.solution : type_of% @OMA.S_oeis_a297440.main := by
  intro k
  refine ⟨Conjectures.TernaryTotalVariation.column k, ?_, 4*k+10, ?_⟩
  · intro r
    obtain ⟨⟨hp,hv⟩,count⟩ := Conjectures.TernaryTotalVariation.column_spec k r
    exact ⟨hp,hv,count⟩
  · intro n large
    exact Conjectures.TernaryTotalVariation.recurrence k n large
