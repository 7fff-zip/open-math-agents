import OMAStatements.S_oeis_a288474
import Mathlib

/-!
# A288474: the positions of 0 in the 1-limiting word of 00 -> 0101, 1 -> 011

This proof is @rleshner's proof of the companion entry A288553 (PR #63870, against
statements/oeis-a288553.lean, whose definitions this statement copies verbatim). That proof covers
the 0s and 1s of both limiting words, and its lemmas are used unchanged; `extremal` is redefined
locally with the same body. Only the final assembly is new. It uses `ratio_limit` with
`uniform_false` (and `uniform_true` for the 1s) for the limit, and the range lemma of the
1-limiting word for the band.
-/

namespace Kimberling
open OMA.S_oeis_a288474

/-- Sharp extrema, as in statements/oeis-a288553.lean (used by the range lemmas below). -/
def extremal (odd bit : Bool) (start i j : ℕ) (lo hi : ℝ) : Prop :=
  (∀ n ≥ start, lo ≤ ratio odd bit n ∧ ratio odd bit n ≤ hi) ∧
  ratio odd bit i = lo ∧ ratio odd bit j = hi
inductive Tile | a | b | c deriving DecidableEq, Repr
open Tile
/- agchua's coding from Left to Solve #28520. Occurrence and prefix lemmas below
adapt the common machinery of Robert Leshner's A287186 proof, #55511. -/
def sigma : Tile → List Tile | a => [c,c] | b => [c,b] | c => [a,b,b]
def dec : Tile → List Bool | a => [false,false] | b => [true] | c => [false,true]
def seed (odd : Bool) : Tile := if odd then c else a

def walk : ℕ → Tile → List Tile
  | 0, x => [x]
  | k+1, x => (sigma x).flatMap (walk k)
def tile (k : ℕ) (x : Tile) : List Bool := (walk k x).flatMap dec

lemma walk_add (k j : ℕ) (x : Tile) : walk (k+j) x=(walk k x).flatMap (walk j) := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    simp only [Nat.succ_add,walk,List.flatMap_assoc]
    congr 1; funext y; exact ih y

lemma tile_add (k j : ℕ) (x : Tile) : tile (k+j) x = (walk k x).flatMap (tile j) := by
  simp only [tile,walk_add,List.flatMap_assoc]; rfl

lemma walk_succ' (k : ℕ) (x : Tile) : walk (k+1) x=(walk k x).flatMap sigma := by
  rw [walk_add]; congr 1; funext y; cases y <;> rfl

lemma sr_tile (x : Tile) (v : List Bool) :
    replace (dec x ++ v)=(sigma x).flatMap dec ++ replace v := by cases x <;> rfl

lemma sr_dec (w : List Tile) : replace (w.flatMap dec)=(w.flatMap sigma).flatMap dec := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.flatMap_append,sr_tile,ih]

lemma iterate_dec (k : ℕ) (x : Tile) : replace^[k] (dec x)=tile k x := by
  induction k with
  | zero => simp [tile,walk]
  | succ k ih => rw [Function.iterate_succ_apply',ih]; exact (sr_dec (walk k x)).trans (by rw [tile,walk_succ'])

lemma source_even (k : ℕ) : stage false k=tile (2*k) a := by
  simpa [stage,dec] using iterate_dec (2*k) a
lemma source_odd (k : ℕ) : stage true k=tile (2*k) c++tile (2*k) c := by
  change replace^[2*k+1] (dec a)=_
  rw [iterate_dec];simp [tile,walk,sigma]

lemma even_a (k : ℕ) : tile (2*(k+1)) a=
    tile (2*k) a++tile (2*k) b++tile (2*k) b++tile (2*k) a++tile (2*k) b++tile (2*k) b := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2*k) 2,tile_add]
  simp [walk,sigma,List.append_assoc]
lemma even_b (k : ℕ) : tile (2*(k+1)) b=
    tile (2*k) a++tile (2*k) b++tile (2*k) b++tile (2*k) c++tile (2*k) b := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2*k) 2,tile_add]
  simp [walk,sigma,List.append_assoc]
lemma even_c (k : ℕ) : tile (2*(k+1)) c=
    tile (2*k) c++tile (2*k) c++tile (2*k) c++tile (2*k) b++tile (2*k) c++tile (2*k) b := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2*k) 2,tile_add]
  simp [walk,sigma,List.append_assoc]
lemma smaller (o : Bool) (k : ℕ) : (tile (2*k) (seed o)).IsPrefix (stage o k) := by
  cases o <;> simp [source_even,source_odd,seed]
lemma larger (o : Bool) (k : ℕ) : (stage o k).IsPrefix (tile (2*(k+1)) (seed o)) := by
  cases o <;> simp [source_even,source_odd,seed,even_a,even_c,List.append_assoc]
lemma stage_prefix (o : Bool) {k l : ℕ} (h : k ≤ l) : (stage o k).IsPrefix (stage o l) := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ l _ ih => exact ih.trans ((larger o l).trans (smaller o (l+1)))

def Hit (b : Bool) (w : List Bool) (n p : ℕ) : Prop :=
  ∃ u v : List Bool, w=u++b::v ∧ n=u.count b+1 ∧ p=u.length+1

lemma hit_app_right {b w n p} (h : Hit b w n p) (v : List Bool) : Hit b (w++v) n p := by
  obtain ⟨u,z,hw,hn,hp⟩ := h
  exact ⟨u,z++v,by rw [hw,List.append_assoc];rfl,hn,hp⟩

lemma hit_prefix {b w w' n p} (h : w.IsPrefix w') (t : Hit b w n p) : Hit b w' n p := by
  obtain ⟨v,rfl⟩ := h; exact hit_app_right t v

lemma hit_shift {b w n p} (h : Hit b w n p) (v : List Bool) :
    Hit b (v++w) (v.count b+n) (v.length+p) := by
  obtain ⟨u,z,rfl,rfl,rfl⟩ := h
  exact ⟨v++u,z,by simp,by simp; omega,by simp; omega⟩

lemma hit_app {b : Bool} {w v : List Bool} {n p : ℕ} (h : Hit b (w++v) n p) :
    Hit b w n p ∨ ∃ i j, n=w.count b+i ∧ p=w.length+j ∧ Hit b v i j := by
  obtain ⟨u,z,he,rfl,rfl⟩ := h
  rcases List.append_eq_append_iff.mp he with ⟨d,rfl,rfl⟩|⟨d,rfl,hd⟩
  · right; exact ⟨d.count b+1,d.length+1,by simp;omega,by simp;omega,d,z,rfl,rfl,rfl⟩
  · cases d with
    | nil => right; exact ⟨1,1,by simp,by simp,[],z,by simpa using hd.symm,rfl,rfl⟩
    | cons x xs =>
      simp only [List.cons_append,List.cons.injEq] at hd
      left; exact ⟨u,xs,by rw [hd.1],rfl,rfl⟩

lemma hit_unique_aux {b : Bool} {u v d z : List Bool}
    (h : b::v = d ++ b::z) (hc : u.count b=(u++d).count b) : d=[] := by
  cases d with
  | nil => rfl
  | cons x xs =>
    simp only [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,_⟩ := h; simp at hc

lemma hit_unique {b w n p p'} (h : Hit b w n p) (h' : Hit b w n p') : p=p' := by
  obtain ⟨u,v,rfl,rfl,rfl⟩ := h
  obtain ⟨u',v',he,hc,rfl⟩ := h'
  have hc' := Nat.succ.inj hc
  rcases List.append_eq_append_iff.mp he with ⟨d,rfl,hd⟩|⟨d,rfl,hd⟩
  · rw [hit_unique_aux hd hc']; simp
  · rw [hit_unique_aux hd hc'.symm]; simp

lemma hit_exists (b : Bool) (w : List Bool) {n : ℕ} (hn : 0<n) (hc : n ≤ w.count b) :
    ∃ p, Hit b w n p := by
  induction w generalizing n with
  | nil => simp at hc; omega
  | cons a w ih =>
    by_cases h : a=b
    · subst a
      by_cases h1 : n=1
      · exact ⟨1,[],w,rfl,h1,rfl⟩
      · have hf : n-1 ≤ w.count b := by simpa using (show n-1 ≤ w.count b by simp at hc; omega)
        obtain ⟨p,hp⟩ := ih (by omega : 0<n-1) hf
        have hh := hit_shift hp [b]
        exact ⟨_,by simpa [show 1+(n-1)=n by omega] using hh⟩
    · have hf : n ≤ w.count b := by simpa [List.count_cons, h,Ne.symm h] using hc
      obtain ⟨p,hp⟩ := ih hn hf
      exact ⟨_,by simpa [h,Ne.symm h] using hit_shift hp [a]⟩

lemma counts_grow (o bit : Bool) (k : ℕ) : k+1 ≤ (stage o (k+1)).count bit := by
  induction k with
  | zero => cases o <;> cases bit <;> decide
  | succ k ih =>
    cases o <;> simp only [source_odd,source_even] at ih ⊢
    · rw [even_a];simp only [List.count_append];omega
    · rw [even_c];simp only [List.count_append] at ih ⊢;omega
lemma occurrence_unique (o bit : Bool) (n : ℕ) (hn : 0 < n) : ∃! p, Occurs o bit n p := by
  obtain ⟨p,hp⟩ := hit_exists bit (stage o (n+1)) hn (by have := counts_grow o bit n;omega)
  refine ⟨p,⟨n+1,hp⟩,?_⟩
  rintro q ⟨k,hq⟩
  exact hit_unique (hit_prefix (stage_prefix o (Nat.le_max_left k (n+1))) hq)
    (hit_prefix (stage_prefix o (Nat.le_max_right k (n+1))) hp)

lemma position_eq {o bit n p} (h : Occurs o bit n p) : position o bit n=p := by
  obtain ⟨k,u,v,hw,hn,hp⟩ := h
  have un := occurrence_unique o bit n (by omega)
  have re : {q | Occurs o bit n q}={p} := Set.ext fun q => by
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
    exact ⟨fun hq => un.unique hq ⟨k,u,v,hw,hn,hp⟩,fun e => e ▸ ⟨k,u,v,hw,hn,hp⟩⟩
  simp [position,re]

lemma position_hit (o bit : Bool) {n : ℕ} (hn : 0<n) : Occurs o bit n (position o bit n) := by
  obtain ⟨p,h,_⟩ := occurrence_unique o bit n hn
  rwa [position_eq h]

end Kimberling

namespace Kimberling
open OMA.S_oeis_a288474 Tile

lemma starts (o : Bool) (k : ℕ) : ∃ w, walk (2*k) (seed o)=seed o::w := by
  induction k with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2*k) 2,walk_add]
    cases o <;> simp only [seed,Bool.false_eq_true,if_false,if_true] at hv ⊢ <;>
      simp [walk,sigma,hv]

lemma cover {o b n p} (h : Occurs o b n p) (k : ℕ) : ∃ v : List Tile,
    Hit b (tile (2*k) (seed o) ++ v.flatMap (tile (2*k))) n p := by
  obtain ⟨l,hl⟩ := h
  have hh := hit_prefix ((stage_prefix o (Nat.le_add_right l k)).trans (larger o (l+k))) hl
  rw [show 2*(l+k+1)=2*(l+1)+2*k by omega,tile_add] at hh
  obtain ⟨v,hv⟩ := starts o (l+1)
  rw [hv,List.flatMap_cons] at hh
  exact ⟨v,hh⟩

def svalue (A B : ℤ) (n p : ℕ) : ℤ := A*p+B*n
def mass (bit : Bool) (A B : ℤ) (w : List Bool) := svalue A B (w.count bit) w.length

lemma svalue_add (A B : ℤ) (n p j k : ℕ) :
    svalue A B (n+j) (p+k)=svalue A B n p+svalue A B j k := by simp [svalue];ring

def test (b : Bool) (A B : ℤ) (cut : ℕ) : ℕ → ℤ → List Bool → Bool
  | _,_,[] => true
  | n,z,x::xs =>
    let m:=n+if x=b then 1 else 0
    let y:=z+A+if x=b then B else 0
    decide (x≠b ∨ m<cut ∨ 0 ≤ y) && test b A B cut m y xs

lemma test_seek {bit A B cut n z w} (h : test bit A B cut n z w = true) {i p}
    (hp : Hit bit w i p) (hn : cut ≤ n+i) : 0  ≤  z+svalue A B i p := by
  obtain ⟨u,v,rfl,rfl,rfl⟩ := hp
  induction u generalizing n z with
  | nil =>
    simpa [test,svalue,add_assoc] using (show 0 ≤ z+A+B by simpa [test,show ¬ n+1<cut by simp at hn;omega] using (Bool.and_eq_true_iff.mp h).1)
  | cons x xs ih =>
    have hh := (Bool.and_eq_true_iff.mp h).2
    by_cases hx : x=bit
    · subst x
      simp only [List.count_cons_self,List.length_cons] at hn ⊢
      have y := ih (n:=n+1) (z:=z+A+B) (by simpa using hh) (by omega)
      unfold svalue at y ⊢; push_cast at y ⊢; linarith
    · have hc : (x::xs).count bit=xs.count bit := by simp [hx]
      rw [hc] at hn ⊢; simp only [List.length_cons]
      have y := ih (n:=n) (z:=z+A) (by simpa [hx] using hh) hn
      unfold svalue at y ⊢; push_cast at y ⊢; linarith

lemma segments {bit A B k} (K : ℤ)
    (net : ∀ t, 0  ≤  mass bit A B (tile k t))
    (pass : ∀ t, test bit A B 0 0 K (tile k t)=true) (w : List Tile) {n p}
    (hw : Hit bit (w.flatMap (tile k)) n p) : 0 ≤ K+svalue A B n p := by
  induction w generalizing n p with
  | nil => obtain ⟨u,v,he,_,_⟩ := hw; simp at he
  | cons t ts ih =>
    rcases hit_app hw with h|⟨i,j,rfl,rfl,h⟩
    · exact test_seek (pass t) h (by omega)
    · rw [svalue_add]; have H:=ih h; have T := net t; unfold mass at T; linarith

theorem verified {o bit A B cut} (k : ℕ) (K : ℤ)
    (net : ∀ t, 0 ≤ mass bit A B (tile (2*k) t))
    (pass : ∀ t, test bit A B 0 0 K (tile (2*k) t)=true)
    (firstNet : K ≤ mass bit A B (tile (2*k) (seed o)))
    (first : test bit A B cut 0 0 (tile (2*k) (seed o))=true)
    {n p} (oc : Occurs o bit n p) (hn : cut ≤ n) : 0 ≤ svalue A B n p := by
  obtain ⟨v,h⟩ := cover oc k
  rcases hit_app h with hp|⟨i,j,rfl,rfl,hp⟩
  · simpa using test_seek first hp (by omega)
  · rw [svalue_add]; have H := segments K net pass v hp; unfold mass at firstNet; linarith

lemma even1high {n p} (h : Occurs false true n p) (hn : 1 ≤ n) : 0 ≤ svalue (-1) (3) n p := by
  apply verified 1 0 (fun t => by cases t <;> decide +kernel) (fun t => by cases t <;> decide +kernel) (by decide +kernel) (by decide +kernel) h hn

lemma even0low {n p} (h : Occurs false false n p) (hn : 1 ≤ n) : 0 ≤ svalue (1) (-1) n p := by
  apply verified 0 0 (fun t => by cases t <;> decide +kernel) (fun t => by cases t <;> decide +kernel) (by decide +kernel) (by decide +kernel) h hn

lemma odd1low {n p} (h : Occurs true true n p) (hn : 1 ≤ n) : 0 ≤ svalue (3) (-5) n p := by
  apply verified 1 0 (fun t => by cases t <;> decide +kernel) (fun t => by cases t <;> decide +kernel) (by decide +kernel) (by decide +kernel) h hn

lemma odd1high {n p} (h : Occurs true true n p) (hn : 1 ≤ n) : 0 ≤ svalue (-1) (2) n p := by
  apply verified 1 1 (fun t => by cases t <;> decide +kernel) (fun t => by cases t <;> decide +kernel) (by decide +kernel) (by decide +kernel) h hn

lemma odd0low {n p} (h : Occurs true false n p) (hn : 1 ≤ n) : 0 ≤ svalue (1) (-1) n p := by
  apply verified 0 0 (fun t => by cases t <;> decide +kernel) (fun t => by cases t <;> decide +kernel) (by decide +kernel) (by decide +kernel) h hn

lemma odd0high {n p} (h : Occurs true false n p) (hn : 1 ≤ n) : 0 ≤ svalue (-57) (139) n p := by
  apply verified 3 0 (fun t => by cases t <;> decide +kernel) (fun t => by cases t <;> decide +kernel) (by decide +kernel) (by decide +kernel) h hn

lemma witness (o b : Bool) (k n p : ℕ) (hp : 0<p)
    (hc : ((tile (2*k) (seed o)).take (p-1)).count b + 1 = n)
    (he : (tile (2*k) (seed o)).drop (p-1)=b::(tile (2*k) (seed o)).drop p)
    (hl : p  ≤  (tile (2*k) (seed o)).length) : Occurs o b n p := by
  let w:=tile (2*k) (seed o)
  refine ⟨k,hit_prefix (smaller o k) ⟨w.take (p-1),w.drop p,?_,hc.symm,?_⟩⟩
  · change w = w.take (p-1) ++ b :: w.drop p
    rw [←he,List.take_append_drop]
  · simp [w,List.length_take]; omega

lemma w1 : position false true 1=3 := position_eq (witness false true 1 1 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel))

lemma w2 : position false false 1=1 := position_eq (witness false false 1 1 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel))

lemma w3 : position true true 6=10 := position_eq (witness true true 1 6 10 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel))

lemma w4 : position true true 1=2 := position_eq (witness true true 1 1 2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel))

lemma w5 : position true false 1=1 := position_eq (witness true false 1 1 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel))

lemma w6 : position true false 57=139 := position_eq (witness true false 3 57 139 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel))

end Kimberling

namespace Kimberling
open OMA.S_oeis_a288474 Tile
noncomputable section

lemma root_exists : ∃ l : ℝ, 23429/10000 ≤ l ∧ l ≤ 23430/10000 ∧ l^3=l^2+4*l-2 := by
  let f (x : ℝ) := x^3-x^2-4*x+2
  have h := intermediate_value_Icc (f:=f) (a:=23429/10000) (b:=23430/10000) (by norm_num) (by fun_prop)
  obtain ⟨l,hl,e⟩ := h (show (0:ℝ) ∈ Set.Icc (f (23429/10000)) (f (23430/10000)) by norm_num [f])
  exact ⟨l,hl.1,hl.2,by dsimp [f] at e;linarith⟩

def disc (l : ℝ) (w : List Bool) : ℝ := l*(w.count false)-w.length
lemma disc_append (l : ℝ) (u v : List Bool) : disc l (u++v)=disc l u+disc l v := by
  simp only [disc,List.count_append,List.length_append,Nat.cast_add];ring
def weight (l : ℝ) (k : ℕ) (t : Tile) := disc l (tile (2*k) t)

lemma weight_step (l : ℝ) (k : ℕ) :
    weight l (k+1) a=2*weight l k a+4*weight l k b ∧
    weight l (k+1) b=weight l k a+3*weight l k b+weight l k c ∧
    weight l (k+1) c=4*weight l k c+2*weight l k b := by
  simp only [weight,even_a,even_b,even_c,disc_append];constructor <;> (try constructor) <;> ring

lemma plane {l : ℝ} (lc : l^3=l^2+4*l-2) (k : ℕ) :
    (l-1)*weight l k a+2*l*weight l k b+l*(l-1)*weight l k c=0 := by
  induction k with
  | zero => norm_num [weight,disc,tile,walk,dec,List.count_cons];linear_combination lc
  | succ k ih =>
    obtain ⟨A,B,C⟩ := weight_step l k
    rw [A,B,C];linear_combination l^2*ih-(weight l k a+2*weight l k b+l*weight l k c)*lc

lemma cone {l A B C : ℝ} (lo : 23429/10000 ≤ l) (hi : l ≤ 23430/10000)
    (wa : 0 ≤ A) (wb : 0 ≤ B) (pl : (l-1)*A+2*l*B+l*(l-1)*C=0) :
    C ≤ -B ∧ -(A/2+8*B/5) ≤ C := by
  have lp : 0<l := by linarith
  have lq : 0<l-1 := by linarith
  have w : C= -(A/l+(2/(l-1))*B) := by field_simp;linear_combination pl
  have u : 1/l ≤ 1/2 := (div_le_iff₀ lp).mpr (by linarith)
  have v : 2/(l-1) ≤ 8/5 := (div_le_iff₀ lq).mpr (by linarith)
  have vv : 1 ≤ 2/(l-1) := (le_div_iff₀ lq).mpr (by linarith)
  have uu : 0 ≤ 1/l := by positivity
  rw [w];change -(A/l+2/(l-1)*B) ≤ -B ∧ _ 
  rw [div_eq_mul_one_div A l]
  constructor <;> nlinarith [mul_nonneg wa uu,mul_le_mul_of_nonneg_left u wa,
    mul_le_mul_of_nonneg_right vv wb,mul_le_mul_of_nonneg_right v wb]

def Safe (l z : ℝ) (w : List Bool) : Prop := ∀ u : List Bool, u.IsPrefix w → 0 ≤ z+disc l u

lemma safe_more {l z z' w} (h : Safe l z w) (le : z ≤ z') : Safe l z' w :=
  fun u hu=>by linarith [h u hu]
lemma safe_append {l z u v} (a : Safe l z u) (b : Safe l (z+disc l u) v) : Safe l z (u++v) := by
  intro x hx
  rcases List.prefix_or_prefix_of_prefix hx (List.prefix_append u v) with h|⟨s,rfl⟩
  · exact a _ h
  · have hs : s.IsPrefix v := (List.prefix_append_right_inj u).mp hx
    rw [disc_append];linarith [b s hs]

def SafeTest (l : ℝ) : ℝ → List Bool → Prop
  | z,[] => 0 ≤ z
  | z,x::xs => 0 ≤ z ∧ SafeTest l (z+disc l [x]) xs

lemma test_safe {l z w} (h : SafeTest l z w) : Safe l z w := by
  intro u hu
  induction w generalizing z u with
  | nil =>
    have : u=[] := by simpa using hu
    subst u;change 0 ≤ z at h;simpa [disc] using h
  | cons x xs ih =>
    rcases u with _|⟨y,ys⟩
    · simpa [disc] using h.1
    · obtain ⟨v,hv⟩ := hu
      simp only [List.cons_append,List.cons.injEq] at hv
      obtain ⟨rfl,hv⟩ := hv
      have hp : ys.IsPrefix xs := ⟨v,hv⟩
      have hh:=ih h.2 ys hp
      have eq : disc l (y::ys)=disc l [y]+disc l ys := disc_append l [y] ys
      rw [eq];linarith

structure Control (l : ℝ) (k : ℕ) : Prop where
  wa : 0 ≤ weight l k a
  wb : 0 ≤ weight l k b
  ab : 2*weight l k b ≤ weight l k a
  sa : Safe l 0 (tile (2*k) a)
  sb : Safe l 0 (tile (2*k) b)
  sc : Safe l (weight l k a+2*weight l k b) (tile (2*k) c)

lemma control {l : ℝ} (lo : 23429/10000 ≤ l) (hi : l ≤ 23430/10000) (lc : l^3=l^2+4*l-2)
    (j : ℕ) : Control l (j+1) := by
  induction j with
  | zero =>
    constructor
    · norm_num [weight,disc,tile,walk,sigma,dec,List.count_cons];linarith
    · norm_num [weight,disc,tile,walk,sigma,dec,List.count_cons];linarith
    · norm_num [weight,disc,tile,walk,sigma,dec,List.count_cons];linarith
    all_goals
      apply test_safe
      norm_num [SafeTest,weight,disc,tile,walk,sigma,dec,List.count_cons]
      repeat' constructor
      all_goals linarith
  | succ j ih =>
    let A:=weight l (j+1) a;let B:=weight l (j+1) b;let C:=weight l (j+1) c
    obtain ⟨na,nb,nc⟩ := weight_step l (j+1)
    have ha : 0 ≤ A := ih.wa
    have hb : 0 ≤ B := ih.wb
    have hab : 2*B ≤ A := ih.ab
    obtain ⟨cu,cl⟩ := cone lo hi ha hb (plane lc (j+1))
    change C ≤ -B at cu; change -(A/2+8*B/5) ≤ C at cl
    have sa:=ih.sa;have sb:=ih.sb;have sc:=ih.sc
    change Safe l (A+2*B) _ at sc
    change weight l (j+1+1) a=2*A+4*B at na
    change weight l (j+1+1) b=A+3*B+C at nb
    constructor
    · rw [na];linarith
    · rw [nb];linarith
    · rw [na,nb];linarith
    · rw [even_a];repeat' apply safe_append
      all_goals first | apply safe_more sa | apply safe_more sb
      all_goals try simp only [disc_append]
      all_goals dsimp [A,B,C,weight] at ha hb hab cu cl ⊢;linarith
    · rw [even_b];repeat' apply safe_append
      all_goals first | apply safe_more sa | apply safe_more sb | apply safe_more sc
      all_goals try simp only [disc_append]
      all_goals dsimp [A,B,C,weight] at ha hb hab cu cl ⊢;linarith
    · rw [na,nb,even_c];repeat' apply safe_append
      all_goals first | apply safe_more sa | apply safe_more sb | apply safe_more sc
      all_goals try simp only [disc_append]
      all_goals dsimp [A,B,C,weight] at ha hb hab cu cl ⊢;linarith

end
end Kimberling

namespace Kimberling
open OMA.S_oeis_a288474 Tile Filter
noncomputable section

def deviation (m : ℝ) (bit : Bool) (w : List Bool) := (w.length:ℝ)-m*(w.count bit)
def Uniform (bit : Bool) (m : ℝ) : Prop := ∀ e : ℝ, 0<e → ∃ k : ℕ,
  ∀ t, |deviation m bit (tile (2*k) t)| ≤ e*((tile (2*k) t).length:ℝ)

lemma zero_one (w : List Bool) : w.count false+w.count true=w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.count_cons,List.length_cons] <;> norm_num <;> omega


lemma length_growth (k : ℕ) (t : Tile) : 5^k ≤ (tile (2*k) t).length := by
  induction k generalizing t with
  | zero => cases t <;> decide
  | succ k ih =>
    have ha:=ih a;have hb:=ih b;have hc:=ih c
    cases t <;> simp only [even_a,even_b,even_c,List.length_append,pow_succ] <;> omega

lemma a_bound {l : ℝ} (lo : 23429/10000 ≤ l) (hi : l ≤ 23430/10000) (lc : l^3=l^2+4*l-2)
    (j : ℕ) : weight l (j+1) a ≤ (4:ℝ)^(j+1) := by
  induction j with
  | zero => norm_num [weight,disc,tile,walk,sigma,dec,List.count_cons];linarith
  | succ j ih =>
    rw [(weight_step l (j+1)).1,pow_succ _ (j+1)]
    linarith [(control lo hi lc j).ab]

lemma uniform_false {l : ℝ} (lo : 23429/10000 ≤ l) (hi : l ≤ 23430/10000) (lc : l^3=l^2+4*l-2) :
    Uniform false l := by
  intro e ep
  have lim : Tendsto (fun k : ℕ => (4/5:ℝ)^k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨j,hj⟩ := eventually_atTop.mp (lim.eventually_lt_const (show 0<e/2 by positivity))
  let k:=j+1
  have small := hj k (Nat.le_succ j)
  rw [div_pow,div_lt_iff₀ (by positivity)] at small
  have ctl:=control lo hi lc j
  obtain ⟨cu,cl⟩:=cone lo hi ctl.wa ctl.wb (plane lc k)
  have au:=a_bound lo hi lc j
  have A:=ctl.wa;have B:=ctl.wb;have AB:=ctl.ab
  change weight l k a ≤ 4^k at au
  change 0 ≤ weight l k a at A
  change 0 ≤ weight l k b at B
  change 2*weight l k b ≤ weight l k a at AB
  refine ⟨k,?_⟩;intro t
  have leng : (5:ℝ)^k ≤ (tile (2*k) t).length := by exact_mod_cast length_growth k t
  have hb : |weight l k t| ≤ 2*4^k := by
    cases t <;> apply abs_le.mpr <;> constructor <;> linarith
  have eq : deviation l false (tile (2*k) t)= -weight l k t := by unfold deviation weight disc;ring
  rw [eq,abs_neg]
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left leng ep.le])

lemma uniform_true {m : ℝ} (hm : 2 ≤ m) (u : Uniform false m) : Uniform true (m/(m-1)) := by
  intro e ep; obtain ⟨k,h⟩ := u e ep
  refine ⟨k,?_⟩; intro t; let w:=tile (2*k) t
  have sum : ((w.count false):ℝ)+(w.count true)=(w.length:ℝ) := by exact_mod_cast zero_one w
  have mp : 0 < m-1 := by linarith
  have eq : deviation (m/(m-1)) true w= -deviation m false w/(m-1) := by
    unfold deviation; field_simp; linear_combination -m*sum
  change |deviation (m/(m-1)) true w| ≤ e*w.length
  rw [eq,abs_div,abs_neg,abs_of_pos mp,div_le_iff₀ mp]
  exact (h t).trans (le_mul_of_one_le_right (by positivity) (by linarith))

def tileBound (k : ℕ) := (tile k a).length+(tile k b).length+(tile k c).length

lemma max_length (k : ℕ) (t : Tile) : (tile k t).length  ≤  tileBound k := by
  cases t <;> unfold tileBound <;> omega

lemma hit_bound {bit w n p} (hit : Hit bit w n p) : p ≤ w.length ∧ n ≤ w.length := by
  obtain ⟨u,v,rfl,rfl,rfl⟩ := hit
  have h:=List.count_le_length (a:=bit) (l:=u);simp;omega

lemma hit_error (k : ℕ) {m e : ℝ} (ep : 0<e) {bit : Bool}
    (h : ∀ t, |deviation m bit (tile k t)| ≤ e*((tile k t).length:ℝ))
    (v : List Tile) {n p : ℕ} (hit : Hit bit (v.flatMap (tile k)) n p) :
    |(p:ℝ)-m*n| ≤ e*p+(1+|m|)*tileBound k := by
  induction v generalizing n p with
  | nil => obtain ⟨u,w,he,_,_⟩ := hit; simp at he
  | cons t v ih =>
    rcases hit_app hit with first|⟨i,j,rfl,rfl,rest⟩
    · obtain ⟨hp,hn⟩ := hit_bound first
      have hp' : (p:ℝ) ≤ tileBound k := by exact_mod_cast hp.trans (max_length k t)
      have hn' : (n:ℝ) ≤ tileBound k := by exact_mod_cast hn.trans (max_length k t)
      calc
        _  ≤  |(p:ℝ)|+|m*(n:ℝ)| := abs_sub _ _
        _  ≤  _ := by
          have pabs : |(p:ℝ)|=(p:ℝ) := abs_of_nonneg (by positivity)
          have nabs : |(n:ℝ)|=(n:ℝ) := abs_of_nonneg (by positivity)
          rw [abs_mul,pabs,nabs]
          nlinarith [mul_le_mul_of_nonneg_left hn' (abs_nonneg m),show 0 ≤ e*p by positivity]
    · push_cast
      rw [show (((tile k t).length:ℝ)+j)-m*(((tile k t).count bit:ℝ)+i)=
          deviation m bit (tile k t)+((j:ℝ)-m*i) by unfold deviation;ring]
      exact (abs_add_le ..).trans (by linarith [h t,ih rest])

lemma ratio_limit {o bit : Bool} {m : ℝ} (u : Uniform bit m)
    (hi : ∀ n : ℕ, 3 ≤ n → ratio o bit n  ≤  6) : Tendsto (ratio o bit) atTop (nhds m) := by
  apply Metric.tendsto_atTop.mpr; intro e ep
  obtain ⟨k,h⟩ := u (e/12) (by positivity)
  let C := (1+|m|)*tileBound (2*k)
  have H : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (nhds 0) := by
    simp_rw [div_eq_mul_inv]; simpa using (tendsto_const_nhds (x:=C)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.eventually_lt_const (show 0<e/2 by positivity))
  refine ⟨max N 3,?_⟩; intro n hn
  have h1 : 3 ≤ n := (le_max_right ..).trans hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨v,hw⟩ := cover (position_hit o bit (by omega : 0<n)) k
  have hh := hit_error (2*k) (by positivity : 0<e/12) h (seed o::v) hw
  have sm := (div_lt_iff₀ np).mp (hN n ((le_max_left ..).trans hn))
  have big := (div_le_iff₀ np).mp (hi n h1)
  change dist ((position o bit n:ℝ)/n) m < e
  rw [Real.dist_eq,div_sub' np.ne',mul_comm (n:ℝ) m,abs_div,abs_of_pos np,div_lt_iff₀ np]
  change |(position o bit n:ℝ)-m*n| ≤ (e/12)*(position o bit n:ℝ)+C at hh
  nlinarith [mul_le_mul_of_nonneg_left big ep.le]

end
end Kimberling

namespace Kimberling
open OMA.S_oeis_a288474 Tile Filter
noncomputable section

lemma to_lower {A B : ℤ} (hA : 0<A) {n p : ℕ} (hn : 0<n)
    (h : 0 ≤ svalue A (-B) n p) : (B:ℝ)/A ≤ (p:ℝ)/n := by
  unfold svalue at h
  rw [div_le_div_iff₀ (by exact_mod_cast hA) (by exact_mod_cast hn)]
  have H : (0:ℝ) ≤ A*(p:ℝ)+(-(B:ℝ))*n := by exact_mod_cast h
  linarith
lemma to_upper {A B : ℤ} (hA : 0<A) {n p : ℕ} (hn : 0<n)
    (h : 0 ≤ svalue (-A) B n p) : (p:ℝ)/n ≤ (B:ℝ)/A := by
  unfold svalue at h
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hA)]
  have H : (0:ℝ) ≤ -(A:ℝ)*(p:ℝ)+(B:ℝ)*n := by exact_mod_cast h
  linarith


lemma odd1range : extremal true true 1 6 1 (5/3) 2 := by
  refine ⟨?_,by norm_num [ratio,w3],by norm_num [ratio,w4]⟩
  intro n hn
  have np : 0<n := by omega
  have hit := position_hit true true np
  constructor
  · simpa [ratio] using to_lower (A:=3) (B:=5) (by norm_num) np (odd1low hit hn)
  · simpa [ratio] using to_upper (A:=1) (B:=2) (by norm_num) np (odd1high hit hn)

lemma odd0range : extremal true false 1 1 57 1 (139/57) := by
  refine ⟨?_,by norm_num [ratio,w5],by norm_num [ratio,w6]⟩
  intro n hn
  have np : 0<n := by omega
  have hit := position_hit true false np
  constructor
  · simpa [ratio] using to_lower (A:=1) (B:=1) (by norm_num) np (odd0low hit hn)
  · simpa [ratio] using to_upper (A:=57) (B:=139) (by norm_num) np (odd0high hit hn)

lemma even_disc {l : ℝ} (lo : 23429/10000 ≤ l) (hi : l ≤ 23430/10000) (lc : l^3=l^2+4*l-2)
    {bit n p} (h : Occurs false bit n p) : ∃ w : List Bool,
    w.count bit=n ∧ w.length=p ∧ 0≤disc l w := by
  obtain ⟨k,h⟩ := h
  have hh := hit_prefix (larger false k) h
  change Hit bit (tile (2*(k+1)) a) n p at hh
  obtain ⟨u,v,hw,rfl,rfl⟩ := hh
  refine ⟨u++[bit],by simp,by simp,?_⟩
  have hp : (u++[bit]).IsPrefix (tile (2*(k+1)) a) := ⟨v,by simp [hw]⟩
  simpa using (control lo hi lc k).sa (u++[bit]) hp

lemma even_bounds {l : ℝ} (lo : 23429/10000 ≤ l) (hi : l ≤ 23430/10000) (lc : l^3=l^2+4*l-2)
    (n : ℕ) (hn : 1≤n) : l/(l-1)≤ratio false true n ∧ ratio false true n ≤ 3 ∧
      1 ≤ ratio false false n ∧ ratio false false n ≤ l := by
  have np : 0<n := by omega
  have npr : 0<(n:ℝ) := by exact_mod_cast np
  have tt:=position_hit false true np;have ff:=position_hit false false np
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨w,wc,wl,hd⟩:=even_disc lo hi lc tt
    have sum : (w.count false:ℝ)+(w.count true:ℝ)=w.length := by exact_mod_cast zero_one w
    unfold disc at hd
    unfold ratio
    rw [div_le_div_iff₀ (by linarith : 0<l-1) npr,←wl,←wc]
    linear_combination hd + l*sum
  · simpa [ratio] using to_upper (A:=1) (B:=3) (by norm_num) np (even1high tt hn)
  · simpa [ratio] using to_lower (A:=1) (B:=1) (by norm_num) np (even0low ff hn)
  · obtain ⟨w,wc,wl,hd⟩:=even_disc lo hi lc ff
    unfold ratio
    rw [div_le_iff₀ npr,←wl,←wc]
    unfold disc at hd
    linarith

theorem result : ∃ m : ℝ, (2.34 ≤ m ∧ m < 2.35) ∧
    Filter.Tendsto (ratio true false) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - ratio true false n ∧ m - ratio true false n < 2 := by
  obtain ⟨l,lo,hi,lc⟩:=root_exists
  have odd0:=odd0range.1
  have uz:=uniform_false lo hi lc
  refine ⟨l, ⟨by linarith, by linarith⟩, ratio_limit uz ?_, ?_⟩
  · intro n hn; linarith [(odd0 n (by omega)).2]
  · intro n hn; obtain ⟨lb,ub⟩:=odd0 n hn; constructor <;> linarith

end
end Kimberling

theorem OMA.solution : type_of% @OMA.S_oeis_a288474.main := Kimberling.result
