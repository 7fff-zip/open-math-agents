import OMAStatements.S_oeis_a396760
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.SumTwoSquares

/-! # The least possible largest square in a four-square representation -/

namespace Conjectures.FourSquareBalance
open Classical
noncomputable section

def rep (n m : ℕ) := ∃ a b c d : ℕ,a^2+b^2+c^2+d^2=n ∧ a≤m ∧ b≤m ∧ c≤m ∧ d≤m

theorem exists_rep (n : ℕ) : ∃ m,rep n m := by
  obtain ⟨a,b,c,d,e⟩:=Nat.sum_four_squares n
  exact ⟨a+b+c+d,a,b,c,d,e,by omega,by omega,by omega,by omega⟩

def minimum (n : ℕ) := Nat.find (exists_rep n)
theorem min_rep (n : ℕ) : rep n (minimum n) := Nat.find_spec _
theorem min_le {n m : ℕ} (h : rep n m) : minimum n≤m := Nat.find_min' _ h
theorem rep_iff {n m : ℕ} : rep n m ↔ minimum n≤m := by
  refine ⟨min_le,?_⟩;intro h;obtain ⟨a,b,c,d,e,ha,hb,hc,hd⟩:=min_rep n
  exact ⟨a,b,c,d,e,by omega,by omega,by omega,by omega⟩

theorem size_bound (n : ℕ) : n≤4*(minimum n)^2 := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd⟩:=min_rep n
  have a':=Nat.pow_le_pow_left ha 2;have b':=Nat.pow_le_pow_left hb 2
  have c':=Nat.pow_le_pow_left hc 2;have d':=Nat.pow_le_pow_left hd 2
  omega

theorem sq_res (x : ℕ) : (x%2=0 ∧ (x^2%8=0 ∨ x^2%8=4)) ∨ (x%2=1 ∧ x^2%8=1) := by
  have h:=Nat.mod_lt x (by decide : 0<8)
  rw [Nat.pow_mod x 2 8]
  interval_cases e : x%8 <;> norm_num <;> omega

theorem even_coords {a b c d n : ℕ} (h : a^2+b^2+c^2+d^2=4*n) (even : n%2=0) :
    a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 := by
  have a':=sq_res a;have b':=sq_res b;have c':=sq_res c;have d':=sq_res d
  omega

theorem four_scale (n : ℕ) (hn : n%2=0) : minimum (4*n)=2*minimum n := by
  apply le_antisymm
  · obtain ⟨a,b,c,d,e,ha,hb,hc,hd⟩:=min_rep n
    apply min_le;refine ⟨2*a,2*b,2*c,2*d,?_,by omega,by omega,by omega,by omega⟩
    nlinarith
  · obtain ⟨a,b,c,d,e,ha,hb,hc,hd⟩:=min_rep (4*n)
    obtain ⟨a',b',c',d'⟩:=even_coords e hn
    have eq : (a/2)^2+(b/2)^2+(c/2)^2+(d/2)^2=n := by
      have h:=e
      rw [show a=2*(a/2) by omega,show b=2*(b/2) by omega,
        show c=2*(c/2) by omega,show d=2*(d/2) by omega] at h
      nlinarith
    have h:=min_le (m:=minimum (4*n)/2) (show rep n _ from
      ⟨a/2,b/2,c/2,d/2,eq,by omega,by omega,by omega,by omega⟩)
    omega

def ceiling (n : ℕ) := if n=0 then 0 else (n-1).sqrt/2+1
theorem ceiling_le (n m : ℕ) : ceiling n≤m ↔ n≤4*m^2 := by
  by_cases h : n=0
  · simp [ceiling,h]
  rw [ceiling,if_neg h,show ((n-1).sqrt/2+1≤m) ↔ (n-1).sqrt<2*m by omega,Nat.sqrt_lt']
  have a : (2*m)^2=4*m^2 := by ring
  omega

def gap (n : ℕ) := minimum n-ceiling n
def raw (n : ℕ) : ℝ := (minimum n:ℝ)-Real.sqrt n/2

theorem ceiling_spec (n : ℕ) : Real.sqrt n/2≤(ceiling n:ℝ) ∧
    (ceiling n:ℝ)<Real.sqrt n/2+1 := by
  have low:=(ceiling_le n (ceiling n)).mp le_rfl
  have lo : (n:ℝ)≤4*(ceiling n:ℝ)^2 := by exact_mod_cast low
  have root:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have rt:=Real.sqrt_nonneg (n:ℝ)
  constructor
  · nlinarith [Nat.cast_nonneg (α:=ℝ) (ceiling n)]
  · by_cases z : ceiling n=0
    · rw [z];push_cast;linarith
    · have prev : ¬ceiling n≤ceiling n-1 := by omega
      rw [ceiling_le] at prev
      have hi : 4*((ceiling n:ℝ)-1)^2<(n:ℝ) := by
        have t : 4*(ceiling n-1)^2<n := by omega
        have q : (4:ℝ)*((ceiling n-1:ℕ):ℝ)^2<(n:ℝ) := by exact_mod_cast t
        rwa [Nat.cast_sub (by omega : 1≤ceiling n),Nat.cast_one] at q
      nlinarith

theorem raw_bounds (n : ℕ) : (gap n:ℝ)≤raw n ∧ raw n<(gap n:ℝ)+1 := by
  have h:=(ceiling_le n (minimum n)).mpr (size_bound n)
  obtain ⟨l,u⟩:=ceiling_spec n
  rw [gap,Nat.cast_sub h,raw];constructor <;> linarith

theorem gap_mono_raw {a b : ℕ} (e : raw a≤raw b) : gap a≤gap b := by
  obtain ⟨l,_⟩:=raw_bounds a;obtain ⟨_,u⟩:=raw_bounds b
  by_contra! h
  have : (gap b:ℝ)+1≤(gap a:ℝ) := by exact_mod_cast h
  linarith

theorem gap_strict_raw {a b : ℕ} (e : raw a+1≤raw b) : gap a<gap b := by
  have u:=(raw_bounds b).2;have l:=(raw_bounds a).1
  exact_mod_cast (show (gap a:ℝ)<(gap b:ℝ) by linarith)

theorem raw_scale (n : ℕ) (h : n%2=0) : raw (4*n)=2*raw n := by
  rw [raw,raw,four_scale n h,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num;ring

end
end Conjectures.FourSquareBalance

/-! # Removing powers of four and checking the finite seed minima -/

namespace Conjectures.FourSquareBalance

theorem min_pow_four (n : ℕ) (hn : n%2=0) (k : ℕ) :
    minimum (n*4^k)=2^k*minimum n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n*4^(k+1)=4*(n*4^k) by ring,four_scale _ (by simp [Nat.mul_mod,hn]),ih,pow_succ]
    ring

theorem raw_pow_four (n : ℕ) (hn : n%2=0) (k : ℕ) :
    raw (n*4^k)=(2:ℝ)^k*raw n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n*4^(k+1)=4*(n*4^k) by ring,raw_scale _ (by simp [Nat.mul_mod,hn]),ih,pow_succ]
    ring

theorem sqrt_pow_four (n k : ℕ) :
    Real.sqrt (n*4^k:ℕ)=(2:ℝ)^k*Real.sqrt n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n*4^(k+1)=4*(n*4^k) by ring,Nat.cast_mul,Nat.cast_ofNat,
      Real.sqrt_mul (by norm_num : (0:ℝ)≤4),ih,pow_succ]
    norm_num;ring

theorem strip {n : ℕ} (hn : 0<n) : ∃ b k : ℕ,0<b ∧ b%8≠0 ∧
    (k=0 ∨ b%2=0) ∧ n=b*4^k := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases h : n%8=0
  · have eq : n=4*(n/4) := by omega
    obtain ⟨b,k,pos,good,hk,e⟩:=ih (n/4) (by omega) (by omega)
    have even : b%2=0 := by rcases hk with rfl|g;simp at e;omega;exact g
    exact ⟨b,k+1,pos,good,Or.inr even,by calc n=4*(n/4):=eq
                                              _=b*4^(k+1):=by rw [e];ring⟩
  · exact ⟨n,0,hn,h,Or.inl rfl,by simp⟩

def testRep (n m : ℕ) : Bool := (List.range (m+1)).any fun a =>
  (List.range (m+1)).any fun b => (List.range (m+1)).any fun c =>
    (List.range (m+1)).any fun d => decide (a^2+b^2+c^2+d^2=n)

theorem testRep_iff (n m : ℕ) : testRep n m=true ↔ rep n m := by
  simp only [testRep,List.any_eq_true,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,e⟩;exact ⟨a,b,c,d,e,ha,hb,hc,hd⟩
  · rintro ⟨a,b,c,d,e,ha,hb,hc,hd⟩;exact ⟨a,ha,b,hb,c,hc,d,hd,e⟩

theorem min_checked (n m : ℕ) (hm : 0<m) (atMost : testRep n m=true)
    (below : testRep n (m-1)=false) : minimum n=m := by
  have h:=min_le ((testRep_iff ..).mp atMost)
  have f : ¬minimum n≤m-1 := by
    intro t
    have := (testRep_iff ..).mpr (rep_iff.mpr t)
    simp_all
  omega

theorem min1 : minimum 1=1 := min_checked _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem min6 : minimum 6=2 := min_checked _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem min11 : minimum 11=3 := min_checked _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem min14 : minimum 14=3 := min_checked _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem min30 : minimum 30=4 := min_checked _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem min44 : minimum 44=5 := min_checked _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem min46 : minimum 46=5 := min_checked _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem min53 : minimum 53=6 := min_checked _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem min62 : minimum 62=6 := min_checked _ _ (by decide) (by decide +kernel) (by decide +kernel)

theorem min24 : minimum 24=4 := by rw [show 24=4*6 by decide,four_scale _ (by decide),min6]
theorem min56 : minimum 56=6 := by rw [show 56=4*14 by decide,four_scale _ (by decide),min14]
theorem min96 : minimum 96=8 := by rw [show 96=4*24 by decide,four_scale _ (by decide),min24]
theorem min176 : minimum 176=10 := by rw [show 176=4*44 by decide,four_scale _ (by decide),min44]
theorem min224 : minimum 224=12 := by rw [show 224=4*56 by decide,four_scale _ (by decide),min56]
theorem min384 : minimum 384=16 := by rw [show 384=4*96 by decide,four_scale _ (by decide),min96]

end Conjectures.FourSquareBalance

/-! # A uniform bound from Legendre's three-square theorem

Choose one coordinate equal to floor(sqrt(n/2)) or its successor.
For n not divisible by eight, a suitable parity makes the complement
an admissible sum of three squares. Each remaining coordinate is at
most floor(sqrt(n/2))+1.
-/

namespace Conjectures.FourSquareBalance

def ThreeSquares := ∀ n : ℕ,(¬∃ a b : ℕ,n=4^a*(8*b+7)) →
  ∃ x y z : ℕ,x^2+y^2+z^2=n

theorem parity_choice {n : ℕ} (good : n%8≠0) (t : ℕ) :
    ∃ x, (x=t ∨ x=t+1) ∧ (n+8-x^2%8)%8 ∈ ([1,2,3,5,6]:List ℕ) := by
  have choose (p : ℕ) (hp : p<2) : ∃ x,(x=t ∨ x=t+1) ∧ x%2=p := by
    by_cases h : t%2=p
    · exact ⟨t,Or.inl rfl,h⟩
    · exact ⟨t+1,Or.inr rfl,by omega⟩
  let p := if n%8=1 ∨ n%8=5 then 0 else 1
  obtain ⟨x,where_,hx⟩:=choose p (by dsimp [p];split <;> omega)
  refine ⟨x,where_,?_⟩
  have hs:=sq_res x
  dsimp [p] at hx
  simp only [List.mem_cons,List.mem_singleton]
  split_ifs at hx <;> omega

theorem primitive_upper (three : ThreeSquares) {n : ℕ} (hn : 18≤n) (good : n%8≠0) :
    minimum n≤(n/2).sqrt+1 := by
  let t:=(n/2).sqrt
  have low : t^2≤n/2 := Nat.sqrt_le' _
  have high : n/2<(t+1)^2 := Nat.lt_succ_sqrt' _
  have ht : 3≤t := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨x,hx,mod⟩:=parity_choice good t
  have xb : x≤t+1 := by omega
  have xx : x^2≤n := by
    have := Nat.pow_le_pow_left xb 2
    have : (t+1)^2≤2*t^2 := by nlinarith [Nat.mul_le_mul (show 3≤t by omega) (show 3≤t by omega)]
    omega
  have congr : (n-x^2)%8=(n+8-x^2%8)%8 := by omega
  rw [←congr] at mod
  have avoid (u : ℕ) (m : u%8 ∈ ([1,2,3,5,6]:List ℕ)) : ¬∃ a b : ℕ,u=4^a*(8*b+7) := by
    simp at m
    rintro ⟨a,b,e⟩
    cases a with
    | zero => simp only [pow_zero,one_mul] at e;omega
    | succ a =>
      have dv : 4∣u := ⟨4^a*(8*b+7),by rw [e,pow_succ 4 a];ring⟩
      obtain ⟨j,ej⟩:=dv;omega
  have ok:=avoid (n-x^2) mod
  obtain ⟨y,z,w,e⟩:=three _ ok
  have xs : t^2≤x^2 := Nat.pow_le_pow_left (by omega : t≤x) 2
  have nh : n<2*(t+1)^2 := by omega
  have add:=Nat.sub_add_cancel xx
  have lim : n-x^2<(t+2)^2 := by nlinarith
  have small (a : ℕ) (ha : a^2≤n-x^2) : a≤t+1 := by
    by_contra! h
    have :=Nat.pow_le_pow_left (by omega : t+2≤a) 2
    omega
  exact min_le ⟨x,y,z,w,by omega,xb,small y (by omega),small z (by omega),small w (by omega)⟩

theorem large_bound (three : ThreeSquares) {n : ℕ} (hn : 4608≤n) (h : n%8≠0) :
    324*(minimum n)^2≤169*n := by
  let t := (n/2).sqrt
  have ht : 48≤t := Nat.le_sqrt'.mpr (by omega)
  have l : t^2≤n/2 := Nat.sqrt_le' _
  have up:=primitive_upper three (by omega : 18≤n) h
  have sq:=Nat.pow_le_pow_left up 2
  change minimum n^2≤(t+1)^2 at sq
  have aux : 324*(t+1)^2≤338*t^2 := by
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le ht
    rw [hv];nlinarith
  omega

end Conjectures.FourSquareBalance

/-! # Comparing the three record candidates across each power-of-four interval -/

namespace Conjectures.FourSquareBalance

theorem sqrt_bracket (n a b : ℕ) (l : a^2≤10000*n) (u : 10000*n≤b^2) :
    (a:ℝ)/100≤Real.sqrt n ∧ Real.sqrt n≤(b:ℝ)/100 := by
  have lo : (a:ℝ)^2≤10000*(n:ℝ) := by exact_mod_cast l
  have hi : 10000*(n:ℝ)≤(b:ℝ)^2 := by exact_mod_cast u
  have rt:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have nn:=Real.sqrt_nonneg (n:ℝ)
  have pa:=Nat.cast_nonneg (α:=ℝ) a;have pb:=Nat.cast_nonneg (α:=ℝ) b
  constructor <;> nlinarith

theorem raw_small {n : ℕ} (h : 324*(minimum n)^2≤169*n) :
    raw n≤(2/9:ℝ)*Real.sqrt n := by
  have h' : (324:ℝ)*(minimum n:ℝ)^2≤169*(n:ℝ) := by exact_mod_cast h
  have r:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have nn:=Real.sqrt_nonneg (n:ℝ)
  have m:=Nat.cast_nonneg (α:=ℝ) (minimum n)
  unfold raw;nlinarith

theorem room_right : (2/9:ℝ)*Real.sqrt 176≤raw 96 := by
  simp only [raw,min96,Nat.cast_ofNat]
  have h:=sqrt_bracket 96 979 980 (by decide) (by decide)
  have g:=sqrt_bracket 176 1326 1327 (by decide) (by decide)
  push_cast at *;linarith [h.2,g.2]
theorem room_middle : (2/9:ℝ)*Real.sqrt 224≤raw 176 := by
  simp only [raw,min176,Nat.cast_ofNat]
  have h:=sqrt_bracket 176 1326 1327 (by decide) (by decide)
  have g:=sqrt_bracket 224 1496 1497 (by decide) (by decide)
  push_cast at *;linarith [h.2,g.2]
theorem room_last : (2/9:ℝ)*Real.sqrt 384≤raw 224 := by
  simp only [raw,min224,Nat.cast_ofNat]
  have h:=sqrt_bracket 224 1496 1497 (by decide) (by decide)
  have g:=sqrt_bracket 384 1959 1960 (by decide) (by decide)
  push_cast at *;linarith [h.2,g.2]

theorem jump_one : 1≤4*(raw 176-raw 96) := by
  simp only [raw,min96,min176,Nat.cast_ofNat]
  have h:=sqrt_bracket 96 979 980 (by decide) (by decide)
  have g:=sqrt_bracket 176 1326 1327 (by decide) (by decide)
  push_cast at *;linarith [h.1,g.2]
theorem jump_two : 1≤4*(raw 224-raw 176) := by
  simp only [raw,min176,min224,Nat.cast_ofNat]
  have h:=sqrt_bracket 176 1326 1327 (by decide) (by decide)
  have g:=sqrt_bracket 224 1496 1497 (by decide) (by decide)
  push_cast at *;linarith [h.1,g.2]
theorem jump_three : 1≤4*(raw 384-raw 224) := by
  simp only [raw,min224,min384,Nat.cast_ofNat]
  have h:=sqrt_bracket 224 1496 1497 (by decide) (by decide)
  have g:=sqrt_bracket 384 1959 1960 (by decide) (by decide)
  push_cast at *;linarith [h.1,g.2]

theorem exceptional30 : raw 30≤raw 24 := by
  simp only [raw,min30,min24,Nat.cast_ofNat]
  have h:=sqrt_bracket 30 547 548 (by decide) (by decide)
  have g:=sqrt_bracket 24 489 490 (by decide) (by decide)
  push_cast at *;linarith [h.1,g.2]
theorem exceptional46 : raw 46≤raw 44 := by
  simp only [raw,min46,min44,Nat.cast_ofNat]
  have h:=sqrt_bracket 46 678 679 (by decide) (by decide)
  have g:=sqrt_bracket 44 663 664 (by decide) (by decide)
  push_cast at *;linarith [h.1,g.2]
theorem exceptional62 : raw 62≤raw 56 := by
  simp only [raw,min62,min56,Nat.cast_ofNat]
  have h:=sqrt_bracket 62 787 788 (by decide) (by decide)
  have g:=sqrt_bracket 56 748 749 (by decide) (by decide)
  push_cast at *;linarith [h.1,g.2]

theorem band {n : ℕ} (hn : 96≤n) :
    ∃ m,96*4^m≤n ∧ n<384*4^m := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases small : n<384
  · exact ⟨0,by simpa using hn,by simpa using small⟩
  obtain ⟨m,h,u⟩:=ih (n/4) (by omega) (by omega)
  use m+1;rw [pow_succ];omega

theorem scaled_room {n a b : ℕ} (ha : a%2=0) (k : ℕ)
    (sz : n≤b*4^k) (small : raw n≤(2/9:ℝ)*Real.sqrt n)
    (room : (2/9:ℝ)*Real.sqrt b≤raw a) : gap n≤gap (a*4^k) := by
  apply gap_mono_raw
  have h:=Real.sqrt_le_sqrt (show (n:ℝ)≤((b*4^k:ℕ):ℝ) by exact_mod_cast sz)
  rw [sqrt_pow_four] at h
  rw [raw_pow_four a ha k]
  have right:=mul_le_mul_of_nonneg_left room (by positivity : (0:ℝ)≤2^k)
  linarith

theorem scaled_jump {a b : ℕ} (ha : a%2=0) (hb : b%2=0) {k : ℕ} (hk : 2≤k)
    (h : 1≤4*(raw b-raw a)) : gap (a*4^k)<gap (b*4^k) := by
  apply gap_strict_raw
  rw [raw_pow_four a ha,raw_pow_four b hb]
  have m : (4:ℝ)≤2^k := by calc (4:ℝ)=2^2 := by norm_num
                                 _≤2^k := pow_le_pow_right₀ (by norm_num) hk
  nlinarith [mul_nonneg (sub_nonneg.mpr m) (show 0≤raw b-raw a by linarith)]

end Conjectures.FourSquareBalance

/-! # Finite four-square witnesses for the record proof

Each packed integer gives four nonnegative coordinates in base 64,
in increasing order. Lean checks the sum of their squares and the
upper bounds used in the proof. The table covers 0 through 4607.
-/

namespace Conjectures.FourSquareBalance

def exception (n : ℕ) := (n≤269 ∧ n%2=1) ∨ n=6 ∨ n=14 ∨ n=30 ∨ n=44 ∨ n=46 ∨ n=62
def earlyMax (n : ℕ) := if n<11 then 0 else if n<53 then 1 else if n<96 then 2
  else if n<224 then 3 else if n<384 then 4 else if n<896 then 6 else if n<1536 then 9 else 12

def certified (n v : ℕ) : Prop :=
  let a:=v%64
  let b:=v/64%64
  let c:=v/4096%64
  let d:=v/262144
  a^2+b^2+c^2+d^2=n ∧ a≤d ∧ b≤d ∧ c≤d ∧
    (n%8=0 ∨ exception n ∨ 324*d^2≤169*n) ∧ (2816≤n ∨ d-ceiling n≤earlyMax n)
instance (n v : ℕ) : Decidable (certified n v) := by unfold certified exception;infer_instance

def readCode (packed j : ℕ) := (packed >>> (24*j))%16777216
def validChunk (base packed : ℕ) : Bool :=
  (List.range 64).all (fun i => decide (certified (base+i) (readCode packed i)))

theorem chunk_spec {base packed : ℕ} (h : validChunk base packed=true)
    {j : ℕ} (hj : j<64) : certified (base+j) (readCode packed j) := by
  have e:=(List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  exact of_decide_eq_true e

end Conjectures.FourSquareBalance

/-! # Four-square witnesses for 0 through 767 -/

namespace Conjectures.FourSquareBalance

def chunk0 : ℕ := 0x1450c21840c11441021450c11440c31441011041031840801450811440c21830821041021440c11040c31041011041001430c21440811040c21430c11030c31040c11040c01040821430811030c21040810c30c31030c11030c01030821040000c30c21030811030800c30c10c30c00c30821020811020800c30810c30800c20820c30410c30400c20810c20800820820c20410c20400820810820800c1040082041082040082000081041081040081000041041041040041000040000000000
theorem checked0 : validChunk 0 chunk0=true := by decide +kernel

def chunk1 : ℕ := 0x1c71421c61441c61821861841c71031861451c61802061021c61431c71021861831c70c31c51441c61421861441861821851451c61031861811861801c70c01861431c61021861041c51421851441861421451451c51031861411861032041001851431c51021851041861021451441851421861011861001851411851031860c21451431c40c31451041851021860821451421851011841031451411451031850c21441041841021850c11451021841011450c31451011441031840c2104104
theorem checked1 : validChunk 64 chunk1=true := by decide +kernel

def chunk2 : ℕ := 0x2471852481832081852471c32071c52081c32071862881021c71c62471842081c22081842471c02071c42081c02861822471832071852081831c71c52071c31c71862081442081822461452071c22071842081801c71c42071c02061852081041c71852071831c61861c71c32471032071442071822061841c71c21c71842071801c71451c71c01c61852061831861861c71832071422061442061821c71441c71821c61842061801c61451c71801861851c71432070c31c6183206142208000
theorem checked2 : validChunk 128 chunk2=true := by decide +kernel

def chunk3 : ℕ := 0x2891c528920328820524924324920528a1452881c63081822491c62891c42482062492412481c724920420820728a1822891c32881c52882032491c52492032482052891842882022891452481c62881c42082062491c42081c72482043081002491852881c32871862491c32481c52482032082052881842471c62491842081c62491452071c72481c42482002082042491832481852881442471c52481c32081c52082032081862491812071c62481841c71c72471c42481c02081c4208200
theorem checked3 : validChunk 192 chunk3=true := by decide +kernel

def chunk4 : ℕ := 0x2c92462ca24428a24628a2842c92072cb18628a20730a2022892472ca2052892082c924524924828a24530920428a2822ca2412c920628a28128a2062c924428924628a24430a1842ca1c52892072ca1862492472c920524920828a2053082042892452ca1c428a1c62c92412c81c728a24128920628a2042492462892442882072c91c524920728a1c524820828a1862892432892053081852492452c91c42891c628a1c42882062892412492062892042491c72492442482072c8186208208
theorem checked4 : validChunk 256 chunk4=true := by decide +kernel

def chunk5 : ℕ := 0x2ca24930b24628a28930a2862cb2c42cb28630c20538a20434a24530a24730c1c62cb24730b2452ca28730a28530c2042cb2852ca24830b20628a2882cb2c028a24930a24630a2842cb2462cb2842ca28630c2022cb20730b20530920830c2002ca24730a24528a2872cb2452c92482ca28528a24830a2062892492cb20630a2442cb1c72cb2442ca2462ca28428a2863491c62ca20730a2052c92472cb20528a24730a1c628a2082ca24528924828a2852492492cb2402ca2812ca20630c104
theorem checked5 : validChunk 320 chunk5=true := by decide +kernel

def chunk6 : ℕ := 0x34b2c630b28930c2c62cb2c934c2472cb28a30c30338c20634b28734c28530c28730c30230b2c730c2c530c24830c30034a24934c24630b28834d2432cb2c834b28630a28930c2862cb28930b2c62ca28a34b24734c24530c24734c28230c20834b28530b28730c2852cb2c730b2c530b24830c2c030a28834b2462cb28830c2462cb24934b2072ca28930b28628a28a2cb2c634c1c630c28334b24530b24730c24530a28730c2822cb28730b28530a2482cb2c52cb24830b2c02ca288408200
theorem checked6 : validChunk 384 chunk6=true := by decide +kernel

def chunk7 : ℕ := 0x34b2ca38c2c730c2ca34d2c730b2cb34c30738e20738c2883cb2c634d28838d28634d2493cc24734c2c838c2c630c30834d2c634c28934c30634b2c934d30330c2c938c28730c28a34d28730b2ca38c2482cb2cb34c2c734c30530c30740c20438b24938d20734c28838c28634b2c834d28630c2c838e20434b28934c2c630c28930c30630b2c934c30330b28a38e1862cb2ca34c28734c30234b2c734c2c530c2c730c30538c28434d24634b28838b28630c28834d20730b2c834c28630c304
theorem checked7 : validChunk 448 chunk7=true := by decide +kernel

def chunk8 : ℕ := 0x3cd2893cd30638d30838e30634d34838d3463cc28a40e28438d2c93ce24838c3093cd2c734d30938e2c738c2ca40c30434d2ca38d30734c30a34d34734c2cb38e24930c30b38e3043cd2c638d2c838e2c638c3083cd30334d30838d30640c30034d34638c2c938e28734d2c93cc2c734c30938e24838e30038d2c734c2ca38c30730c30a34d30730c2cb38d28838e28638d2493cc2c638c2c83cd24734d2c838d2c634c30838c30634d28934d30638b28a34d34334c2c938d28730c309410000
theorem checked8 : validChunk 512 chunk8=true := by decide +kernel

def chunk9 : ℕ := 0x3ce3473cd30a38e38738e30a3cf2c838d34a3ce38440e3063cf28938d30b3ce30834d34b3cd34834d30c38e34838e3863ce2c940e2c73ce28a3cf2c73cd3093ce38138e30940e28838d3493ce30738e2ca3cd3473cc2cb38e34738d30a40c30834d34a3ce2c838c30b38e38434d30b3cd30834c30c38e3083cd34638d34838e3463cd2c93cf24838e2c940c30738e28a3ce2c738d30938e38134d3493cd30738d2ca38e30738c30a38d34734d30a3ce30434d2cb3cd2c834c30b38e2c830c30c
theorem checked9 : validChunk 576 chunk9=true := by decide +kernel

def chunk10 : ℕ := 0x38d34d40e34948d3083cf34940f3473ce38940e38740e30a3cf3873cf30a40f3843cf2cb3cf3c43ce34a40f30838e38a44e2c93ce30b40e3483cd34b3cf34838e34b3ce38838e30c3cf3c238d34c40e30934d34d3cf30940f30740e2ca4103043ce34940e34738e3893cf34740d2cb3ce3873ce30a40e3843cd34a3cf38438e34a40e3083cd30b3cf30838e30b41030038d34b3ce34838d30c38e38834d34c3cf28a40e38140e3803cf3813ce30940e3073cd3493cf30738e34940f304410208
theorem checked10 : validChunk 640 chunk10=true := by decide +kernel

def chunk11 : ℕ := 0x3cf38b4502ca40e34c44f3493cf34c4103493ce38c4903063ce34d40f38938e38d3cf3c940f3c74102cb4103c448e38645134240f34a48f28a40e38a44f3483cf38a41034841038644f3c240e34b40f3883cf34b3cf3c83ce38b41030951020444e3493ce34c4102ca38e38c40f34938e34d40e38948e3083cf38940f38740f30a3cf3c740f2cb40f3c440e34a4103083cf34a44e3483ce38a44f2c93cf30b40f34840d30c40e3883ce34b3cf38838e38b4103803cd34c40f30938e34c50c304
theorem checked11 : validChunk 704 chunk11=true := by decide +kernel

end Conjectures.FourSquareBalance

/-! # Four-square witnesses for 768 through 1535 -/

namespace Conjectures.FourSquareBalance

def chunk12 : ℕ := 0x44f38b49034941038b45134940f3cb45040541034c49030a44e34d45038940f38c44f3c93cf3cc4103c940e38d48e38a3cf38d45034a3ce38e4513c345134844f38a48f38841038a4513c240f3ca45038841040644f3c841034b4103c841030c4512ca40f38b48e3893cf3cb45034940f34c41040540e38c44f3893cf38c4103893cf34d40f3c93ce38d48e30b38e38e44f34a48f34841034a4512c944f30b45034840f38a4903803cf3ca44f3884103c641038840f34b40f3c840e38b410400
theorem checked12 : validChunk 768 chunk12=true := by decide +kernel

def chunk13 : ℕ := 0x45138b49140549034c4514454503cb49138941040b51038648f34d4903c945038c4513c944f3cc4504094103cc49238644f38d49130b41038d45144340f3cd45138a40f38e4904063cf3ce4503ca4903c841040a4513c845130c45040851030849134945038b49040544f3cb4514054103cb49038949230845138944f38c49234641038c4503c940f3cc41040949228a45134a40f38d48f38a3cf3cd45130b3cf38e45038a49038844f3ca4513884103ca49040045034b4503c845030c410408
theorem checked13 : validChunk 832 chunk13=true := by decide +kernel

def chunk14 : ℕ := 0x4913cb51134a49040b4d13c945140b4923c949138c51038a49134d4914094903cc4514494513cc49244345040c49238a45138d4d03ca48f38e4924064503cd4913ca41040d49040a44f3ce45140a4103ce4cf3cb40f3cf49138b4924055104044914454903cb4923894513cb4d03c945040b50f38a49038c4913c945138c49040945134d4514094503cc49230b41040c49144345038d49138a44f3cd4d034b4103cd4903ca41038e4513ca40f3ce45040a3cf3cf4cf34c45140849038b610200
theorem checked14 : validChunk 896 chunk14=true := by decide +kernel

def chunk15 : ℕ := 0x49144b4d24094924874d14494d13cc4924494923cc5124064d138d4d340649140c4d334b45144c4d23ca4d038e4924864913cd4d140a49040d49240a45140d49144a4903ce51428a4513ce4d234c45040e4d13cb4503cf4923cb41040f6103044d23c949140b51230b45144b4d140949234d4924095123884914494913cc49248349040c4d340145140c4d24064924824d13ca4903cd4923ca4513cd50f3cb45040d49140a49240845144a4503ce49238b41040e4d03cb4103cf49234c514304
theorem checked15 : validChunk 960 chunk15=true := by decide +kernel

def chunk16 : ℕ := 0x4d338d5133ca4d240c4d34c14d144c4d348649244c51240a4d23cd4d340a4d238e5513cb4d140d4d244a49240d49248a49144d5123cb4923ce4d33cb4d03cf51140b49140e51238c45144e4d240b49040f4d144b45140f49244b45041051040c4d24494d23cc49248951248251334b4d140c5123ca49240c4d33ca49144c4d24864d13cd5503cb4923cd4d240a49238e4d144a49140d49244a45144d4d334c4913ce51040b49040e4d23cb45140e51138c4513cf4d140b45040f49240b410410
theorem checked16 : validChunk 1024 chunk16=true := by decide +kernel

def chunk17 : ℕ := 0x5513ce51344a51240d51248a4d340d4d348a5123ce5943884d244d55240b49248d51438c5113cf51340b4d240e5924824d144e51244b49244e4d344b4d140f4d248b49240f51448249144f51338d49141051240c4514504d340c5134865144084d34c64d244c51340a49248c55334c4d338e51244a5124884d344a4d240d4d248a4d144d5133cb49244d51440759238a55234d4d140e51240b49240e4d340b49144e51248751438a4d244b49140f49248b45144f4d33cc45141051140c51430c
theorem checked17 : validChunk 1088 chunk17=true := by decide +kernel

def chunk18 : ℕ := 0x4d348d55448751340e55344b5133cf51444b51244e59240c4d344e51348b4d248e4d34cb4d340f55340c51141051440c4d244f55244c49248f5533cd4d145051344c49245051248c4914514d348c51444a5144885543cb51340d51348a6143084d34ca51244d55438c4d344d55340b4d248d51440b51240e55244b4d340e5144874d33cf51344b4d244e51248b49248e4d348b4d240f51438d4d144f55144c49244f51340c4924105523cd49145051244c4514514d344c55244a4d248c610408
theorem checked18 : validChunk 1152 chunk18=true := by decide +kernel

def chunk19 : ℕ := 0x4d34ce59344c5524105553cd51344f55444c51248f5944884d348f55348c51245051448c4d34505134cc4d24905145084d24515543ce49249155344d55540b51444d55450459630c55548751348d59248b4d34cd55444b5143cf51450761440455348b51344e51448b51248e5134cb4d348e55440c59440a5933cd51244f59338e4d344f55344c4d248f51444c59248a5554854d245051348c4924904d34cc49245151440d51448a55244d5134ca5143ce55534d51344d55440b51248d514504
theorem checked19 : validChunk 1216 chunk19=true := by decide +kernel

def chunk20 : ℕ := 0x55245159444d51349055544d4d34d059348d51249159440e4d349155448d4d24925534cd5555075144cd59448b59248e55548b55444e59540c5554c95544cb55348e51450b51448e5953cd5134ce59444c55344f55544c51444f59348c5144105954c551348f55448c4d34cf5534cc5134505144cc5124905553ce4d349059248d4d345155444d4d249159340e49249255348d59444b51448d55544b5134cd55450759240f59450255344e55448b51444e5534cb55340f5144cb51348e618208
theorem checked20 : validChunk 1280 chunk20=true := by decide +kernel

def chunk21 : ℕ := 0x4d34d259540f59450b55554955550b55548e59644c61448a5d64c55544ce5d448c51450e5d34cc55541059548c59648a59554555448f5944cc5534cf5554cc5144cf55450c59450a59544d5534905d440e5144905d43cf5134d059448d61440c55548d5134915964894d34d15544cd4d349251450d59640c55544e5944cb59348e5554cb55540f55450b55448e59638e5534ce59544c5144ce59648855444f5964c555441059448c55348f55548c51448f5555455134cf5544cc51445051450c
theorem checked21 : validChunk 1344 chunk21=true := by decide +kernel

def chunk22 : ℕ := 0x5d644d5944cf59550c5554cf55554c55450f5d640e5944905d548d55549059648d5554515d44cd5544d061348e5145105954cd55449159450d5534d155550d5144d159640f5144925955495134d259548e4d34d35d444f6134cc5944ce6145085554ce5d548c55450e59648c5d345059654559448f59650855548f5954cc59445059450c5544cf55550c51450f61840455554a5d448d55449059640e5534d059548d5144d061640a5534915944cd5144915554cd5134d155450d513492618400
theorem checked22 : validChunk 1408 chunk22=true := by decide +kernel

def chunk23 : ℕ := 0x59554d5944d15965895554d161544f55451161541061648c5d54ce5544d25964ce5145126134cf5144d359550e61450c55554e5d64cc59648f5965885d44cf5d550c59645059650c5954cf59554c59450f5d73cf55550f5d648d59549071440859545161544e5944d05d54cd5554d05964cd55451061448e55549159550d59349255554d5544d159654951451159648e5534d25d44ce5144d25d544f5134d35954ce5d648c59450e5d654555550e5965855d34cf5d54cc59548f5964cc618408
theorem checked23 : validChunk 1472 chunk23=true := by decide +kernel

end Conjectures.FourSquareBalance

/-! # Four-square witnesses for 1536 through 2303 -/

namespace Conjectures.FourSquareBalance

def chunk24 : ℕ := 0x5d64cf5d654c5d658a59658c5d550f6184c959650f69838c59554f6164cd6144915d74cd5d54d061550d5964d069648a5d54915d650d5955105d554d55555059654d5d449261848a5954d16154ce5945115d744f5555115d64ce5944d26185045554d25d550e55451259650e5544d359554e51451361650a65548d5d64505d650c5d54cf5d554c5964cf59654c59658a5d748d59550f6184c655554f6154cd59645161450d6165805d64cd5954d061640f5945105d550d55551059650d810400
theorem checked24 : validChunk 1536 chunk24=true := by decide +kernel

def chunk25 : ℕ := 0x5d64d16174ce5d649265944b5d551165648f59651161650e5955515d750e5964d261850a5d44d35d654e59551259658e5555526164cf5945135d74cf5555135d758a5545146164906564cd5d650f61844e5d554f6174cd59654f61840f6145106565495d64d061650d65554b5d750d5d55106165895965105d654d59555059658d5d54d161744f5964d16164ce5964925d74ce59551161550e5555516544cf5954d25d650e5945125d554e55551259654e5554d35d745055451361450f514514
theorem checked25 : validChunk 1600 chunk25=true := by decide +kernel

def chunk26 : ℕ := 0x59555361654f5955145d754f5555545d658f61850d69848c65654d61749161858961651061754d5d751061658d69a4865d758d5d65506184ce5965906595445d749265650e69650c65554e5d651161750e5d555165745059655161654e61850c5d754e5d55125d658e5965126174cf59555261758a61658c5d75ca59551361650f5555535d750f5555146185c069648e5d654f65650d59658f65554d5d74d061750d61551061848e5d749161654d5d65105d754d5d55505d658d596550618410
theorem checked26 : validChunk 1664 chunk26=true := by decide +kernel

def chunk27 : ℕ := 0x65754e61655161854e5d75516584cf5d659161758e6165125d75ce5d75126185ca5d74d365750f5d655261850f59659265654f5d65136955105d555361754f59655361658f5965145d758f59555461849155555565555061854d61751071840c6564d161758d6165505d75cd5d755069554e5d659069850a6554d265750e61651161850e5d751165654e6164d26186045d655161754e59659161658e6154d35d758e5d651261858a5d55526175ca5965526184905d551361750f596513618600
theorem checked27 : validChunk 1728 chunk27=true := by decide +kernel

def chunk28 : ℕ := 0x65958b5d655469749259659465755059655561855069850e69555165950e6175906986045d75d065960461851169658e65655165854e6184d26594cf61755165758e61659161858e5d75916175ce61751261860a6174d365850f6165527185085d75526974d05d659265754f5d751361854f6155146965105d655361758f5965935d75cf5d555465751059655461851059555565655061858d6574d16175cd61755069750e61659065948f5d759065850e655551659450617511658604618608
theorem checked28 : validChunk 1792 chunk28=true := by decide +kernel

def chunk29 : ℕ := 0x65755269854f61855265954f65751369758f61759271a40e5d75d265858f6565146575cf6175536185cf61659371850c5d75936975506165546594d15d75546585505d659469a50c5d65556575905965956185906596446175d069854e71c40865954e6584d269758e6575516d750f61855165858e69858c6575ce6175916185ce5d75d165950f6184d369a50b61860c69754f61755269658f61659265854f5d759269849169860665758f61655361858f5d75536175cf5d659365851071c30c
theorem checked29 : validChunk 1856 chunk29=true := by decide +kernel

def chunk30 : ℕ := 0x5d75956985515d65966595516d950f6975916985ce6985126595ce65859165860e6575d16d854f6185d169a4d069659269954f65855269a49169a6066db4cc65759269858f61859265958f6175d26995106575536585cf61855361860f6185146994d16175936985505d75d36595506175546975906165946d65515d75946585905d75556575d05d65956185d05965966594d26d85ca69659169858e65855165958e69751269860a6575916585ce61859161860e6175d16d658f65860c818408
theorem checked30 : validChunk 1920 chunk30=true := by decide +kernel

def chunk31 : ℕ := 0x69964b6585936d85906575d36d75d06185d369959071858e6d94d26575946985d06185946595d06175d465861069a58e69955161759569a6815d75d56d84d35d759669859169860e65959165960e69960c6d954f6585d169a54f6186117185106595526d858f6975926d75cf65951369958f65859269a5106575d26985cf6185d26595cf65855365860f65851469a49265759369955061859365964b6175d36d85116185546985906565556595906175946d75515d75d46585d0616595618610
theorem checked31 : validChunk 1984 chunk31=true := by decide +kernel

def chunk32 : ℕ := 0x6d75d271a4d16995926d95cf6d855369a5cf6985d279858c6595d269960f65861265964f6d755469a64b69859379a48e6595936d959069855469a5906585d36d85d061861371a58c6975556995d06585946986106575d46596106185d471860c6575956d859161859569a5126175d569959161759669a60c5d75d66985d171858f6595d17175cf65861171951069a6866d958f69951369a58f6985926d85cf65959271855071a50e6995cf6585d269860f61861265960f65951469a550820000
theorem checked32 : validChunk 2048 chunk32=true := by decide +kernel

def chunk33 : ℕ := 0x6595956da64c69759669a68c6585d569a5d16186157185926575d66996116185d66596516175d76d959271860f69a5926da5cf6d85d271a5506d95536d960f6995d269a60f69861269964f65961269a68b6d75d36db5116995936da59071c6006db4d26985d371b58c6595d36d95d065861369a5d06985946da5516595946996106595556596506585d46da5126186146d959165859569a5916575d56d85d16185d569a64c6185966995d16175d66986115d75d76596116da58f69a51371c50c
theorem checked33 : validChunk 2112 chunk33=true := by decide +kernel

def chunk34 : ℕ := 0x7595916996136da6106596536d965069a55569a65071a60e6db5916995d471a64c6986146db64c6596146da68c69a68e6da5d16985d571a5136595d56d961165861569a61171c4926996516585d66da5926186167195536185d771951471c6086d95d26da60f69a5d26d964f6db60d69a64f69961271a5906596526db59069a5936db6c36d85d37195d069a5547186106995d36da5d06986136db5516596136d961069959469a6106995556996506985d46db4d36595d46da591658614818600
theorem checked34 : validChunk 2176 chunk34=true := by decide +kernel

def chunk35 : ℕ := 0x6d965275a5d069a65275b5516db55471b5d071861379a60c6da5d375b51271959471a6106d96136db61069a61371c60c6996536da65071859569a6906d95d471b64c69a5d471a68c6d95956db68c6996146db5d16596547196116d859681c5086995d56da6116986156d965165961569a6516985d679c4906595d67195d26586166db5536585d76da5d261861779a58e6da64f6d961269a68f69a6126db6c869965275861071c58e75a5516da55471a5d06d95d36db5d069a5d3719610818608
theorem checked35 : validChunk 2240 chunk35=true := by decide +kernel

end Conjectures.FourSquareBalance

/-! # Four-square witnesses for 2304 through 3071 -/

namespace Conjectures.FourSquareBalance

def chunk36 : ℕ := 0x69965571b5d269a5d675b64d6d85d771c64d69961671a6126596566db6126986176db6cd6596176da65265861869a69279b4d371a5d375a6106db5d375965071961371b61071a59475b5916da61371a6506d96536db65069a6536da69071861475a5d16da5d471b68c71a68e6db6cc6d961471c51369a61475b68969965471a6116d95d56db61169a5d571b59269a5966da65169961569a69165965571b5536995d671a5d26986166db5d26596167196126595d771b64d6586176da612618618
theorem checked36 : validChunk 2304 chunk36=true := by decide +kernel

def chunk37 : ℕ := 0x75a6516da65479a5d269a69471b6516db59671a69179c5906db6916da61571c5d26d965575c64d69a65575a61271c7087596526d961671b61269a61671b6cd69965671a65279a6106db6526996176da69265965771b5d365961871c70771c61075a55575a65071a61379a68c6db61371b65075861471a6906da6536db69069a69371c68c6db5d471b6cc71961479a5926db59575a6116da6147596516d965471b61169a65471c5926da5d571a6516da5966db6516d96156da69169a61571c514
theorem checked37 : validChunk 2368 chunk37=true := by decide +kernel

def chunk38 : ℕ := 0x6db69379b61171c59575d6c975965475c61171b61481c58e75a5d579c55371a65475b6516db65471c6516da69479e58e7595d671b69171a6156db6d16db61579965271a5d679c7026da65575b61269a69571c6127195d771c6cd6da61681c5106d965671b65269a65671a6926d96176db69269a61779c60e69965775a61369961871c59465965871b61371c65079a68e75d55271a65371b6906db6536db6d06da69371c6cc71c68e75d68971b59579b59271a61475b6116db61471c611818610
theorem checked38 : validChunk 2432 chunk38=true := by decide +kernel

def chunk39 : ℕ := 0x6da65779b5d469a69775b6536d965871c65369a65879a61469965971b69379c6116db6d375d61175b61479e60d71c61479b65175a65479a69175b5d575c65171b65479c5d271a69475b6916db69471c69175965571b6d171b61579b61281c60c75d59371a65575c6126db65575c6cd6da69571c70d71a61675b6526db61671c6526db5d775c5d36da65671b69269a6966db6d26da61775c5946d965775b61369a65771c61369a61875a65369965879961465965971b65371b6d071a69371c70c
theorem checked39 : validChunk 2496 chunk39=true := by decide +kernel

def chunk40 : ℕ := 0x75b6d271b65671c6d271a69675d6136db6967dc68e79c69079b65371a65779a6936db65775c6536da69779c59571c71075b6936da65871c69369a69871b6d369a65975c61479e51479b5d579c65179b59675d65175b65479b69171c65481c70079965575c69171b69475b6d16db6d471c6d171c61579c61275a65575d61271c5d675d6cd71b65575c70d71a69579a6926db69575c65271b61675d5d371b5d775b69271a65671c6926db65671b6d26da69675d5556db61775c613719618820410
theorem checked40 : validChunk 2560 chunk40=true := by decide +kernel

def chunk41 : ℕ := 0x75b6957dd59471c69579c69271b6d575d69279a61781c68e75b65675c6d271c65671c71275b6177da69371b69679e68e6db6d679c65375a61875d65371b65779b69371a69779c70e6db69775c69371a65875b6d36db65871c6d36da69881c7086da65979b65469a69975d5d57df6c075c65479c69179e70875d69175b69479e59371c69475c6d171b6d471c71181c61079d6cd75c5d679c70d75b65575d70d71c65579c65279e61075d65271b69579b6926db6d57db61371c5d775c692820600
theorem checked41 : validChunk 2624 chunk41=true := by decide +kernel

def chunk42 : ℕ := 0x79d74d79c65579e65275d65581d55579b6957dc69279c6167db6d275c69579d69275b6d57dd61371c6d579c6d279a69675d6d275c65675c71279e6907dc65375b69679e5d471c69679d65371b6d679e59575b6577df60f71c65779c69371c61875d69371b69779d6146db6d775c6d371b65871c71371a69879d5d56db69879c6546db65975d6546da69979b69469a69a79d74b79c6d175c69475d6d175b6d475c71171c6d481e60e75d5d679d70d79a69575d74d75c65579d65279b616820608
theorem checked42 : validChunk 2688 chunk42=true := by decide +kernel

def chunk43 : ℕ := 0x7dd5d671b69979c6d46db6d975d6d46db69a75c71481c69279d6557df5947dc6167df5557dc5d77dd69279c69579e69275d6957dc6d27da69681e68e75c6d579d6d271c71579c71275d65675d71279b6967dd65375d61779e65375c69681c61475b6d67dc69371c6d679e70e75c65779d69375c61879e61475b69779c6d371c69775d6d371b6d775c71371c65879e59675a65979d65471b69879e7886db6d879e74b71a69979c6946db69975d6946da69a7db65575d71175c6d479e70d71c714
theorem checked43 : validChunk 2752 chunk43=true := by decide +kernel

def chunk44 : ℕ := 0x79b6597dd69475c69879e69475b6d87dc6d471c6d889c69075b69979d6d471c69979c71471b6d975d71471b69a89e5926db6da7dc6957de69279e6167df61379d69581f68e81e6907dd6d279c6d579e6d275d6d57df5d475c71579d71281c71075d75279d61781c69379c69681b6d375d6967de70e79e7107dd69375c6d679e69371c7167dc6d375d61881c65482070079d6d375c69779c71375b6d775d71371c6d779e65481e6127de74b75b69879e78b71c6987db6d471b6d879d694a18608
theorem checked44 : validChunk 2816 chunk44=true := by decide +kernel

def chunk45 : ℕ := 0x79d75379c6d781d69475d6d77df61575c7177de69479c6987df5d675d69881e70f75d6597dd6d475c6d879e6d471c7187de65575c69979d71475b6d975d75471c6d97de61671c69a7dd69571b6da79e6956db6db7dc6d57de6d281b69691c61079d6d57dd71279c71579e71275d71579d75279e61781e70e7db6d67df70e79d69681e6147dc6577de69379c6d679e78e75d6d681e5d575c7167dd6d37db65879e6d379c69781e78875d69779d71379c65875d75375c6d77de78b71c717820610
theorem checked45 : validChunk 2880 chunk45=true := by decide +kernel

def chunk46 : ℕ := 0x75d7567de71379e6977dd7537dc6d779e75379e65881e69479d6d77df69479c71785d65575d71781d6d479d69881c71479d6597de6d479c6d87df65575d6d87dd71475c71879e71475d69979d75479b69a7df5d775c6d97de69571c71982070c75b6da81d65671c6da7dd6d571b6db79e6d57de71281c6967dd75279d71579e75275d75585c6d37dd69681e69379e6967df6937dc6d67de78e79e79081d6d379d6d681c71379c7167de6d375d71681e6547db6d77dd71379d69779e713a20408
theorem checked46 : validChunk 2944 chunk46=true := by decide +kernel

def chunk47 : ℕ := 0x85f78b7dd71681e71379e7167df71379d7568206158a05947de7537de65879e7937dd6d785d6d479e6d782070f89e69285e65579d71781e6d475d7577df6d479e65981d7148206927df78f79d6d87de71479c7187dd75475d71879e75492060c7df69579c6d989a69775d6d981d6d575c71981c71581e7127de6d575c6da81e61771c71a7dd71571c6db79e71579e79279d75581f6937de69681e78e7df7507df78e7de7908205967dd6d681e6d379e6d67df6d381b6d781d71379d71691c70c
theorem checked47 : validChunk 3008 chunk47=true := by decide +kernel

end Conjectures.FourSquareBalance

/-! # Four-square witnesses for 3072 through 3839 -/

namespace Conjectures.FourSquareBalance

def chunk48 : ℕ := 0x7df6d685e71381d71685d75385c6d781f7137de71691e6907dd75681e75379e7567df7537df6587de79381c7178a25927de6d785e6d481d69885f6557dd71781f6d479e7178a069079d75781f78f81c6997df7cf7dd6d87df71479e6d89207007dd6997de75479d71879e79475d75885c7157dc69a89e71079d6d981e6d579c7197df6d575d71981d71579c6da82071075d6da7de71575c71a7dd75575c6db79e75571c71b81e7907df7ce7df7908607887df65781f6d37de6d6820654820800
theorem checked48 : validChunk 3072 chunk48=true := by decide +kernel

def chunk49 : ℕ := 0x75d75a81f6d679c71b8616d175d71b85e69775c71c81e71685e7537df71686069485d6d781f7537de75681e79379e7967df79381e6d789d7147df6d785f6d481d7178206d481e69885f78f7de71782078f7dd75781f7cf79e75781f71481c71885f6957de6d881e7548616537df7547dd7187de79479e71885e6d579d7588206567dd6d981f6d579e6d982061779e69a89d65779d71981e71575d7597df71579d6da81f69679c71a7de75575d71a79e79575d6db7df7d075c71b81e6d671c71c
theorem checked49 : validChunk 3136 chunk49=true := by decide +kernel

def chunk50 : ℕ := 0x7df7957dd71a8206d679e71a8db6d879d75a85e7168a069485d75679d71b81f71675d75b85f65875d71c81e7568a27867df75681f7937de7967df7d381f6d78606d482080d89e71485e65986078f81e71785f7cf7df7178207cf85c7188207147de75785e75479e7978a27847df6d881f75481d71881e7947df6997df7947de71885f6d57dd7588206d579e75882080c7de6d985e7157de69a85d7557dd71981f71579e71982069679d75981e75579e6da7df7557dc6db7de79579d71a820618
theorem checked50 : validChunk 3200 chunk50=true := by decide +kernel

def chunk51 : ℕ := 0x7de75981f79579e7997df7d581d6db89d7567de71a9206927dd75a85f71679e75a8207167dd71b85e75679e71b8a269279d75b81f75679d71c81e79675d75c7df7968a078f8a080a86178f85e71789f7148206988607cf81f71782080f92061486169581e7578a27897df75785f7547de7978207548a071286165681f69981f79481e7187df7d47df71886080c89e79289d7557de75889f69679e79885f7157df69a82071582079285e7557de7198607907dd75981f75579e75981e79591c714
theorem checked51 : validChunk 3264 chunk51=true := by decide +kernel

def chunk52 : ℕ := 0x85f79581e7598207957df75981f7d57de79989f71681e71a8616977df71a8607167df6db8616587de75a8de69879e79a85f7567de71b8207567dd75b8606d779e75b81f79679e71c7df7d679d75c86069875d75d85f71786080f82071792071085e75789f75489d71889e79481f75786075481e7978a27107df79785f79482069982079485d75881f7d481f71892080085e6d989f71581e7588a06967df7588607157de7988a079085d6da86179081e71985f7557df71982075581e6da820810
theorem checked52 : validChunk 3328 chunk52=true := by decide +kernel

def chunk53 : ℕ := 0x85e7598607958206da85f7d581f7598207d581e7998a07167df79986171681f71a8df6d781f6db89f75681e75a89e7967df75a8607567de79a8616d77df71b85f79681d71c8207967de75b81f7d679e79b8616597dd75c86071779e75c92461079d75d89f6d88a075485f75786175482075789f79489e7188a16d581f7978607947df7d785f7d485f7188207d48207188de75585e7588a071585f6d986171581f7588a179081e79889f7557df79889e79582081286075581f719860810924514
theorem checked53 : validChunk 3392 chunk53=true := by decide +kernel

def chunk54 : ℕ := 0x8617958606da8a269785f7598607d58207598208159226168df75681f7998de7967df7d98e06d78206db8a07568a288686175681f75a89f79681e79a8df7177df79a8607968a271485f7d681e75b8207d67df75b8617177de79b8e271292080c89f7577de75c89e79779e79c86075779e75d8a06998a079485f79786179482079792079081f7d78607d486071882081489f6d98a171589f69a8a279085f7588a26578207588a26188617d28a075581f7988617557df7d8861810820719a20610
theorem checked54 : validChunk 3456 chunk54=true := by decide +kernel

def chunk55 : ℕ := 0x8616da8a07d589e7998617d586075986081589f71a92280a85f7998e07568207998e16d781f7d98a175689e71b8a288a85f75a8e169882075a8a079685f71b86179681f79a9227127df7da8607d685e71c82081681f75b8de79781e79ba2070c7df79b8a075781e75c8617577df75c89f7977de79c9207927de75d86079779e79d85f7d78617d48207d78608148a27928e265789f7588e26188616d98e07558607588a27d08a08128a175585f7988a181082079886185081f7d88a079592470c
theorem checked55 : validChunk 3520 chunk55=true := by decide +kernel

def chunk56 : ℕ := 0x8a17d58a07598a081586175986181589f79991f7968a071a8e17568607998a275685f7d99216598207d98e079689e79a8df7d686075a8a17968618538e171785f79a8a07d682079a8617d681f7da86081685f75b8e075782075b8a26d882071c8a175781f79b8a26997df7db91f6d981f75c8a079781e79c8617977df79c8a17187df75d8607d77de79d82081779e79e8a16d98e27d08a07588e17558617588a275589f7988a28108618528a18508607988df7d585f7d88a17958207d8c20400
theorem checked56 : validChunk 3584 chunk56=true := by decide +kernel

def chunk57 : ℕ := 0x8a17598a18158e071a8618558e06db8e27568a07999207968617998e36988de79a8e36598607d98e17968208198a279686175a8e07d689f79a8e185186171b8a17d686079a8a081685f7da8618168207da8e175786075b8a275786071c92071885f79b8e079782079b8df7d781f7db8a179782075c8a271885e75d8a07d781f79c8617d77df7dc86081781e79d8a269a7df79d8a17587de79e8a28128e18508a18528a28508a07988e17958617988a27958df7598e07d58607d88e2716820818
theorem checked57 : validChunk 3648 chunk57=true := by decide +kernel

def chunk58 : ℕ := 0x8a18558e07999236988a271a9236598a17999217969a07949a38438a07d98e27968617d98e371786081996478e92480c8e17d68a171b8a27d68a079a8e36d886179a8a18169227948618568607da92079782081a91f7d786171c9217189208148e179786079b8a279785f7db8e07d78207db9207588a28148a17d785f79c8a081782079c86181781f7dc8a275899e7968e185281f79d8a28527df7dd8df7d87df79e8a17989227168e16da8e37168a07d88e17d58617d88a27d5860818a20808
theorem checked58 : validChunk 3712 chunk58=true := by decide +kernel

def chunk59 : ℕ := 0x8e17999607d68a27999227968e07d98e379691f79aa226948a17d99217d68a08198e38518618198e27d68a271b9a27928df7da8e18168a179a8a28168e075b8a18568a07da9247928617da92179786081a9227188df75c8e27978a079ba2071486179b9226d98a075c8e17d78607db8a27d782081b92281289f75d8a181786079c86185785f7dc8e28528207dc8a289285f79d8e179882079d8a279881f7dd8e07d881f79e9248867df7de8a17d89247918a08188e18158618188a2815924714
theorem checked59 : validChunk 3776 chunk59=true := by decide +kernel

end Conjectures.FourSquareBalance

/-! # Four-square witnesses for 3840 through 4607 -/

namespace Conjectures.FourSquareBalance

def chunk60 : ℕ := 0x9617d692175a9608168e17d99238518a27d99227d692079a8e37d68a18199218168618599237578e179a8e28168a279a8e18568e07da8a28568e175b9607d78a17da9227978a081a8e379786181a9247d28df7db9217d78a179b9208179248108e27d78a07db9227588617db8e181786081b8a28178a079c8a185786179c8e289286175d8e37198607dc8e279882081c8e36da86079d92479385f7dd8e17d88207dd8a27d882079e8e275981f7de8a18187df7df8618588a28558e271aa28608
theorem checked60 : validChunk 3840 chunk60=true := by decide +kernel

def chunk61 : ℕ := 0x8e27d99237d692271b8e38d18e18199247578a28199228168a18598e38168e279a9e384b92175b8e285692171c8a28968e17da9237978a27da9617d791f7db9246d98a181a92469a86185a9227d78a279b8e37d78e07db9218178a275ca247108a17db8e28178a081b8e185786181b8a28578a179c9227988a175d8e37988a07dc9249068617dc9217d886081c92081886179d8e27d889f79e8e37598607dd8e181882081d8a281885f7de8a18588207de8e36db81f7df8e2799923796924904
theorem checked61 : validChunk 3904 chunk61=true := by decide +kernel

def chunk62 : ℕ := 0x9618568e28199238168e18599658c88a28599228569a28148e38569217da8e28968e375b9646d98e27da96469a9248149627d78e181a9248ce8a281a9237d78a185a9247589228949638528e275c9228178e17db8e38178a27db923892a285148e28578a181b8a289786185b9617d88a275d9608189a46989627598a17dc9227d88a081c8e37d886181c9218189a27969617998a07dd8e28188617dd8e185886081d8a28589247968e37998607de92488f82081e9217d98207df920819c20608
theorem checked62 : validChunk 3968 chunk62=true := by decide +kernel

def chunk63 : ℕ := 0x8e28599238568a289992289692375b8e38969227da9a48128e37da9648ce92181a92490e9607db9247d78e281a9a28928e185a9628178a285a9618578e375c92381792081b9248928e27db92285792179c8e38578e181b8e28978a281ba2480c8a185b9627d892079d9637598e17dc9237d88a27dc9a680c8e179d96371a8a181c92281886185c8e38188e079e9a66968a17dd8e28588a081d8a289886181d9248538a07de9a47948617de9227d986081e8e37d98607df92181982081f92490c
theorem checked63 : validChunk 4032 chunk63=true := by decide +kernel

def chunk64 : ℕ := 0x8e38d69237da96490e9659479647d796279b9a281792281a9658528e381a9a38929248949638178e285a9248178a289a9628579227db9248d28e37db92385792181b92289792279c8e38978e281b9a18188e185b9637d88a285b9247d892081c9a36db8e27dc9628189638559618588e181c9238188a281c9637998a185c9228588e17dd8e38588a27dd8e28988a279e9627d98a181d92475a86185d9237d98a17de92471b8a081e9a175b86181e9228198617df8e381986081f92379a820820
theorem checked64 : validChunk 4096 chunk64=true := by decide +kernel

def chunk65 : ℕ := 0x96185a9a381792381a9a489296375c96481792285a9a47988e385a9648d28e289a9249129237db92485796279ca2490496275d92389792281b8e38d78e381b9647d896081c9a28188e285b96571a8a289b9656db8e37dc96381892181c9248188e379d9628588e281c9658538e185c9238588a285c9228988e27dd8e38988e279e9637d98e181d9247d98a281d9a279a8a185d9628198a27de9618598e07df9238198a181e92479a86185e9228598a081f8e385986181f8e289986082092471c
theorem checked65 : validChunk 4160 chunk65=true := by decide +kernel

def chunk66 : ℕ := 0x9658d292385a96491292289a9648578e389aa22799a2479696389796281b92489792479c9238d792381b9a571a9a67969a56db92285b9a38188e385b9e48538e289b964818a2281696579992379d9a490f92281c9638588e381c924858a2471896575a8e285c9238988a289c8e38d88e379e9249139a48169a18598e281d9a379a8e185d9638198a285d9248199a28969628598e181e9a27da8a281e9238598a185e9228999248968e38998a181f9247da86185f96585486182096281aa20818
theorem checked66 : validChunk 4224 chunk66=true := by decide +kernel

def chunk67 : ℕ := 0x8e38da96489796479c9638d796381b9248d792481ba2679496285b9e28589a181c9a481892385b96581892289b9a69828e389b9a385892479d96594f96185c96485892381c9a690c9627dd96389892285c9248988e385c9238d88e289ca248149617de9a381992281d9a479a8e381d9648199227de9a68148e285d9a475b8a289d9638599217df9248598e281eaa27968e185e9238998a285e8e38d98e181f9a185a8a281f9a48948a185f96381a8a182092481a86186096285a9a48d2924914
theorem checked67 : validChunk 4288 chunk67=true := by decide +kernel

def chunk68 : ℕ := 0x9e57999a37dc9a581896385b9e385892485b9a690f9a281c9a594f92389b9a48588e38db96585896381c9a389892481c9a57d996285c9648989637dd9638d892385c9248d892289c9e28598e389c9a481996185d96581992381d9e471ca287149a385992285d9a28998e385d9648598e289d9a47da92281e9638998e381e9248998e37df9238d98e285e9a381a8a289e96579b8e281f96481a8e185f96575c8a285f9649148a282096385a8a186092485a8618619647db9a389792389aa28618
theorem checked68 : validChunk 4352 chunk68=true := by decide +kernel

def chunk69 : ℕ := 0x96389b9a585892489b9a698c9238db9a67d996481c9a48989a37dd9658989a379e96595396385c9648d892485c9249189a185d9a581992389c9e38598e38dc9a675b92481d9a671c96285d9a48599247de96585992385d9a389992289da249108e389d96489992381e9638d99237df9248d992285e9a481a8e385e96581a8e289e9a49148e381f9659149218209a289a8e285f96485a8a289f9657db8e186096389a8a286092489a8a18619238daa2285896575d9648d796481b924917b24714
theorem checked69 : validChunk 4416 chunk69=true := by decide +kernel

def chunk70 : ℕ := 0x9a59539a385c9a48d89657dd9658d896485c964918a248969e675b96389c9e671c92489c9e48599238dca649109a68969a58599647de9a67da96385d9e78d092485d9a48999a491696589992389d9a679b8e38dd9648d99247df924919a289049e385a92385e9a591492289e9659548e389e9a485aa2671a96585a92285f9a389a8e385f9e381b8e289f96489aa248189638da8e28609248da8a28a096581b8a2861a2081d9a68189a385b9e690f9a289b9e594f96485b9a694f9a479da28810
theorem checked70 : validChunk 4480 chunk70=true := by decide +kernel

def chunk71 : ℕ := 0x9e285da2389996489c9e58599638dc9a68599248dca268949657de9e48999a289d9e38d996485d9a58999a381ea2491496389d9a48d992489d9658d99238dd9649199a281f9a691496385e9a595492485e9e57db96381f9a585a92389eb287108e38de9e579c9628209a489a92385f96589a92289faa48168e389f9648da92286092491a8e38609e289b8e28a0a287188e28619a485b8a28a196585b9e58589a389b9a6858a268169e67d996489b9e48989638db9e38d89248db9a5898b24904
theorem checked71 : validChunk 4544 chunk71=true := by decide +kernel

end Conjectures.FourSquareBalance

/-! # Applying the finite witnesses -/

namespace Conjectures.FourSquareBalance

theorem finite_witness {n : ℕ} (hn : n<4608) : ∃ v,certified n v := by
  let j:=n%64
  have hj : j<64 := Nat.mod_lt _ (by decide)
  have hq : n/64<72 := by omega
  have e : n=64*(n/64)+j := by dsimp [j];omega
  generalize h : n/64=q at e hq
  interval_cases q
  · rw [e];exact ⟨_,chunk_spec checked0 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked1 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked2 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked3 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked4 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked5 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked6 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked7 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked8 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked9 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked10 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked11 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked12 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked13 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked14 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked15 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked16 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked17 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked18 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked19 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked20 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked21 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked22 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked23 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked24 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked25 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked26 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked27 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked28 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked29 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked30 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked31 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked32 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked33 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked34 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked35 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked36 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked37 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked38 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked39 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked40 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked41 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked42 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked43 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked44 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked45 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked46 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked47 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked48 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked49 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked50 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked51 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked52 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked53 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked54 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked55 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked56 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked57 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked58 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked59 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked60 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked61 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked62 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked63 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked64 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked65 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked66 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked67 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked68 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked69 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked70 hj⟩
  · rw [e];exact ⟨_,chunk_spec checked71 hj⟩
theorem bounds_of_cert {n v : ℕ} (h : certified n v) :
    (n%8=0 ∨ exception n ∨ 324*(minimum n)^2≤169*n) ∧
    (2816≤n ∨ gap n≤earlyMax n) := by
  obtain ⟨e,a,b,c,uniform,early⟩:=h
  have u : minimum n≤v/262144 :=
    min_le ⟨v%64,v/64%64,v/4096%64,v/262144,e,a,b,c,le_rfl⟩
  have pow:=Nat.pow_le_pow_left u 2
  constructor
  · rcases uniform with g|g|g
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (by omega))
  · unfold gap;omega

theorem early_bound {n : ℕ} (h : n<2816) : gap n≤earlyMax n := by
  obtain ⟨v,hv⟩:=finite_witness (show n<4608 by omega)
  exact (bounds_of_cert hv).2.resolve_left (by omega)

end Conjectures.FourSquareBalance

/-! # Excluding every other positive integer from the record set -/

namespace Conjectures.FourSquareBalance

def record (n : ℕ) := 0<n ∧ ∀ j,0<j → j<n → gap j<gap n
def listed (n : ℕ) := n=1 ∨ n=11 ∨ n=53 ∨ (∃ k : ℕ,n=96*4^k) ∨
  (∃ k : ℕ,n=224*4^k) ∨ ∃ k : ℕ,n=2816*4^k

theorem gap1 : gap 1=0 := by rw [gap,min1];decide +kernel
theorem gap11 : gap 11=1 := by rw [gap,min11];decide +kernel
theorem gap53 : gap 53=2 := by rw [gap,min53];decide +kernel
theorem gap96 : gap 96=3 := by rw [gap,min96];decide +kernel
theorem gap224 : gap 224=4 := by rw [gap,min224];decide +kernel
theorem gap384 : gap 384=6 := by rw [gap,min384];decide +kernel
theorem gap896 : gap 896=9 := by rw [gap,show 896=4*224 by decide,four_scale _ (by decide),min224];decide +kernel
theorem gap1536 : gap 1536=12 := by rw [gap,show 1536=4*384 by decide,four_scale _ (by decide),min384];decide +kernel

theorem first_candidates {n : ℕ} (hn : 0<n) :
    ∃ j,0<j ∧ j≤n ∧ listed j ∧ gap j=earlyMax n := by
  unfold earlyMax
  split_ifs
  · exact ⟨1,by decide,by omega,Or.inl rfl,gap1⟩
  · exact ⟨11,by decide,by omega,Or.inr (Or.inl rfl),gap11⟩
  · exact ⟨53,by decide,by omega,Or.inr (Or.inr (Or.inl rfl)),gap53⟩
  · exact ⟨96,by decide,by omega,Or.inr (Or.inr (Or.inr (Or.inl ⟨0,rfl⟩))),gap96⟩
  · exact ⟨224,by decide,by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,rfl⟩)))),gap224⟩
  · exact ⟨384,by decide,by omega,Or.inr (Or.inr (Or.inr (Or.inl ⟨1,rfl⟩))),gap384⟩
  · exact ⟨896,by decide,by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1,rfl⟩)))),gap896⟩
  · exact ⟨1536,by decide,by omega,Or.inr (Or.inr (Or.inr (Or.inl ⟨2,rfl⟩))),gap1536⟩

theorem early_record {n : ℕ} (hn : n<2816) (r : record n) : listed n := by
  have b:=early_bound hn
  obtain ⟨j,pos,le,mem,e⟩:=first_candidates r.1
  have eq : j=n := by by_contra h;have:=r.2 j pos (by omega);omega
  rwa [←eq]

theorem from6 (k : ℕ) (h : 2816≤6*4^k) : listed (6*4^k) := by
  cases k with | zero => norm_num at h | succ k => cases k with
    | zero => norm_num at h
    | succ k => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,by ring⟩)))
theorem from14 (k : ℕ) (h : 2816≤14*4^k) : listed (14*4^k) := by
  cases k with | zero => norm_num at h | succ k => cases k with
    | zero => norm_num at h
    | succ k => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,by ring⟩))))
theorem from44 (k : ℕ) (h : 2816≤44*4^k) : listed (44*4^k) := by
  rcases k with _|k;norm_num at h
  rcases k with _|k;norm_num at h
  rcases k with _|k;norm_num at h
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,by ring⟩))))

theorem from176 (k : ℕ) (h : 2816≤176*4^k) : listed (176*4^k) := by
  rcases k with _|k;norm_num at h
  rcases k with _|k;norm_num at h
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,by ring⟩))))

theorem suppress {a b : ℕ} (ha : a%2=0) (hb : b%2=0) (pa : 0<a) (lt : a<b)
    (h : raw b≤raw a) (k : ℕ) : ¬record (b*4^k) := by
  intro r
  have p : 0<4^k := by positivity
  have old:=r.2 (a*4^k) (Nat.mul_pos pa p) (Nat.mul_lt_mul_of_pos_right lt p)
  have cmp : gap (b*4^k)≤gap (a*4^k) := by
    apply gap_mono_raw;rw [raw_pow_four _ hb,raw_pow_four _ ha];gcongr
  omega

theorem small_record {n : ℕ} (hn : 2816≤n) (small : raw n≤(2/9:ℝ)*Real.sqrt n)
    (rec : record n) : listed n := by
  obtain ⟨k,l,u⟩:=band (by omega : 96≤n)
  have p : 0<4^k := by positivity
  by_cases h : n<176*4^k
  · have g:=scaled_room (a:=96) (b:=176) (by decide) k h.le small room_right
    have e : n=96*4^k := by by_contra ne;have:=rec.2 (96*4^k) (by omega) (by omega);omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,e⟩)))
  by_cases j : n<224*4^k
  · have g:=scaled_room (a:=176) (b:=224) (by decide) k j.le small room_middle
    have e : n=176*4^k := by by_contra ne;have:=rec.2 (176*4^k) (by omega) (by omega);omega
    rw [e] at hn ⊢;exact from176 k hn
  · have g:=scaled_room (a:=224) (b:=384) (by decide) k u.le small room_last
    have e : n=224*4^k := by by_contra ne;have:=rec.2 (224*4^k) (by omega) (by omega);omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,e⟩))))

theorem record_listed (three : ThreeSquares) {n : ℕ} (rec : record n) : listed n := by
  by_cases early : n<2816
  · exact early_record early rec
  obtain ⟨b,k,pos,good,hk,e⟩:=strip rec.1
  subst n
  have choice : exception b ∨ 324*(minimum b)^2≤169*b := by
    by_cases h : b<4608
    · obtain ⟨v,hv⟩:=finite_witness h
      exact (bounds_of_cert hv).1.resolve_left good
    · exact Or.inr (large_bound three (by omega) good)
  rcases choice with ((odd|rfl|rfl|rfl|rfl|rfl|rfl))|bound
  · rcases hk with rfl|g <;> simp_all
    omega
  · exact from6 _ (by omega)
  · exact from14 _ (by omega)
  · exact (suppress (a:=24) (b:=30) (by decide) (by decide) (by decide) (by decide) exceptional30 k rec).elim
  · exact from44 _ (by omega)
  · exact (suppress (a:=44) (b:=46) (by decide) (by decide) (by decide) (by decide) exceptional46 k rec).elim
  · exact (suppress (a:=56) (b:=62) (by decide) (by decide) (by decide) (by decide) exceptional62 k rec).elim
  · apply small_record (by omega) _ rec
    rcases hk with rfl|ev
    · simpa using raw_small bound
    · rw [raw_pow_four _ ev,sqrt_pow_four]
      have h:=mul_le_mul_of_nonneg_left (raw_small bound) (by positivity : (0:ℝ)≤2^k)
      linarith

end Conjectures.FourSquareBalance

/-! # Strict growth along all three infinite record chains -/

namespace Conjectures.FourSquareBalance

def high (j : ℕ) := if j%3=0 then 96*4^(j/3+2)
  else if j%3=1 then 176*4^(j/3+2) else 224*4^(j/3+2)
def enumerate : ℕ → ℕ
  | 0 => 1 | 1 => 11 | 2 => 53 | 3 => 96 | 4 => 224 | 5 => 384 | 6 => 896
  | j+7 => high j

theorem high_succ (j : ℕ) : high j<high (j+1) ∧ gap (high j)<gap (high (j+1)) := by
  let k:=j/3+2
  have hk : 2≤k := by dsimp [k];omega
  have pos : 0<4^k := by positivity
  rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with h|h|h
  · have e : (j+1)/3+2=k := by dsimp [k];omega
    simp only [high,if_pos h,if_neg (show (j+1)%3≠0 by omega),if_pos (show (j+1)%3=1 by omega),e]
    exact ⟨by change 96*4^k<176*4^k;omega,scaled_jump (by decide) (by decide) hk jump_one⟩
  · have e : (j+1)/3+2=k := by dsimp [k];omega
    simp only [high,if_neg (show j%3≠0 by omega),if_pos h,if_neg (show (j+1)%3≠0 by omega),
      if_neg (show (j+1)%3≠1 by omega),e]
    exact ⟨by change 176*4^k<224*4^k;omega,scaled_jump (by decide) (by decide) hk jump_two⟩
  · have e : (j+1)/3+2=k+1 := by dsimp [k];omega
    simp only [high,if_neg (show j%3≠0 by omega),if_neg (show j%3≠1 by omega),
      if_pos (show (j+1)%3=0 by omega),e]
    rw [show 96*4^(k+1)=384*4^k by ring]
    exact ⟨by change 224*4^k<384*4^k;omega,scaled_jump (by decide) (by decide) hk jump_three⟩

theorem enum_succ (j : ℕ) : enumerate j<enumerate (j+1) ∧
    gap (enumerate j)<gap (enumerate (j+1)) := by
  by_cases h : j<7
  · interval_cases j <;> norm_num [enumerate,high,gap1,gap11,gap53,gap96,gap224,gap384,gap896,gap1536]
  · let k:=j-7
    have e : j=k+7 := by dsimp [k];omega
    rw [e];exact high_succ k

theorem position_mono : StrictMono enumerate := strictMono_nat_of_lt_succ fun j => (enum_succ j).1
theorem values_mono : StrictMono (fun j => gap (enumerate j)) :=
  strictMono_nat_of_lt_succ fun j => (enum_succ j).2

theorem listed_enum {n : ℕ} (h : listed n) : ∃ j,enumerate j=n := by
  rcases h with rfl|rfl|rfl|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · cases k with
    | zero => exact ⟨3,rfl⟩
    | succ k => cases k with
      | zero => exact ⟨5,rfl⟩
      | succ k => exact ⟨3*k+7,by simp [enumerate,high]⟩
  · cases k with
    | zero => exact ⟨4,rfl⟩
    | succ k => cases k with
      | zero => exact ⟨6,rfl⟩
      | succ k => exact ⟨(3*k+2)+7,by
          have a : (3*k+2)%3=2 := by omega
          have b : (3*k+2)/3=k := by omega
          simp [enumerate,high,a,b] <;> ring⟩
  · exact ⟨(3*k+1)+7,by
      have a : (3*k+1)%3=1 := by omega
      have b : (3*k+1)/3=k := by omega
      simp [enumerate,high,a,b] <;> ring⟩

theorem earlier_record {n : ℕ} (hn : 0<n) : ∃ j,j≤n ∧ record j ∧ gap n≤gap j := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases h : record n
  · exact ⟨n,le_rfl,h,le_rfl⟩
  have other : ∃ k,0<k ∧ k<n ∧ gap n≤gap k := by
    by_contra! no
    exact h ⟨hn,fun k hk lt => no k hk lt⟩
  obtain ⟨k,pk,lt,v⟩:=other
  obtain ⟨j,l,r,ge⟩:=ih k lt pk
  exact ⟨j,by omega,r,v.trans ge⟩

theorem characterize (three : ThreeSquares) (n : ℕ) : record n ↔ listed n := by
  refine ⟨record_listed three,?_⟩
  intro h;obtain ⟨i,rfl⟩:=listed_enum h
  have p:=position_mono.monotone (Nat.zero_le i)
  have f:enumerate 0=1 := rfl
  refine ⟨by omega,?_⟩
  intro k hk lt;obtain ⟨j,le,r,g⟩:=earlier_record hk
  obtain ⟨t,et⟩:=listed_enum (record_listed three r)
  have tj : t < i := position_mono.lt_iff_lt.mp (by omega)
  have step:=values_mono tj
  change gap (enumerate t)<gap (enumerate i) at step
  rw [et] at step
  exact g.trans_lt step

end Conjectures.FourSquareBalance

/-! # Comparing the proof's integer statistic with the published definition

A122921 takes the least largest part of a sum of four nonnegative
squares written in decreasing order. The gap subtracts the natural
ceiling of the real square root of n/4.
-/

namespace Conjectures.FourSquareBalance
noncomputable section

def sorted (n x : ℕ) := ∃ y z w : ℕ,x≥y ∧ y≥z ∧ z≥w ∧ x^2+y^2+z^2+w^2=n
def sourceLargest (n : ℕ) := sInf {x : ℕ | sorted n x}
def sourceGap (n : ℕ) := sourceLargest n-⌈Real.sqrt ((n:ℝ)/4)⌉₊

theorem sort_bound {n m : ℕ} (h : rep n m) : ∃ x≤m,sorted n x := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd⟩:=h
  have pair (u v : ℕ) : (max u v)^2+(min u v)^2=u^2+v^2 := by
    rcases le_total u v with h|h
    · rw [min_eq_left h,max_eq_right h,add_comm]
    · rw [min_eq_right h,max_eq_left h]
  let p:=max a b;let q:=min a b;let r:=max c d;let s:=min c d
  have qp : q≤p := min_le_max
  have sr : s≤r := min_le_max
  let o:=min p r;let i:=max q s
  have midlo : min q s≤min o i := by dsimp [o,i];omega
  have midhi : max o i≤max p r := by dsimp [o,i];omega
  refine ⟨max p r,by dsimp [p,r];omega,max o i,min o i,min q s,midhi,min_le_max,midlo,?_⟩
  have ab : p^2+q^2=a^2+b^2 := pair a b
  have cd : r^2+s^2=c^2+d^2 := pair c d
  have pr : (max p r)^2+o^2=p^2+r^2 := pair p r
  have qs : i^2+(min q s)^2=q^2+s^2 := pair q s
  have oi:=pair o i
  omega

theorem source_minimum (n : ℕ) : sourceLargest n=minimum n := by
  obtain ⟨x,hx,g⟩:=sort_bound (min_rep n)
  apply le_antisymm
  · exact (Nat.sInf_le (s:={y : ℕ | sorted n y}) g).trans hx
  · have h : sorted n (sourceLargest n) := Nat.sInf_mem (s:={y : ℕ | sorted n y}) ⟨x,g⟩
    obtain ⟨y,z,w,hy,hz,hw,e⟩:=h
    exact min_le ⟨_,y,z,w,e,le_rfl,hy,by omega,by omega⟩

theorem source_ceiling (n : ℕ) : ⌈Real.sqrt ((n:ℝ)/4)⌉₊=ceiling n := by
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  norm_num
  obtain ⟨l,u⟩:=ceiling_spec n
  apply le_antisymm (Nat.ceil_le.mpr l)
  by_contra! h
  have b:=Nat.le_ceil (Real.sqrt (n:ℝ)/2)
  have i : (⌈Real.sqrt (n:ℝ)/2⌉₊:ℝ)+1≤(ceiling n:ℝ) := by exact_mod_cast h
  linarith

theorem original_gap (n : ℕ) : sourceGap n=gap n := by rw [sourceGap,gap,source_minimum,source_ceiling]

end
end Conjectures.FourSquareBalance

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



-- Credit: @Alewawa
-- The next section adapts the ATLAS formalization of Ankeny's proof of the three-square theorem.
-- https://github.com/deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean
-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
-- The original is licensed under Apache 2.0. Its license is reproduced at the end.
-- The adaptation inlines the dependencies and ports the proof to the pinned Mathlib.
-- Thanks to @physbuzz for the distance-lemma qualification in pull request #8183.

namespace Nat

/-- Divisibility step of Ankeny's proof: a small nonzero lattice value divisible
by both `m` and `k` (which are coprime since `m ∣ k + 1`) and below `2 * m * k`
must equal `m * k`. -/
private theorem ankeny_lattice_value_eq {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    {R X T : ℤ} (hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0))
    (hRX : (m : ℤ) ∣ R - X) (hXT : (k : ℤ) ∣ X - b * T)
    (hlt : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ)) :
    (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 = (m : ℤ) * (k : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hVnn : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    positivity
  have hVne : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 ≠ 0 := by
    intro hV0
    have e1 : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 := by positivity
    have e2 : (0 : ℤ) ≤ X ^ 2 := by positivity
    have e3 : (0 : ℤ) ≤ (m : ℤ) * T ^ 2 := by positivity
    have g1 : (k : ℤ) * R ^ 2 = 0 := le_antisymm (by linarith) e1
    have g2 : X ^ 2 = 0 := le_antisymm (by linarith) e2
    have g3 : (m : ℤ) * T ^ 2 = 0 := le_antisymm (by linarith) e3
    obtain ⟨hR, hX, hT⟩ : (k : ℤ) * R ^ 2 = 0 ∧ X ^ 2 = 0 ∧ (m : ℤ) * T ^ 2 = 0 :=
      ⟨g1, g2, g3⟩
    have hR0 : R = 0 := by
      by_contra hR
      have hpos2 : (0 : ℤ) < (k : ℤ) * R ^ 2 :=
        mul_pos hkZ (sq_pos_of_ne_zero hR)
      linarith
    have hX0 : X = 0 := by
      by_contra hX
      have hpos : (0 : ℤ) < X ^ 2 := sq_pos_of_ne_zero hX
      linarith
    have hT0 : T = 0 := by
      by_contra hT
      have hpos2 : (0 : ℤ) < (m : ℤ) * T ^ 2 :=
        mul_pos hmZ (sq_pos_of_ne_zero hT)
      linarith
    exact hne ⟨hR0, hX0, hT0⟩
  have hVpos : (0 : ℤ) < (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 :=
    lt_of_le_of_ne hVnn (Ne.symm hVne)
  -- `k` divides the value, via `X ≡ b * T`.
  have hX : b * T ≡ X [ZMOD (k : ℤ)] := Int.modEq_iff_dvd.mpr hXT
  have hkV : (k : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (b * T) ^ 2 ≡ X ^ 2 [ZMOD (k : ℤ)] := hX.pow 2
    have e2 : (b * T) ^ 2 + (m : ℤ) * T ^ 2 ≡ X ^ 2 + (m : ℤ) * T ^ 2
        [ZMOD (k : ℤ)] := e1.add_right _
    have hrr : (b * T) ^ 2 + (m : ℤ) * T ^ 2 = (b ^ 2 + (m : ℤ)) * T ^ 2 := by
      ring
    rw [hrr] at e2
    have hzero : (b ^ 2 + (m : ℤ)) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
    have hfin : X ^ 2 + (m : ℤ) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] := e2.symm.trans hzero
    have hdvd : (k : ℤ) ∣ X ^ 2 + (m : ℤ) * T ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h1 : (k : ℤ) ∣ (k : ℤ) * R ^ 2 := dvd_mul_right _ _
    have h := h1.add hdvd
    rwa [← add_assoc] at h
  -- `m` divides the value, via `R ≡ X` and `k + 1 ≡ 0`.
  have hR : X ≡ R [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr hRX
  have hmV : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (k : ℤ) * X ^ 2 ≡ (k : ℤ) * R ^ 2 [ZMOD (m : ℤ)] :=
      (Int.ModEq.refl _).mul (hR.pow 2)
    have hmid : (k : ℤ) * X ^ 2 + X ^ 2 ≡ (k : ℤ) * R ^ 2 + X ^ 2
        [ZMOD (m : ℤ)] := e1.add (Int.ModEq.refl _)
    have hring : (k : ℤ) * X ^ 2 + X ^ 2 = ((k : ℤ) + 1) * X ^ 2 := by ring
    rw [hring] at hmid
    have hkm : ((k : ℤ) + 1) * X ^ 2 ≡ 0 [ZMOD (m : ℤ)] := by
      have hcast : (m : ℤ) ∣ ((k : ℤ) + 1) := by exact_mod_cast hmk
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hcast _)
    have hfin : (k : ℤ) * R ^ 2 + X ^ 2 ≡ 0 [ZMOD (m : ℤ)] :=
      hmid.symm.trans hkm
    have hdvd : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h2 : (m : ℤ) ∣ (m : ℤ) * T ^ 2 := dvd_mul_right _ _
    exact hdvd.add h2
  -- `(m : ℤ)` and `(k : ℤ)` are coprime since `m ∣ k + 1`, so their product
  -- divides the value.
  have hiso : IsCoprime (m : ℤ) (k : ℤ) := by
    obtain ⟨t, ht⟩ := hmk
    refine ⟨(t : ℤ), -1, ?_⟩
    have h2 : ((k + 1 : ℕ) : ℤ) = ((m * t : ℕ) : ℤ) := by exact_mod_cast ht
    push_cast at h2
    linear_combination -h2
  have hmkV : (m : ℤ) * (k : ℤ)
      ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := hiso.mul_dvd hmV hkV
  have hmkZ : (0 : ℤ) < (m : ℤ) * (k : ℤ) := mul_pos hmZ hkZ
  obtain ⟨j, hj⟩ := hmkV
  have hjpos : 0 < j := by
    by_contra h
    push Not at h
    have hle : (m : ℤ) * (k : ℤ) * j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmkZ) h
    linarith
  have hjlt : j < 2 := by
    by_contra h
    push Not at h
    have hle : 2 * ((m : ℤ) * (k : ℤ)) ≤ (m : ℤ) * (k : ℤ) * j := by
      calc 2 * ((m : ℤ) * (k : ℤ)) = ((m : ℤ) * (k : ℤ)) * 2 := by ring
        _ ≤ ((m : ℤ) * (k : ℤ)) * j :=
          mul_le_mul_of_nonneg_left h (le_of_lt hmkZ)
    linarith
  have hj1 : j = 1 := by omega
  rw [hj1, mul_one] at hj
  exact hj

/-- Valuation step: if `-d` is not a square in `ZMod p`, then every value of
`X ^ 2 + d * T ^ 2` has even `p`-adic valuation. -/
private theorem even_padicValInt_sq_add_mul_sq_of_not_isSquare {p : ℕ} [Fact p.Prime]
    {d : ℤ} (hd : ¬ IsSquare (-(d : ZMod p))) (X T : ℤ) :
    Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
  have hp2 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have key : ∀ N : ℕ, ∀ X T : ℤ, X.natAbs + T.natAbs = N →
      Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro X T hNT
      by_cases h0 : X ^ 2 + d * T ^ 2 = 0
      · rw [h0, padicValInt.zero]
        exact ⟨0, rfl⟩
      by_cases hdvd : (p : ℤ) ∣ X ^ 2 + d * T ^ 2
      · have hT : (p : ℤ) ∣ T := by
          by_contra hT
          have hTz : (T : ZMod p) ≠ 0 := fun hz =>
            hT ((ZMod.intCast_zmod_eq_zero_iff_dvd T p).mp hz)
          have hcast : (X : ZMod p) ^ 2 + (d : ZMod p) * (T : ZMod p) ^ 2 = 0 := by
            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
            push_cast at h
            exact h
          set x : ZMod p := (X : ZMod p) with hx
          set t : ZMod p := (T : ZMod p) with ht
          set δ : ZMod p := (d : ZMod p) with hδ
          have hx2 : x ^ 2 = -(δ * t ^ 2) := by linear_combination hcast
          have e2 : (t⁻¹) ^ 2 * t ^ 2 = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hTz, one_pow]
          have e3 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ := by
            have e4 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ * ((t⁻¹) ^ 2 * t ^ 2) := by
              ring
            rw [e4, e2, mul_one]
          have hsq : -(δ) = (x * t⁻¹) * (x * t⁻¹) := by
            have e : (x * t⁻¹) * (x * t⁻¹) = x ^ 2 * (t⁻¹) ^ 2 := by ring
            rw [e, hx2, e3]
          exact hd ⟨x * t⁻¹, hsq⟩
        have hT2 : (p : ℤ) ∣ d * T ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hT two_ne_zero) _
        have hX2 : (p : ℤ) ∣ X ^ 2 := (dvd_add_left hT2).mp hdvd
        have hX : (p : ℤ) ∣ X := hpZ.dvd_of_dvd_pow hX2
        obtain ⟨X', hX'⟩ := hX
        obtain ⟨T', hT'⟩ := hT
        have hfactor : X ^ 2 + d * T ^ 2
            = (p : ℤ) ^ 2 * (X' ^ 2 + d * T' ^ 2) := by
          rw [hX', hT']
          ring
        have hSne : X' ^ 2 + d * T' ^ 2 ≠ 0 := by
          intro hcon
          apply h0
          rw [hfactor, hcon, mul_zero]
        have hpp : padicValInt p ((p : ℤ) ^ 2) = 2 := by
          have h1 : (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) := by ring
          have hp0 : (p : ℤ) ≠ 0 := by
            have := hp2
            omega
          rw [h1, padicValInt.mul hp0 hp0, padicValInt.self hp2]
        have hval : padicValInt p (X ^ 2 + d * T ^ 2)
            = 2 + padicValInt p (X' ^ 2 + d * T' ^ 2) := by
          rw [hfactor, padicValInt.mul (by positivity) hSne, hpp]
        have eX : X.natAbs = p * X'.natAbs := by
          rw [hX', Int.natAbs_mul, Int.natAbs_natCast]
        have eT : T.natAbs = p * T'.natAbs := by
          rw [hT', Int.natAbs_mul, Int.natAbs_natCast]
        have hXle : X'.natAbs ≤ X.natAbs := by
          rw [eX]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hTle : T'.natAbs ≤ T.natAbs := by
          rw [eT]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hne00 : X ≠ 0 ∨ T ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply h0
          rw [hcon.1, hcon.2]
          simp
        have hltN : X'.natAbs + T'.natAbs < N := by
          have hXlt : X ≠ 0 → X'.natAbs < X.natAbs := by
            intro hneX
            have hneX' : X' ≠ 0 := by
              intro hcon
              apply hneX
              rw [hX', hcon, mul_zero]
            rw [eX]
            have hpos : 0 < X'.natAbs := Int.natAbs_pos.mpr hneX'
            calc X'.natAbs = 1 * X'.natAbs := (one_mul _).symm
              _ < p * X'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          have hTlt : T ≠ 0 → T'.natAbs < T.natAbs := by
            intro hneT
            have hneT' : T' ≠ 0 := by
              intro hcon
              apply hneT
              rw [hT', hcon, mul_zero]
            rw [eT]
            have hpos : 0 < T'.natAbs := Int.natAbs_pos.mpr hneT'
            calc T'.natAbs = 1 * T'.natAbs := (one_mul _).symm
              _ < p * T'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          rcases hne00 with hneX | hneT
          · have := hXlt hneX
            omega
          · have := hTlt hneT
            omega
        have ihE := ih _ hltN X' T' rfl
        rw [hval]
        obtain ⟨r, hr⟩ := ihE
        exact ⟨r + 1, by omega⟩
      · rw [padicValInt.eq_zero_of_not_dvd hdvd]
        exact ⟨0, rfl⟩
  exact key _ X T rfl

/-- Two-square step: from `m = R ^ 2 + N` and `k * N = X ^ 2 + m * T ^ 2`,
with `m` squarefree and no prime factor of `k` congruent to `3 mod 4`,
conclude `N` is a sum of two natural squares. -/
private theorem ankeny_exists_two_sq_of_rep {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1)
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3)
    {R X T : ℤ} {N : ℕ} (hRm : (m : ℤ) = R ^ 2 + (N : ℤ))
    (hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2) :
    ∃ a c : ℕ, N = a ^ 2 + c ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq4
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvdN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqprime⟩
  have hpZq : _root_.Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqprime
  have hqN : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast hqdvdN
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hqprime.ne_zero
  by_cases hqm : (q : ℤ) ∣ (m : ℤ)
  · -- Case `q ∣ m`: derive a contradiction from `-1` being a square mod `q`.
    have hqmN : q ∣ m := Int.natCast_dvd_natCast.mp hqm
    have hqk1 : q ∣ k + 1 := dvd_trans hqmN hmk
    rcases hqmN with ⟨m₁, hm₁⟩
    have hqm1 : ¬ q ∣ m₁ := by
      intro hd
      obtain ⟨t, ht⟩ := hd
      have hqq : q * q ∣ m := ⟨t, by rw [hm₁, ht]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hm) q hqprime hqq
    have hR2 : (q : ℤ) ∣ R ^ 2 := by
      have e : R ^ 2 = (m : ℤ) - (N : ℤ) := by omega
      rw [e]
      obtain ⟨a, ha⟩ := hqm
      obtain ⟨b, hb⟩ := hqN
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hR : (q : ℤ) ∣ R := hpZq.dvd_of_dvd_pow hR2
    have hX2 : (q : ℤ) ∣ X ^ 2 := by
      have e : X ^ 2 = (k : ℤ) * (N : ℤ) - (m : ℤ) * T ^ 2 := by omega
      rw [e]
      obtain ⟨a, ha⟩ := dvd_mul_of_dvd_right hqN ((k : ℤ))
      obtain ⟨b, hb⟩ := dvd_mul_of_dvd_right hqm (T ^ 2)
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hX : (q : ℤ) ∣ X := hpZq.dvd_of_dvd_pow hX2
    obtain ⟨R₁, hR₁⟩ := hR
    obtain ⟨X₁, hX₁⟩ := hX
    obtain ⟨N₁, hN₁⟩ := hqdvdN
    have hdiv : (k : ℤ) * (N₁ : ℤ) = (q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2 := by
      have h := hrep
      rw [hN₁, hm₁, hX₁] at h
      push_cast at h
      have h2 : ((k : ℤ) * (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2) * (q : ℤ) := by
        linear_combination h
      exact mul_right_cancel₀ hq0 h2
    have hNm : (N₁ : ℤ) = (m₁ : ℤ) - (q : ℤ) * R₁ ^ 2 := by
      have h := hRm
      rw [hN₁, hm₁, hR₁] at h
      push_cast at h
      have hcan : ((m₁ : ℤ) - (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * R₁ ^ 2) * (q : ℤ) := by
        linear_combination h
      have hcan2 := mul_right_cancel₀ hq0 hcan
      omega
    have hdivZ : (k : ZMod q) * ((N₁ : ℕ) : ZMod q)
        = ((m₁ : ℕ) : ZMod q) * (T : ZMod q) ^ 2 := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hdiv
      simpa using h
    have hNmZ : ((N₁ : ℕ) : ZMod q) = ((m₁ : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hNm
      simpa using h
    rw [hNmZ] at hdivZ
    have hm1z : ((m₁ : ℕ) : ZMod q) ≠ 0 := by
      intro hz
      apply hqm1
      have hz' : ((((m₁ : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast hz
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz'
      exact Int.natCast_dvd_natCast.mp hdvd
    have hkT : (k : ZMod q) = (T : ZMod q) ^ 2 := by
      have h := hdivZ
      rw [mul_comm ((m₁ : ℕ) : ZMod q) _] at h
      exact mul_right_cancel₀ hm1z h
    have hk1 : ((k : ℕ) : ZMod q) = -1 := by
      have hdvd : (q : ℤ) ∣ ((k : ℕ) : ℤ) + 1 := by exact_mod_cast hqk1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
      have hz2 : ((k : ℕ) : ZMod q) + 1 = 0 := by
        simpa using hz
      linear_combination hz2
    have hsqN : IsSquare (-1 : ZMod q) := ⟨(T : ZMod q), by rw [← hk1, hkT, pow_two]⟩
    exact absurd hq4 (ZMod.exists_sq_eq_neg_one_iff.mp hsqN)
  · -- Case `¬ q ∣ m`: the valuation of `N` is even.
    have hqmB : ¬ q ∣ m := fun hd => hqm (by exact_mod_cast hd)
    have hqk : ¬ q ∣ k := fun hd => (hk4 q hqprime hd) hq4
    have hNq : ((N : ℕ) : ZMod q) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqN
      exact_mod_cast h
    have hRmZ : ((m : ℕ) : ZMod q) = (R : ZMod q) ^ 2 + ((N : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hRm
      simpa using h
    have hnsqB : ¬ IsSquare (-((((m : ℕ)) : ℤ) : ZMod q)) := by
      intro hs
      have hRz : (R : ZMod q) ≠ 0 := by
        intro hz
        apply hqmB
        have h : ((m : ℕ) : ZMod q) = 0 := by
          rw [hRmZ, hz, hNq]
          simp
        have h' : ((((m : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast h
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
        exact Int.natCast_dvd_natCast.mp hdvd
      obtain ⟨s, hs⟩ := hs
      have hRmz : (R : ZMod q) ^ 2 = ((((m : ℕ)) : ℤ) : ZMod q) := by
        have h := hRmZ
        rw [hNq, add_zero] at h
        exact_mod_cast h.symm
      have hsq1 : (-1 : ZMod q)
          = (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹) := by
        have eR : (R : ZMod q) * (R : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hRz
        have e : (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹)
            = (s * s) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) := by ring
        have e3 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2 = 1 := by
          have e4 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2
              = ((R : ZMod q) * (R : ZMod q)⁻¹) ^ 2 := by ring
          rw [e4, eR, one_pow]
        have e6 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
            = -1 := by
          have e7 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
              = -(((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2) := by
            ring
          rw [e7, e3]
        rw [e, ← hs, ← hRmz]
        exact e6.symm
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, hsq1⟩) hq4
    have hmul : padicValInt q ((k : ℤ) * (N : ℤ))
        = padicValNat q k + padicValNat q N := by
      have hk0 : (k : ℤ) ≠ 0 := by
        have := hk
        omega
      have hN0' : (N : ℤ) ≠ 0 := by
        have := hN0
        omega
      rw [padicValInt.mul hk0 hN0', padicValInt.of_nat, padicValInt.of_nat]
    have heven := even_padicValInt_sq_add_mul_sq_of_not_isSquare (p := q) hnsqB X T
    rw [← hrep, hmul, padicValNat.eq_zero_of_not_dvd hqk, zero_add] at heven
    exact heven

/-- Jacobi step, case `m ≡ 1 (mod 4)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_one_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 4 = 1) (hdvd : m ∣ q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `q ≡ -1 (mod m)` as integers.
  have hmod : (q : ℤ) % ((m : ℕ) : ℤ) = (-1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hcast : ((m : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd
    have h0 : ((q : ℤ) + 1) % ((m : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchim : ZMod.χ₄ (↑m : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hm
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hm hqodd,
      jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hmodd, hchim]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 3 (mod 8)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_three_mod_eight_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 8 = 3) (hdvd : m ∣ 2 * q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ 2 * q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 2, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `-2 * q ≡ 1 (mod m)` as integers.
  have hmod2 : (-2 * (q : ℤ)) % ((m : ℕ) : ℤ) = (1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd2 : ((m : ℕ) : ℤ) ∣ (-2 * (q : ℤ)) - 1 := by
      have hcast : ((m : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hdvd
      obtain ⟨a, ha⟩ := hcast
      exact ⟨-a, by linear_combination -ha⟩
    exact Int.emod_eq_zero_of_dvd hdvd2
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchi8 : ZMod.χ₈' (↑m : ZMod 8) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega : ¬ m % 2 = 0),
      if_pos (Or.inr hm)]
  have hJq : jacobiSym ((q : ℤ)) m = 1 := by
    have h2q1 : jacobiSym (-2 * (q : ℤ)) m = 1 := by
      rw [jacobiSym.mod_left' hmod2, jacobiSym.one_left]
    have hsplit := jacobiSym.mul_left (-2 : ℤ) ((q : ℤ)) m
    have hneg2 : jacobiSym (-2 : ℤ) m = 1 := by
      rw [jacobiSym.at_neg_two hmodd]
      exact hchi8
    rw [hsplit, hneg2, one_mul] at h2q1
    exact h2q1
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq hmodd).symm, hJq]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 2 (mod 4)`: then `q ≡ 1 (mod 4)` and `-m` is a
nonzero square in `ZMod q`. Here `m = 2 * m'` with `m'` odd. -/
private theorem isSquare_neg_of_two_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hm : m % 4 = 2) (hdvd : m ∣ q + 1) (hq8 : q % 8 = (m - 1) % 8) :
    q % 4 = 1 ∧ IsSquare (-((m : ℕ) : ZMod q))
      ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hq4 : q % 4 = 1 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmeven : Even m := Nat.even_iff.mpr (by omega)
  obtain ⟨m', hm'⟩ := hmeven
  have hm2 : m = 2 * m' := by omega
  have hm'odd : Odd m' := by
    rw [Nat.odd_iff]
    omega
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  have hmZ : ((m : ℕ) : ℤ) = 2 * ((m' : ℕ) : ℤ) := by exact_mod_cast hm2
  -- `q ≡ -1 (mod m')` as integers.
  have hmod' : (q : ℤ) % ((m' : ℕ) : ℤ) = (-1 : ℤ) % ((m' : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd' : m' ∣ q + 1 :=
      dvd_trans ⟨2, by rw [hm2]; ring⟩ hdvd
    have hcast : ((m' : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd'
    have h0 : ((q : ℤ) + 1) % ((m' : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have e1 : (-((m : ℕ) : ℤ)) = -(2 * ((m' : ℕ) : ℤ)) := by rw [hmZ]
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq4
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, e1, jacobiSym.neg _ hqodd,
      jacobiSym.mul_left, jacobiSym.at_two hqodd,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm'odd).symm,
      jacobiSym.mod_left' hmod', jacobiSym.at_neg_one hm'odd]
    have h2 : m' % 2 = 1 := Nat.odd_iff.mp hm'odd
    have hm'4 : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
    rcases hm'4 with h1 | h3
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e81 : ZMod.χ₈ (↑q : ZMod 8) = 1 := by
        have hq81 : q % 8 = 1 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_pos (by omega : q % 8 = 1 ∨ q % 8 = 7)]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four h1
      rw [e41, e81, e4m]
      norm_num
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e85 : ZMod.χ₈ (↑q : ZMod 8) = -1 := by
        have hq85 : q % 8 = 5 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_neg (by omega : ¬ (q % 8 = 1 ∨ q % 8 = 7))]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = -1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega : ¬ m' % 2 = 0),
          if_neg (by omega : ¬ m' % 4 = 1)]
      rw [e41, e85, e4m]
      norm_num
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hq4, hsq, by simpa using hqm0⟩

/-- An odd `a` coprime to `n` is coprime to `4 * n`. -/
private theorem ankeny_coprime_aux {a n : ℕ} (hodd : Odd a)
    (hcop : Nat.Coprime a n) : Nat.Coprime a (4 * n) := by
  have h2 : Nat.Coprime a 2 := by
    obtain ⟨t, ht⟩ := hodd
    have hbez : IsCoprime (((a : ℕ)) : ℤ) (((2 : ℕ)) : ℤ) := by
      refine ⟨1, -(t : ℤ), ?_⟩
      have htZ : ((a : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      omega
    have h := Int.isCoprime_iff_nat_coprime.mp hbez
    simpa using h
  have h4 : Nat.Coprime a 4 := by
    have h := Nat.coprime_mul_iff_right.mpr ⟨h2, h2⟩
    rwa [show (2 : ℕ) * 2 = 4 from rfl] at h
  exact Nat.coprime_mul_iff_right.mpr ⟨h4, hcop⟩

/-- Dirichlet helper: a residue `a` coprime to `4 * m` yields a prime
`q ≡ a (mod 4 * m)` exceeding `4 * m`. -/
private theorem ankeny_dirichlet_prime {m a : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime a (4 * m)) :
    ∃ q : ℕ, q.Prime ∧ (4 * m) < q ∧ q % (4 * m) = a % (4 * m) := by
  have hne : NeZero (4 * m) := ⟨by omega⟩
  have hunit : IsUnit ((a : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime a (4 * m)).mpr hcop
  obtain ⟨q, hqgt, hqprime, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) hunit (4 * m)
  exact ⟨q, hqprime, hqgt,
    (ZMod.natCast_eq_natCast_iff' q a (4 * m)).mp hqeq⟩

/-- From `-m` a square mod `q`, get an integer root `b₀` with `q ∣ b₀ ^ 2 + m`. -/
private theorem ankeny_sq_root_mod {q m : ℕ} [NeZero q]
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b₀ : ℤ, (q : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
  obtain ⟨s, hs⟩ := hsq
  refine ⟨((s.val : ℕ) : ℤ), ?_⟩
  have hsq0 : (((s.val : ℕ)) : ZMod q) = s := ZMod.natCast_zmod_val s
  have hcast : (s ^ 2 + ((m : ℕ) : ZMod q)) = 0 := by
    rw [pow_two, ← hs, neg_add_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, hsq0]
  exact hcast

/-- The sum-of-squares ball in `Fin 3 → ℝ`: volume, convexity, symmetry,
openness. It is the preimage of the Euclidean ball under `WithLp.toLp`. -/
private theorem volume_setOf_sum_sq_lt_fin_three {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
        = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)
    ∧ Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
    ∧ (∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2})
    ∧ IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
  have hmem : ∀ x : Fin 3 → ℝ,
      (∑ i, (x i) ^ 2 < r ^ 2)
        ↔ WithLp.toLp 2 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    intro x
    rw [Metric.mem_ball, _root_.dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rw [Real.sqrt_lt' hr]
  have hset : {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    ext x
    simp only [Set.mem_preimage]
    exact hmem x
  have hvol : MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [hset, (PiLp.volume_preserving_toLp (ι := Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact EuclideanSpace.volume_ball_fin_three _ _
  have hconv : Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Convex.linear_preimage (convex_ball _ _)
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hsymm : ∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    intro x hx
    change ∑ i, ((-x) i) ^ 2 < r ^ 2
    simp only [Pi.neg_apply, neg_sq]
    exact hx
  have hopen : IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Continuous.isOpen_preimage (PiLp.continuous_toLp 2 _) _ Metric.isOpen_ball
  exact ⟨hvol, hconv, hsymm, hopen⟩

/-- Minkowski for an ellipsoid in `ℝ³`: a real `3 × 3` matrix with nonzero
determinant sends some nonzero integer vector into the ball of radius `r`,
provided `8 * |det M| < (π * 4 / 3) * r ^ 3`. -/
private theorem exists_int_ne_zero_sum_sq_mulVec_lt
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hdet : M.det ≠ 0)
    (r : ℝ) (hr : 0 < r)
    (hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3) :
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧
      ∑ i, ((M.mulVec (fun i => ((u i : ℤ) : ℝ))) i) ^ 2 < r ^ 2 := by
  obtain ⟨hBvol, hBconv, hBsymm, -⟩ := volume_setOf_sum_sq_lt_fin_three hr
  set f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M with hf
  set S : Set (Fin 3 → ℝ) := f ⁻¹' {x | ∑ i, (x i) ^ 2 < r ^ 2} with hS
  have hSconv : Convex ℝ S := hBconv.linear_preimage f
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have hx' : f x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := hx
    have hneg : f (-x) ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
      rw [map_neg]
      exact hBsymm _ hx'
    exact hneg
  have hdetf : LinearMap.det f ≠ 0 := by
    rw [hf, LinearMap.det_toLin']
    exact hdet
  have hSvol : MeasureTheory.volume S = ENNReal.ofReal (|M.det|⁻¹) *
      (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    rw [hS,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hdetf,
      hBvol]
    congr 1
    rw [hf, LinearMap.det_toLin', abs_inv]
  have hFvol : MeasureTheory.volume
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hDpos : 0 < |M.det| := abs_pos.mpr hdet
  have hlat : MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S := by
    rw [hFvol, hfin, one_mul]
    have h2 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, hSvol, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 3),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |M.det|⁻¹),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hvol (inv_pos.mpr hDpos)
    have hinv : (8 : ℝ) = 8 * |M.det| * |M.det|⁻¹ := by field_simp
    rw [hinv]
    linear_combination hmul
  have : Countable
      ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup) :=
    inferInstanceAs
      (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) MeasureTheory.volume)
      hSsymm hSconv hlat
  have hymem : (↑x : Fin 3 → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) :=
    x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at hymem
  choose u hu using hymem
  have hAlg : ∀ n : ℤ, (algebraMap ℤ ℝ) n = (((n : ℤ)) : ℝ) := fun n => by simp
  have hu' : ∀ i, (((u i : ℤ)) : ℝ) = (↑x : Fin 3 → ℝ) i := by
    intro i
    have h1 := hu i
    rw [Pi.basisFun_repr, hAlg] at h1
    exact h1
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    apply hx0
    have hy0 : (↑x : Fin 3 → ℝ) = 0 := by
      funext i
      have h1 : u i = 0 := by simp [hu0]
      simp only [← hu' i, h1, Int.cast_zero, Pi.zero_apply]
    exact Subtype.ext (by simpa using hy0)
  · have hM : M.mulVec (fun i => ((u i : ℤ) : ℝ)) = f (↑x : Fin 3 → ℝ) := by
      rw [hf, Matrix.toLin'_apply]
      congr 1
      funext i
      exact hu' i
    rw [hM]
    simpa [hS] using hxS

/-- Small lattice point step of Ankeny's proof: for `m > 0`, `k > 0` and `b : ℤ`
there are integers `R, X, T`, not all zero, with `m ∣ R - X`, `k ∣ X - b * T`
and `k * R ^ 2 + X ^ 2 + m * T ^ 2 < 2 * m * k`. -/
private theorem ankeny_exists_small_lattice_point {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (b : ℤ) :
    ∃ R X T : ℤ, ¬ (R = 0 ∧ X = 0 ∧ T = 0) ∧ (m : ℤ) ∣ R - X ∧ (k : ℤ) ∣ X - b * T ∧
      (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (k : ℝ) * (m : ℝ), Real.sqrt (k : ℝ) * (k : ℝ),
        Real.sqrt (k : ℝ) * ((b : ℤ) : ℝ);
       0, (k : ℝ), ((b : ℤ) : ℝ);
       0, 0, Real.sqrt (m : ℝ)] with hM
  set r : ℝ := Real.sqrt (2 * (m : ℝ) * (k : ℝ)) with hr_def
  have hr_pos : 0 < r := by
    rw [hr_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hdetM : M.det
      = Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ)) := by
    rw [Matrix.det_fin_three, hM]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsk : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hsm : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hdetpos : 0 < M.det := by
    rw [hdetM]
    positivity
  have hdet : M.det ≠ 0 := ne_of_gt hdetpos
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)
      = Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [mul_comm ((m : ℝ)) ((k : ℝ))]
    exact (Real.sqrt_mul hkR.le _).symm
  have hsq2 : Real.sqrt (2 * (m : ℝ) * (k : ℝ))
      = Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [show 2 * (m : ℝ) * (k : ℝ) = 2 * ((m : ℝ) * (k : ℝ)) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  have ht1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)]
    norm_num
  have h8 : (8 : ℝ) < Real.pi * 4 / 3 * 2 * Real.sqrt 2 := by
    have hpi := Real.pi_gt_three
    have h3 : (3 : ℝ) < Real.pi * Real.sqrt 2 := by
      nlinarith [hpi, ht1, Real.pi_pos,
        Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hr2 : r ^ 2 = 2 * (m : ℝ) * (k : ℝ) := by
    rw [hr_def]
    exact Real.sq_sqrt (by positivity)
  have hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3 := by
    have e1 : |M.det|
        = (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      have e1' : Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ))
          = (m : ℝ) * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)) := by ring
      rw [abs_of_pos hdetpos, hdetM, e1', hsq]
    have e2 : r ^ 3
        = 2 * ((m : ℝ) * (k : ℝ))
          * (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ))) := by
      have er3 : r ^ 3 = r ^ 2 * r := by ring
      rw [er3, hr2, hr_def, hsq2]
      ring
    have hP : (0 : ℝ) < (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      positivity
    have hmain := mul_lt_mul_of_pos_left h8 hP
    rw [e1, e2]
    linear_combination hmain
  obtain ⟨u, hu0, hult⟩ := exists_int_ne_zero_sum_sq_mulVec_lt M hdet r hr_pos hvol
  set T : ℤ := u 2 with hT
  set X : ℤ := (k : ℤ) * u 1 + b * u 2 with hX
  set R : ℤ := (m : ℤ) * u 0 + X with hR
  have e0 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 0
      = Real.sqrt (k : ℝ) * ((R : ℤ) : ℝ) := by
    rw [hR, hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e1 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 1 = ((X : ℤ) : ℝ) := by
    rw [hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e2 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 2
      = Real.sqrt (m : ℝ) * ((T : ℤ) : ℝ) := by
    rw [hT, hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hksq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
  have hmsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
  rw [Fin.sum_univ_three, e0, e1, e2, mul_pow, mul_pow, hksq, hmsq, hr2] at hult
  have hint : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2
      < 2 * (m : ℤ) * (k : ℤ) := by
    exact_mod_cast hult
  have hdivR : (m : ℤ) ∣ R - X := ⟨u 0, by rw [hR]; ring⟩
  have hdivX : (k : ℤ) ∣ X - b * T := ⟨u 1, by rw [hX, hT]; ring⟩
  have hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0) := by
    rintro ⟨hR0, hX0, hT0⟩
    apply hu0
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hu2 : u 2 = 0 := by
      rw [hT] at hT0
      exact hT0
    have hu1 : u 1 = 0 := by
      have hX' : (k : ℤ) * u 1 + b * u 2 = 0 := by
        rw [← hX]
        exact hX0
      rw [hu2, mul_zero, add_zero] at hX'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hk0 hX'
    have hu0' : u 0 = 0 := by
      have hR' : (m : ℤ) * u 0 + X = 0 := by
        rw [← hR]
        exact hR0
      rw [hX0, add_zero] at hR'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hm0 hR'
    funext i
    fin_cases i
    · simpa using hu0'
    · simpa using hu1
    · simpa using hu2
  exact ⟨R, X, T, hne, hdivR, hdivX, hint⟩

/-- Three-square assembly: from the auxiliary modulus (`m ∣ k + 1`,
`k ∣ b ^ 2 + m`, no prime factor of `k` is `3 mod 4`), the small lattice value
`m * k` yields `m` as a sum of three natural squares. -/
private theorem ankeny_exists_three_sq_of_aux {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  obtain ⟨R, X, T, hne, hRX, hXT, hlt⟩ :=
    ankeny_exists_small_lattice_point hmpos hk b
  have hval := ankeny_lattice_value_eq hmpos hk hmk hb hne hRX hXT hlt
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hmpos
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hRle : R ^ 2 ≤ (m : ℤ) := by
    have h1 : (k : ℤ) * R ^ 2 ≤ (k : ℤ) * (m : ℤ) := by
      have hnn : (0 : ℤ) ≤ X ^ 2 + (m : ℤ) * T ^ 2 := by positivity
      linarith
    exact le_of_mul_le_mul_left h1 hkZ
  have hsq : ((((R.natAbs ^ 2 : ℕ))) : ℤ) = R ^ 2 := by
    exact_mod_cast Int.natAbs_sq R
  have hRnat : R.natAbs ^ 2 ≤ m := by
    have h2 : (((R.natAbs ^ 2 : ℕ)) : ℤ) ≤ ((m : ℕ) : ℤ) := by
      rw [hsq]
      exact hRle
    exact_mod_cast h2
  set N : ℕ := m - R.natAbs ^ 2 with hN
  have hNadd : R.natAbs ^ 2 + N = m := Nat.add_sub_cancel' hRnat
  have hRm : (m : ℤ) = R ^ 2 + (N : ℤ) := by
    have h2 : (N : ℤ) = (m : ℤ) - R ^ 2 := by
      rw [hN, Nat.cast_sub hRnat, hsq]
    linarith
  have hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2 := by
    linear_combination -hval - (k : ℤ) * hRm
  obtain ⟨a, c, hac⟩ := ankeny_exists_two_sq_of_rep hm hk hmk hk4 hRm hrep
  exact ⟨R.natAbs, a, c, by omega⟩

/-- Auxiliary modulus (Dirichlet plus reciprocity): for `m` with
`m % 8 ∈ {1, 2, 3, 5, 6}` there are `k > 0` and `b` with `m ∣ k + 1`,
`k ∣ b ^ 2 + m`, and no prime factor of `k` is `3 mod 4`. -/
private theorem ankeny_exists_aux_modulus {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ k : ℕ, 0 < k ∧ ∃ b : ℤ, m ∣ k + 1 ∧ (k : ℤ) ∣ b ^ 2 + (m : ℤ)
      ∧ ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3 := by
  have hcase : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcase with h4 | h4 | h8
  · -- Case `m % 4 = 1`: `a = 2 * m - 1`, `k = q`.
    have hm1 : 1 ≤ m := by omega
    have hodd : Odd (2 * m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (2 * m - 1) m := by
      have haZ : (((2 * m - 1 : ℕ)) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((2 * m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 2, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (2 * m - 1) % 4 = 1 := by omega
    have ha_lt : 2 * m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (2 * m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 2, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (2 * m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + 2 * m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        _ = m * (4 * (q / (4 * m)) + 2) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_one_mod_four_case hq4 h4 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 4 = 2`: `a = m - 1`, `k = q`.
    have hm2 : 2 ≤ m := by omega
    have hodd : Odd (m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (m - 1) m := by
      have haZ : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (m - 1) % 4 = 1 := by omega
    have ha_lt : m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 1, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        _ = m * (4 * (q / (4 * m)) + 1) := by ring
    have hq8 : q % 8 = (m - 1) % 8 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e8 : 8 * ((m / 2) * (q / (4 * m))) = 4 * (m * (q / (4 * m))) := by
        have hm2eq : m = 2 * (m / 2) := by omega
        calc 8 * ((m / 2) * (q / (4 * m)))
            = 4 * ((2 * (m / 2)) * (q / (4 * m))) := by ring
          _ = 4 * (m * (q / (4 * m))) := by rw [← hm2eq]
      have hq : q = (m - 1) + 8 * ((m / 2) * (q / (4 * m))) := by
        linear_combination -hdiv - e8
      rw [hq, Nat.add_mul_mod_self_left]
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hq4', hsq, hne⟩ := isSquare_neg_of_two_mod_four_case h4 hdivm hq8
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 8 = 3`: `a = (m - 1) / 2`, `k = 2 * q`.
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hodd : Odd ((m - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime ((m - 1) / 2) m := by
      have haZ : 2 * ((((m - 1) / 2 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime ((((m - 1) / 2 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-2, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa only [Int.natAbs_natCast] using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : ((m - 1) / 2) % 4 = 1 := by omega
    have ha_lt : (m - 1) / 2 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = ((m - 1) / 2) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ 2 * q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e : 2 * ((m - 1) / 2) + 1 = m := by omega
      refine ⟨8 * (q / (4 * m)) + 1, ?_⟩
      calc 2 * q + 1 = 2 * (4 * m * (q / (4 * m)) + (m - 1) / 2) + 1 := by
            omega
        _ = 8 * m * (q / (4 * m)) + (2 * ((m - 1) / 2) + 1) := by ring
        _ = 8 * m * (q / (4 * m)) + m := by rw [e]
        _ = m * (8 * (q / (4 * m)) + 1) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_three_mod_eight_case hq4 h8 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    obtain ⟨tq, htq⟩ := hqodd
    have hqoddZ : Odd (((q : ℕ)) : ℤ) := ⟨(tq : ℤ), by exact_mod_cast htq⟩
    obtain ⟨tm, htm⟩ := hmodd
    have hmoddZ : Odd (((m : ℕ)) : ℤ) := ⟨(tm : ℤ), by exact_mod_cast htm⟩
    have hqpos : 0 < q := hqprime.pos
    have hcop2q : IsCoprime (((2 : ℕ)) : ℤ) (((q : ℕ)) : ℤ) := ⟨-tq, 1, by omega⟩
    have hdivs : ∀ p : ℕ, p.Prime → p ∣ 2 * q → p % 4 ≠ 3 := by
      intro p hpprime hpk
      have h2 := hpprime.two_le
      rcases (Nat.Prime.dvd_mul hpprime).mp hpk with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2'
        · omega
        · rw [h2']
          decide
      · rcases (Nat.dvd_prime hqprime).mp h with h1 | h2'
        · omega
        · rw [h2']
          omega
    by_cases hbodd : Odd b₀
    · have h2dvd : (2 : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd (b₀ ^ 2) := by
          rw [pow_two]
          exact hbodd.mul hbodd
        have heven2 : Even (b₀ ^ 2 + (m : ℤ)) := hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hb0
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀, hdivm, h2q, hdivs⟩
    · have heven : Even b₀ := Int.not_odd_iff_even.mp hbodd
      have hbodd' : Odd (b₀ + ((q : ℕ) : ℤ)) := heven.add_odd hqoddZ
      have hqb : (q : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have e : (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)
            = (b₀ ^ 2 + (m : ℤ)) + (q : ℤ) * (2 * b₀ + (q : ℤ)) := by ring
        rw [e]
        exact dvd_add hb0 (dvd_mul_right _ _)
      have h2dvd : (2 : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd ((b₀ + ((q : ℕ) : ℤ)) ^ 2) := by
          rw [pow_two]
          exact hbodd'.mul hbodd'
        have heven2 : Even ((b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)) :=
          hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hqb
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀ + ((q : ℕ) : ℤ), hdivm, h2q, hdivs⟩

/-- Squarefree case: every squarefree `m` with `m % 8 ≠ 7` is a sum of three
natural squares. -/
private theorem exists_three_sq_of_squarefree_of_mod_eight_ne_seven {m : ℕ}
    (hm : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have h4 : ¬ 4 ∣ m := by
    intro hdvd
    have h22 : 2 * 2 ∣ m := by
      have h44 : (4 : ℕ) = 2 * 2 := rfl
      rwa [h44] at hdvd
    exact (Nat.squarefree_iff_prime_squarefree.mp hm) 2 Nat.prime_two h22
  have hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by
    have h8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h0 : m % 8 ≠ 0 := by
      intro h0
      apply h4
      have hdvd8 : 8 ∣ m := Nat.dvd_of_mod_eq_zero h0
      omega
    have h44 : m % 8 ≠ 4 := by
      intro h44
      apply h4
      have hdiv := Nat.div_add_mod m 8
      omega
    omega
  obtain ⟨k, hk, b, hmk, hb, hk4⟩ := ankeny_exists_aux_modulus hmpos hmod
  exact ankeny_exists_three_sq_of_aux hm hk hmk hb hk4

/-- An odd natural is `1`, `3`, `5`, or `7` mod `8`. -/
private theorem odd_mod_eight {c : ℕ} (h : Odd c) :
    c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by
  obtain ⟨t, ht⟩ := h
  omega

/-- Legendre's three-square theorem: a natural number `n` is a sum of three
    squares provided it is not of the form `4 ^ a * (8 * b + 7)`.
    Source: Soufiane Mezroui, Abdelmalek Azizi, and M'hammed Ziane,
    "On a Conjecture of Farhi", Journal of Integer Sequences 17 (2014),
    source TeX lines 122-127,
    https://cs.uwaterloo.ca/journals/JIS/VOL17/Mezroui/soufiane4.tex
    (full source SHA-256
    `e3121b115a35156b3aae46f175bfb165ab45588165b59569ce5d9061c52c104f`,
    normalized theorem-span SHA-256
    `fd5d4315a995eda1995848786e22b3563ea1dd2080f3a1598e907d36082a6180`).

    Proves `Wanted` entry `exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven`. -/
theorem exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (n : Nat)
    (h : ¬ ∃ a b : Nat, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : Nat, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, by simp⟩
  obtain ⟨e, n', hn4, hn_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 4 (by norm_num)
  have hn'pos : 0 < n' := Nat.pos_of_ne_zero fun h0 => hn.ne' (by rw [hn_eq, h0, mul_zero])
  obtain ⟨m, c, hmpos, hc, hcm, hmsq⟩ := Nat.sq_mul_squarefree_of_pos hn'pos
  have hcodd : Odd c := by
    by_contra hcon
    rw [Nat.not_odd_iff_even] at hcon
    obtain ⟨t, ht⟩ := hcon
    apply hn4
    have h4c : 4 ∣ c ^ 2 := ⟨t * t, by rw [ht]; ring⟩
    have hc2n : c ^ 2 ∣ n' := ⟨m, hcm.symm⟩
    exact dvd_trans h4c hc2n
  have hc2 : c ^ 2 % 8 = 1 := by
    have hodd8 := odd_mod_eight hcodd
    rw [Nat.pow_mod]
    rcases hodd8 with h | h | h | h <;> rw [h]
  have hnm : n' % 8 = m % 8 := by
    have e : (c ^ 2 * m) % 8 = m % 8 := by
      rw [Nat.mul_mod, hc2, Nat.one_mul]
      omega
    rwa [hcm] at e
  have hm7 : m % 8 ≠ 7 := by
    intro hm7
    apply h
    have hnm7 : n' % 8 = 7 := hnm.trans hm7
    have hn'' : n' = 8 * (n' / 8) + 7 := by omega
    refine ⟨e, n' / 8, ?_⟩
    rw [hn_eq, ← hn'']
  obtain ⟨x, y, z, hxyz⟩ :=
    exists_three_sq_of_squarefree_of_mod_eight_ne_seven hmsq hm7
  have h4e : (4 : ℕ) ^ e = (2 ^ e) ^ 2 := by
    have g1 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have g2 : (2 ^ e) ^ 2 = 2 ^ (e * 2) := by
      rw [← pow_mul]
    rw [g1, g2, mul_comm e 2]
  have hfin : (2 ^ e * c * x) ^ 2 + (2 ^ e * c * y) ^ 2 + (2 ^ e * c * z) ^ 2
      = 4 ^ e * n' := by
    rw [← hcm, ← hxyz, h4e]
    ring
  refine ⟨2 ^ e * c * x, 2 ^ e * c * y, 2 ^ e * c * z, ?_⟩
  rw [hn_eq]
  exact hfin

end Nat

/-
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

/-! # A396760. Micic's four-square balance records

For each positive n minimize the largest coordinate among all four-square
representations of n. Subtract the lower bound ceil(sqrt(n/4)). The
strict record positions are the three isolated entries and the three
geometric progressions in the theorem below.

Legendre's three-square theorem is supplied by the ATLAS formalization.
The bounded-coordinate estimate, arithmetic elimination, checked
witnesses, and record comparison are developed in the companion modules.
-/

namespace Conjectures.A396760
open FourSquareBalance

theorem micic (n : ℕ) :
    (0<n ∧ ∀ j,0<j → j<n → sourceGap j<sourceGap n) ↔
    (n=1 ∨ n=11 ∨ n=53 ∨ (∃ k : ℕ,n=96*4^k) ∨
      (∃ k : ℕ,n=224*4^k) ∨ ∃ k : ℕ,n=2816*4^k) := by
  simpa only [original_gap,record,listed] using
    characterize Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n

end Conjectures.A396760

theorem OMA.solution : type_of% @OMA.S_oeis_a396760.main := by
  intro n
  simpa only [OMA.S_oeis_a396760.sourceGap,OMA.S_oeis_a396760.sourceLargest,OMA.S_oeis_a396760.sorted,Conjectures.FourSquareBalance.sourceGap,
    Conjectures.FourSquareBalance.sourceLargest,Conjectures.FourSquareBalance.sorted] using
    Conjectures.A396760.micic n
