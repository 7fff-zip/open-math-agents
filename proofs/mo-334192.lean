import OMAStatements.S_mo_334192
import Mathlib

-- Credit: @RoaringRagnar
-- Source: https://mathoverflow.net/questions/334192
namespace GeometricTrace
abbrev Q := QuadraticAlgebra ℤ (-2) 1
def w : Q := ⟨0,1⟩
def B : Q := ⟨47540771409549136545,-205776398134467822195⟩
def T (n : ℕ) : ℤ := QuadraticAlgebra.trace (w^n)

theorem step144 : w^144 = 1+17*B := by
  have h1 : w^1 = (⟨0,1⟩ : Q) := by simp [w]
  have h2 : w^2 = (⟨-2,1⟩ : Q) := by
    rw [show 2 = 1+1 by decide, pow_add,h1]
    rfl
  have h4 : w^4 = (⟨2,-3⟩ : Q) := by
    rw [show 4 = 2+2 by decide, pow_add,h2]
    rfl
  have h8 : w^8 = (⟨-14,-3⟩ : Q) := by
    rw [show 8 = 4+4 by decide, pow_add,h4]
    rfl
  have h9 : w^9 = (⟨6,-17⟩ : Q) := by
    rw [show 9 = 8+1 by decide, pow_add,h8,h1]
    rfl
  have h18 : w^18 = (⟨-542,85⟩ : Q) := by
    rw [show 18 = 9+9 by decide, pow_add,h9]
    rfl
  have h36 : w^36 = (⟨279314,-84915⟩ : Q) := by
    rw [show 36 = 18+18 by decide, pow_add,h18]
    rfl
  have h72 : w^72 = (⟨63595196146,-40225339395⟩ : Q) := by
    rw [show 72 = 36+36 by decide, pow_add,h36]
    rfl
  have h144 : w^144 = (⟨808193113962335321266,-3498198768285952977315⟩ : Q) := by
    rw [show 144 = 72+72 by decide, pow_add,h72]
    rfl
  rw [h144]
  rfl

theorem lift17 {R : Type*} [CommRing R] (t a : R) :
    ∃ b : R, (1+17*t*a)^17 = 1+17^2*t*(a+17*b) := by
  refine ⟨8*t^1*a^2 + 680*t^2*a^3 + 40460*t^3*a^4 + 1788332*t^4*a^5 + 60803288*t^5*a^6 + 1624316408*t^6*a^7 + 34516723670*t^7*a^8 + 586784302390*t^8*a^9 + 7980266512504*t^9*a^10 + 86331974089816*t^10*a^11 + 733821779763436*t^11*a^12 + 4798065483068620*t^12*a^13 + 23304889489190440*t^13*a^14 + 79236624263247496*t^14*a^15 + 168377826559400929*t^15*a^16 + 168377826559400929*t^16*a^17, ?_⟩
  ring

theorem lift_tower (r : ℕ) :
    ∃ u : Q, (w^144)^(17^r) = 1+17^(r+1)*(B+17*u) := by
  induction r with
  | zero => exact ⟨0, by simpa using step144⟩
  | succ r ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := lift17 ((17:Q)^r) (B+17*u)
    refine ⟨u+v, ?_⟩
    rw [pow_succ (17:ℕ) r, pow_mul,hu]
    simp only [pow_succ] at hv ⊢
    convert! hv using 1 <;> ring

theorem first_order {R : Type*} [CommRing R] (a t : R) (k : ℕ) :
    ∃ v : R, (1+t*a)^k = 1+t*((k:R)*a+t*v) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v + a*((k:R)*a+t*v), ?_⟩
    rw [pow_succ,hv,Nat.cast_succ]
    ring


local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem tr_scalar (k : ℤ) (y : Q) :
    QuadraticAlgebra.trace ((k:Q)*y) = k*QuadraticAlgebra.trace y := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, Int.cast_id]

theorem tr_nonzero (n : ℕ) : ((QuadraticAlgebra.trace (w^n*B) : ℤ) : ZMod 17) ≠ 0 := by
  let y : Q := w^n*B
  have hn : y.norm = 2^n*B.norm := by
    rw [show y = w^n*B from rfl, map_mul, map_pow]
    rfl
  have hB : (B.norm : ZMod 17) = 4 := by decide
  have hcast := congrArg (fun z : ℤ => (z : ZMod 17)) hn
  push_cast at hcast
  rw [hB] at hcast
  change ((QuadraticAlgebra.trace y : ℤ) : ZMod 17) ≠ 0
  intro ht
  simp only [QuadraticAlgebra.trace_def, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, one_mul] at ht
  rw [QuadraticAlgebra.norm_def] at hcast
  push_cast at hcast
  let c : ZMod 17 := 2 * 6^n
  have hc : c ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
  have hc2 : c^2 = 2^n * 4 := by
    dsimp [c]
    rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, show (6:ZMod 17)^2=2 by decide]
    ring
  have him : (y.im : ZMod 17) = -2*y.re := by linear_combination ht
  have h7 : 7*(y.re:ZMod 17)^2=c^2 := by
    rw [him] at hcast
    rw [hc2]
    linear_combination hcast
  have forb : ∀ a b : ZMod 17, b ≠ 0 → 7*a^2 ≠ b^2 := by decide
  exact forb _ c hc h7

theorem trace_separates (n k : ℕ) (hk : 0 < k) : T (n+144*k) ≠ T n := by
  obtain ⟨r,l,hl,hk'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' 17 (by decide)
  obtain ⟨u,hu⟩ := lift_tower r
  obtain ⟨v,hv⟩ := first_order (B+17*u) ((17:Q)^(r+1)) l
  let C := (l:Q)*u + 17^r*v
  have hw : w^(n+144*k) = w^n +
      (((17:ℤ)^(r+1):ℤ):Q)*(((l:ℤ):Q)*(w^n*B) + ((17:ℤ):Q)*(w^n*C)) := by
    rw [hk',pow_add, ← Nat.mul_assoc, pow_mul, pow_mul,hu,hv]
    dsimp [C]
    push_cast
    rw [pow_succ]
    ring
  intro he
  unfold T at he
  rw [hw,map_add,tr_scalar,map_add,tr_scalar,tr_scalar] at he
  have hzero : (17:ℤ)^(r+1)*((l:ℤ)*QuadraticAlgebra.trace (w^n*B) +
      17*QuadraticAlgebra.trace (w^n*C))=0 := by linarith only [he]
  have hcancel := (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have hmod := congrArg (fun x : ℤ => (x : ZMod 17)) hcancel
  push_cast at hmod
  have hz : (17:ZMod 17) = 0 := by decide
  simp only [hz,zero_mul,add_zero] at hmod
  have hl' : (l : ZMod 17) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hl
  exact (mul_ne_zero hl' (tr_nonzero n)) hmod

open OMA.S_mo_334192 Set Filter

theorem z_square : z*z = z-2 := by
  unfold z
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]

theorem z_eval (n : ℕ) : z^n = ((w^n).re:ℂ) + ((w^n).im:ℂ)*z := by
  induction n with
  | zero => change (1:ℂ) = ((1:ℤ):ℂ) + ((0:ℤ):ℂ)*z; norm_num
  | succ n ih =>
    rw [pow_succ z,ih,pow_succ w]
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,w]
    linear_combination (((⟨0,1⟩:Q)^n).im:ℂ)*z_square

theorem z_trace (n : ℕ) : 2*(z^n).re = (T n:ℝ) := by
  rw [z_eval]
  simp [T,QuadraticAlgebra.trace_def,Complex.mul_re,z,Complex.div_ofNat_re]
  ring

theorem code_injective : Function.Injective (fun n : ℕ => (n%144,T n)) := by
  intro a b he
  have hm := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  change a%144=b%144 at hm
  change T a=T b at ht
  have aux (i j : ℕ) (hij : i < j) (h : i%144=j%144) : T i ≠ T j := by
    let k := j/144-i/144
    have hk : 0 < k := by dsimp [k]; omega
    have hj : j=i+144*k := by dsimp [k]; omega
    rw [hj]
    exact (trace_separates i k hk).symm
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim (aux a b hab hm ht)
  · exact hab
  · exact False.elim (aux b a hab hm.symm ht.symm)

theorem growth : Tendsto (fun n : ℕ => |(z^n).re|) atTop atTop := by
  apply tendsto_atTop.2
  intro L
  let A : ℤ := ⌈2*L⌉
  have hf : {n : ℕ | T n ∈ Icc (-A) A}.Finite := by
    apply Set.Finite.of_injOn (f := fun n : ℕ => (n%144,T n)) (t := (Iio 144) ×ˢ (Icc (-A) A))
    · intro n hn
      exact ⟨Nat.mod_lt _ (by decide),hn⟩
    · exact code_injective.injOn
    · exact (Set.finite_lt_nat 144).prod (Set.finite_Icc ..)
  obtain ⟨N,hN⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  have hnot : T n ∉ Icc (-A) A := fun h => (not_le_of_gt hn) (hN h)
  have hL : 2*L ≤ (A:ℝ) := Int.le_ceil _
  have he := z_trace n
  by_contra! h
  have ha := abs_lt.mp h
  apply hnot
  constructor
  · exact_mod_cast (show (-(A:ℝ)) ≤ (T n:ℝ) by linarith [ha.1])
  · exact_mod_cast (show (T n:ℝ) ≤ (A:ℝ) by linarith [ha.2])

end GeometricTrace
theorem OMA.solution : type_of% @OMA.S_mo_334192.main := GeometricTrace.growth
