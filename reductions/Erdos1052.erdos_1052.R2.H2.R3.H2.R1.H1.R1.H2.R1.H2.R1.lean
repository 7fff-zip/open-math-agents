import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Let a=4l+2 and write W(n) for the sum of ceil(log₂ p) over prime factors
with multiplicity. Under the exact balance, if W(c)≤W(U(c)), either a is
2 or 6 or a prime factor p of c has p−1=2^u(2^l−1). Thus all direct
Cunningham seed primes are bounded for each such c. The proof follows
the forced sequence 2^u(2^l−1)+1; primality along that entire sequence
is impossible for l≥2. The order partition and the earlier forest count
are unnecessary for this criterion.

The Gaussian quotient pairs also deal with indices which use up the
available dyadic weight. The remaining binary-seed hypothesis is restricted
to indices below that threshold. Earlier dyadic-weight identities are due
to TexanJimBo in PR 59230, and the two conjugate factors follow the
Aurifeuillean factorization used in vidinsky's reduction.
-/

namespace Erdos1052.AurifeuilleTower

/-- Both coherent Gaussian quotients clear half of the central power.
The quotient at the smaller starting norm also clears the central power. -/
theorem complementary_layers {m k : ℕ} (hm : Odd m) (hk : Odd k) (hm3 : 3 ≤ m) (hk3 : 3≤k) :
    ∃ f g : ℕ, 4^(m*k)+1=(4^m+1)*f*g ∧ 2^(m*k-m) < f ∧ 2^(m*k-m) < 2*g := by
  let z : GaussianInt := ⟨1, 1⟩

  let F (n : ℕ) : ℕ := (z ^ n - 1).norm.natAbs

  let G (n : ℕ) : ℕ := (z ^ n + 1).norm.natAbs

  have cast_F (n : ℕ) : (F n : ℤ) = (z ^ n - 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

  have cast_G (n : ℕ) : (G n : ℤ) = (z ^ n + 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)


  have norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
    obtain ⟨k, rfl⟩ := h
    exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

  have factor_dvd {n m : ℕ} (h : n ∣ m) : F n ∣ F m :=
    norm_dvd (dvd_pow_sub_one_of_dvd h)

  have other_factor_dvd (n k : ℕ) (hk : Odd k) : G n ∣ G (n * k) := by
    apply norm_dvd
    simpa [pow_mul] using hk.add_dvd_pow_add_pow (z ^ n) (1 : GaussianInt)

  have factor_pair {n : ℕ} (hn : Odd n) : F n * G n = 4 ^ n + 1 := by
    obtain ⟨k, hk⟩ := hn
    have hshape : n = 2 * k + 1 := by omega
    have h4 : z ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
    have h2 : z ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
    have hprod : (z ^ n - 1) * (z ^ n + 1) = z ^ (4 * k) * z ^ 2 - 1 := by
      rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
      ring
    apply Int.ofNat_injective
    change ((F n * G n : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
    push_cast
    rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
    rw [hshape, pow_add, pow_mul]
    simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
    ring_nf
    rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
    have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
      change (((-4 : ℤ) : GaussianInt)^k).re = _
      rw [← Int.cast_pow, Zsqrtd.re_intCast]
    have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
      change (((-4 : ℤ) : GaussianInt)^k).im = _
      rw [← Int.cast_pow, Zsqrtd.im_intCast]
    rw [hreal, himag]
    ring

  have coordinates_of_odd_power (j : ℕ) :
      (((z ^ (2*j+1)).re = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
      (((z ^ (2*j+1)).im = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).im = -(2 : ℤ)^j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
        show z^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
      simp only [mul_zero, neg_one_mul, zero_add, add_zero]
      rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp


  have opposite_deviations {m j : ℕ} (e : m=2*j+1) :
      (F m + 2^(j+1) = 2^m+1 ∧ G m = 2^m+1+2^(j+1)) ∨
      (G m + 2^(j+1) = 2^m+1 ∧ F m = 2^m+1+2^(j+1)) := by
    let x := z^m
    have hn : x.norm = (2:ℤ)^m := by
      change (Zsqrtd.normMonoidHom (z^m)) = _
      rw [map_pow, show Zsqrtd.normMonoidHom z = 2 by decide]
    have hf : (F m : ℤ) = x.norm + 1 - 2*x.re := by
      rw [cast_F]; change (x-1).norm = _
      simp [Zsqrtd.norm]
      ring
    have hg : (G m : ℤ) = x.norm + 1 + 2*x.re := by
      rw [cast_G]; change (x+1).norm = _
      simp [Zsqrtd.norm]
      ring
    have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
      dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
    rw [hn] at hf hg
    rcases signs with h | h
    · left; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith
    · right; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith


  have layer_margins {A T u d y : ℕ} (hT : 2 ≤ T) (hu : 4 ≤ u) (hA : 2*T ≤ A)
      (dmax : d ≤ A+1+T) (ymin : A*u^2+1 ≤ y+T*u) :
      d*u^2 < 2*y ∧ (d+T = A+1 → d*u^2 < y) := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hT
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hA
    have spare : (A+1+T)*u^2+2*T*u < 2*(A*u^2+1) := by
      rw [hr,hv,ht]; ring_nf; omega
    have small : u^2+T*u < T*u^2+1 := by rw [hv,ht]; ring_nf; omega
    constructor
    · nlinarith only [spare,ymin,Nat.mul_le_mul_right (u^2) dmax]
    · intro h
      nlinarith only [ymin,small,congrArg (fun a : ℕ => a*u^2) h]
  obtain ⟨j,hj⟩ := hm
  have hmj : m=2*j+1 := by omega
  have hmOdd : Odd m := ⟨j,hj⟩
  obtain ⟨b,hb⟩ := hk
  have hkb : k=2*b+1 := by omega
  have hkOdd : Odd k := ⟨b,hb⟩
  let l := m*b
  let u := 2^l
  have hidx : m*k=m+l*2 := by rw [hkb]; dsimp [l]; ring
  have hl : 2≤l := by dsimp [l]; nlinarith only [hm3,Nat.mul_le_mul_left m (show 1≤b by omega)]
  have hu : 4≤u := Nat.pow_le_pow_right (by decide : 0<2) hl
  have hT : 2≤2^(j+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j+1)
  have hA : 2*2^(j+1) ≤ 2^m := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hscale : 2^(m*k-m)=u^2 := by rw [show m*k-m=l*2 by omega,pow_mul]
  have hcenter : 2^(m*k)=2^m*u^2 := by rw [hidx,pow_add,pow_mul]
  have hdelta : 2^(j+l+1)=2^(j+1)*u := by rw [show j+l+1=j+1+l by omega,pow_add]
  have top := opposite_deviations (m:=m*k) (j:=j+l) (by omega)
  rw [hcenter,hdelta] at top
  have bottom := opposite_deviations hmj
  obtain ⟨f,hf⟩ := factor_dvd (dvd_mul_right m k)
  obtain ⟨g,hg⟩ := other_factor_dvd m k hkOdd
  have hfI := layer_margins hT hu hA (show F m≤2^m+1+2^(j+1) by omega)
    (show 2^m*u^2+1≤F (m*k)+2^(j+1)*u by omega)
  have hgI := layer_margins hT hu hA (show G m≤2^m+1+2^(j+1) by omega)
    (show 2^m*u^2+1≤G (m*k)+2^(j+1)*u by omega)
  have prod : 4^(m*k)+1=(4^m+1)*f*g := by
    rw [←factor_pair (hmOdd.mul hkOdd),←factor_pair hmOdd,hf,hg]; ring
  rw [hscale]
  rcases bottom with ⟨small,_⟩ | ⟨small,_⟩
  · obtain ⟨_,left⟩ := hfI
    have lo := left small
    rw [hf] at lo
    have hi := hgI.1
    rw [hg,←Nat.mul_left_comm] at hi
    exact ⟨f,g,prod,Nat.lt_of_mul_lt_mul_left lo,Nat.lt_of_mul_lt_mul_left hi⟩
  · have lo := hgI.2 small
    rw [hg] at lo
    have hi := hfI.1
    rw [hf,←Nat.mul_left_comm] at hi
    exact ⟨g,f,by rw [prod]; ring,Nat.lt_of_mul_lt_mul_left lo,Nat.lt_of_mul_lt_mul_left hi⟩

end Erdos1052.AurifeuilleTower

/- The following dyadic weight calculations are from @TexanJimBo, PR #59230, registered reduction
Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2. -/
namespace OMA.GaussianWeight
open Finset
theorem rounding_majorant (l : List ℕ) : l.prod ≤ 2^(l.map (Nat.clog 2)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) p) ih

section

variable {w : ℕ → ℕ}

theorem weight_mul (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x*y) = w x + w y := by
  rw [shape, shape, shape]
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map (Nat.clog 2)).sum_eq

theorem weight_prime (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {p : ℕ} (hp : p.Prime) : w p = Nat.clog 2 p := by
  simp [shape, Nat.primeFactorsList_prime hp]

theorem le_weight_power (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {n : ℕ} (hn : n ≠ 0) : n ≤ 2^(w n) := by
  rw [shape]
  simpa [Nat.prod_primeFactorsList hn] using rounding_majorant n.primeFactorsList

theorem shift_bound (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (p : ℕ) : Nat.clog 2 p ≤ w (1+p) :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((by omega : p ≤ 1+p).trans (le_weight_power shape (by omega)))

theorem weight_prod (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [shape]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (mem_insert_of_mem hq)
    rw [prod_insert h, sum_insert h, weight_mul shape (hn p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hS), ih hS]

theorem weight_two_pow (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (a : ℕ) : w (2^a) = a := by
  induction a with
  | zero => simp [shape]
  | succ a ih =>
    rw [pow_succ, weight_mul shape (by positivity) (by decide), ih, weight_prime shape Nat.prime_two]
    rfl

theorem weight_balance (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w (2^a+1) + w V + (∑ p ∈ S, w (1+p)) = a+1+w c+(∑ p ∈ S, Nat.clog 2 p) := by
  have h := congrArg w bal
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hQ : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [weight_mul shape (x := (2^a+1)*V) (mul_ne_zero (by positivity) hV) hQ,
      weight_mul shape (x := 2^a+1) (by positivity) hV, weight_mul shape (x := 2^(a+1)*c) (mul_ne_zero (by positivity) hc) hP,
      weight_mul shape (x := 2^(a+1)) (by positivity) hc, weight_two_pow shape,
      weight_prod shape S (fun p => 1+p) (fun _ _ => by omega),
      weight_prod shape S (fun p => p) (fun p h => (hp p h).ne_zero)] at h
  have primes : (∑ p ∈ S, w p) = ∑ p ∈ S, Nat.clog 2 p :=
    sum_congr rfl (fun p hs => weight_prime shape (hp p hs))
  omega

end
end OMA.GaussianWeight

namespace OMA.GaussianWeight
open Finset

private theorem major (n : ℕ) (hn : n≠0) : n ≤ 2^((n.primeFactorsList.map (Nat.clog 2)).sum) := le_weight_power (fun _ => rfl) hn
/-- A dyadic majorant of a lower Aurifeuillean conjugate is sharp only
at a prime. The deficit `delta` satisfies `delta² = 2*D−1`. Every prime
divisor of `D` is 1 modulo 4 and therefore misses its next dyadic power
by at least three. -/
theorem prime_of_square_deficit {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (sq : delta^2+1=2*D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t ∣ D := Nat.minFac_dvd _
  have t2 : t≠2 := by
    intro h
    exact (Nat.not_even_iff_odd.mpr oddD) (even_iff_two_dvd.mpr (h ▸ div))
  have ot := Nat.odd_iff.mp (pt.odd_of_ne_two t2)
  have hdiv : t∣delta^2+1 := sq ▸ div.mul_left 2
  let : Fact t.Prime := ⟨pt⟩
  have modr : t%4≠3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=t) (y:=(delta:ZMod t)) (by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h
    linear_combination h)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have etwo : 2≤e := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0<2) (show e≤1 by omega)
    norm_num at small
    have lower := pt.two_le
    omega
  have fits : t+3 ≤ 2^e := by
    have binary : 4∣2^e := by
      change (2:ℕ)^2 ∣ 2^e
      exact pow_dvd_pow 2 etwo
    omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum = e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have gap := Nat.mul_le_mul fits (major k kpos.ne')
  have small : 3*k ≤ delta := by nlinarith only [gap,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  have mulhi := Nat.mul_le_mul_right k tk
  have squares := Nat.mul_le_mul small small
  nlinarith only [sq,hk,squares,mulhi,kpos]

theorem lower_conjugate_prime {j m D : ℕ} (hj : 0<j) (idx : m=2*j+1)
    (low : D+2^(j+1)=2^m+1) (wd : (D.primeFactorsList.map (Nat.clog 2)).sum ≤ m) : D.Prime := by
  let x : ℕ := 2^j
  have big : 2≤x := Nat.le_self_pow hj.ne' 2
  have power : 2^m=2*x^2 := by
    rw [idx,pow_succ,Nat.mul_comm 2 j,pow_mul]; ring
  have shape : D+2*x=2*x^2+1 := by simpa [power,pow_succ,x,Nat.mul_comm] using low
  let delta := 2*x-1
  have dl : delta+1=2*x := by dsimp [delta]; omega
  have nontriv : 1<D := by nlinarith only [shape,big,Nat.mul_le_mul_left x big]
  have parity : Odd D := Nat.odd_iff.mpr (by omega)
  apply prime_of_square_deficit nontriv parity (M:=m) (delta:=delta) (by omega) _ wd
  have h := congrArg (fun z : ℕ => z^2) dl
  nlinarith only [h,shape,dl]

/-- A nontrivial odd integer within a square-root gap below a dyadic
power can have additive ceiling weight at most that exponent only if prime. -/
theorem prime_near_dyadic {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (gap : delta^2<D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t∣D := Nat.minFac_dvd _
  have oddt := Nat.odd_iff.mp (oddD.of_dvd_nat div)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have posE : 0<e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at major_t
    have low := pt.two_le
    omega
  have evenpow : 2∣2^e := dvd_pow_self _ posE.ne'
  have fits : t+1 ≤ 2^e := by omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum=e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have lower := Nat.mul_le_mul fits (major k kpos.ne')
  have kd : k≤delta := by nlinarith only [lower,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  nlinarith only [Nat.mul_le_mul kd kd,Nat.mul_le_mul_right k tk,hk,gap]


end OMA.GaussianWeight

/- Primality obstruction for the chain 2^u(2^ℓ−1)+1. -/

namespace Erdos1052.GaussianChainObstruction

/-- The Φ₆ factor in Φ₆(y⁵) is proper when y is a nontrivial power of two.
We use the polynomial expressions after translating y by one so that all
coefficients are natural numbers. -/
theorem multiple_of_five {l : ℕ} (hl : 5≤l) (hd : 5∣l) :
    ¬(2^l*(2^l-1)+1).Prime := by
  obtain ⟨k,hk⟩ := hd
  have kpos : 1≤k := by omega
  let t := 2^k-1
  have tk : 2^k=t+1 := by dsimp [t]; have := Nat.two_pow_pos k; omega
  have tpos : 1≤t := by have := Nat.pow_le_pow_right (by decide : 0<2) kpos; omega
  have powl : 2^l=(t+1)^5 := by rw [hk,Nat.mul_comm 5 k,pow_mul,tk]
  have subl : 2^l-1=t^5+5*t^4+10*t^3+10*t^2+5*t := by
    have h : 2^l=(t^5+5*t^4+10*t^3+10*t^2+5*t)+1 := by rw [powl]; ring
    omega
  let f := t^2+t+1
  let g := t^8+9*t^7+35*t^6+76*t^5+99*t^4+76*t^3+30*t^2+4*t+1
  have fac : 2^l*(2^l-1)+1=f*g := by rw [subl,powl]; dsimp [f,g]; ring
  have hf : 2≤f := by dsimp [f]; omega
  have hg : 1<g := by dsimp [g]; omega
  apply Nat.not_prime_of_dvd_of_lt (m:=f)
  · exact ⟨g,fac⟩
  · exact hf
  · rw [fac]; simpa using Nat.mul_lt_mul_of_pos_left hg (by omega : 0<f)

/-- The ten possible powers of 2 modulo 11 reach every nonzero residue.
Outside exponent 0 modulo 10 this supplies a composite term by u=10. -/
theorem eleven_witness {l : ℕ} (hl : 10≤l) (hn : ¬10∣l) :
    ∃ u : ℕ, 1≤u ∧ u≤10 ∧ 11∣2^u*(2^l-1)+1 ∧ 11<2^u*(2^l-1)+1 := by
  have table : ∀ r : Fin 10, r.val≠0 → ∃ u : Fin 11, 1≤u.val ∧
      (2:ZMod 11)^u.val*((2:ZMod 11)^r.val-1)+1=0 := by decide
  have eqmod : (2:ZMod 11)^l=(2:ZMod 11)^(l%10) := by
    calc
      _ = (2:ZMod 11)^(l%10+10*(l/10)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
  obtain ⟨u,up,uz⟩ := table ⟨l%10,Nat.mod_lt _ (by decide)⟩
    (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have divisor : 11∣2^u.val*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 11).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,eqmod]
    exact uz
  have sl : 2^10 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have growth := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos u.val)
  exact ⟨u.val,up,by have := u.isLt; omega,divisor,by norm_num at sl; omega⟩

theorem chain_obstruction {l : ℕ} (hl : 10≤l) :
    ∃ u : ℕ, 1≤u ∧ u≤l+1 ∧ ¬(2^u*(2^l-1)+1).Prime := by
  by_cases h : 10∣l
  · exact ⟨l,by omega,by omega,multiple_of_five (by omega) ((by decide : 5∣10).trans h)⟩
  obtain ⟨u,up,ub,div,big⟩ := eleven_witness hl h
  exact ⟨u,up,by omega,Nat.not_prime_of_dvd_of_lt div (by decide) big⟩

set_option maxRecDepth 8192 in
/-- The full chain consists of primes exactly when l=1, when it is 3,5. -/
theorem all_prime_iff {l : ℕ} :
    (∀ u : ℕ, 1≤u → u≤l+1 → (2^u*(2^l-1)+1).Prime) ↔ l=1 := by
  constructor
  · intro all
    by_contra ne
    by_cases hl : 10≤l
    · obtain ⟨u,lo,hi,comp⟩ := chain_obstruction hl
      exact comp (all u lo hi)
    let pick (j : Fin 10) : ℕ := if j.val=2 ∨ j.val=4 then 3 else if j.val=6 then 2 else 1
    have table : ∀ j : Fin 10, j.val≠1 → 1≤pick j ∧ pick j≤j.val+1 ∧
        ¬(2^(pick j)*(2^j.val-1)+1).Prime := by decide
    obtain ⟨lo,hi,comp⟩ := table ⟨l,by omega⟩ ne
    exact comp (all _ lo hi)
  · rintro rfl u lo hi
    interval_cases u <;> decide

end Erdos1052.GaussianChainObstruction

/- A finite prime-chain test for cores with no spare dyadic weight. -/
namespace OMA.TightCore
open Finset
open OMA.GaussianWeight (prime_near_dyadic lower_conjugate_prime weight_mul weight_prime shift_bound le_weight_power)

-- Rounding bounds for the multiplicative seed, in the form of the merged PR 59230.
private theorem no_slack {a c U : ℕ} {S : Finset ℕ} (hc : 0<c) (hU : 0<U)
    (prime : ∀ p∈S, p.Prime) (flat : (2^a+1)*U*(∏p∈S,(1+p))=2^(a+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) : ((2^a+1).primeFactorsList.map (Nat.clog 2)).sum ≤ a+1 ∧ ∀ p∈S, ((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p := by
  classical
  have budget := OMA.GaussianWeight.weight_balance (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) hc.ne' hU.ne' prime flat
  have seed : a+1 ≤ ((2^a+1).primeFactorsList.map (Nat.clog 2)).sum := by
    have h := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show 2^a+1≠0 by positivity)
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) (show ((2^a+1).primeFactorsList.map (Nat.clog 2)).sum≤a by omega)
    omega
  have cost : (∑p∈S,(((1+p).primeFactorsList.map (Nat.clog 2)).sum-Nat.clog 2 p))+(∑p∈S,Nat.clog 2 p)=∑p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Nat.sub_add_cancel (shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) p)
  refine ⟨by omega,fun p h => ?_⟩
  have one := Finset.single_le_sum (fun q (_ : q∈S) => Nat.zero_le (((1+q).primeFactorsList.map (Nat.clog 2)).sum-Nat.clog 2 q)) h
  have lower := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) p
  omega

/-- If the allowed dyadic weight is exhausted, every admissible binary
exponent a=4l+2 with l≥2 gives a prime divisor of the fixed odd core of
the specific form 2^u(2^l−1)+1. This also applies after moving any
known finite set of simple primes into the fixed factors c and U. -/
theorem tight_core_witness {l c U : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c) (hU : 0<U)
    (prime : ∀ p∈S,p.Prime)
    (flat : (2^(4*l+2)+1)*U*(∏p∈S,(1+p))=2^(4*l+2+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  classical
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  obtain ⟨seedcap,shift⟩ := no_slack hc hU prime flat tight
  have xl : 4 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have start (u : ℕ) : 1 < R u := by
    dsimp [R]; nlinarith only [xl,Nat.one_le_pow u 2 (by decide),Nat.sub_add_cancel (by omega : 1≤2^l)]
  have delta (u : ℕ) : R u + (2^u-1) = 2^(l+u) := by
    have xu := Nat.sub_add_cancel (by omega : 1≤2^l)
    have yu := Nat.sub_add_cancel (Nat.one_le_pow u 2 (by decide))
    have h := congrArg (fun z : ℕ => 2^u*z) xu
    dsimp [R]
    rw [pow_add,Nat.mul_comm (2^l)]
    simp only [Nat.mul_add,Nat.mul_one] at h
    omega
  have pair : R (l+1)*(2^(2*l+1)+2^(l+1)+1)=2^(4*l+2)+1 := by
    have A : 2^(2*l+1) = 2*(2^l)^2 := by rw [pow_succ,pow_mul']; ring
    have B : 2^(4*l+2) = 4*(2^l)^4 := by rw [pow_add,pow_mul']; ring
    dsimp [R]
    rw [A,B,pow_succ 2 l]
    obtain ⟨y,hy⟩ : ∃ y : ℕ, 2^l=y+1 := ⟨2^l-1,by omega⟩
    rw [hy]
    simp only [Nat.add_sub_cancel]
    ring
  have cap : ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1 := by
    let G := 2^(2*l+1)+2^(l+1)+1
    have gt : 2^(2*l+1)<G := by dsimp [G]; omega
    have upper := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show G≠0 by omega)
    have bound : 2*l+2≤(G.primeFactorsList.map (Nat.clog 2)).sum := by
      by_contra! h
      have pw := Nat.pow_le_pow_right (by decide : 0<2) (show (G.primeFactorsList.map (Nat.clog 2)).sum≤2*l+1 by omega)
      omega
    have h := weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show R (l+1)≠0 by have := start (l+1); omega) (show G≠0 by omega)
    change ((R (l+1)*(2^(2*l+1)+2^(l+1)+1)).primeFactorsList.map (Nat.clog 2)).sum = ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum+(G.primeFactorsList.map (Nat.clog 2)).sum at h
    rw [pair] at h
    omega
  have root_pr : (R (l+1)).Prime := by
    apply lower_conjugate_prime (j:=l) (m:=2*l+1) (by omega) rfl _ cap
    have d := delta (l+1)
    rw [show l+(l+1)=2*l+1 by omega] at d
    have := Nat.one_le_pow (l+1) 2 (by decide)
    omega
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z)
      (src : z ∣ (2^(4*l+2)+1)*U*(∏p∈S,(1+p))) : z∣c ∨ z∈S := by
    rw [flat] at src
    rcases pz.dvd_mul.mp src with hd | hd
    · rcases pz.dvd_mul.mp hd with ht | ht
      · have hz := pz.dvd_of_dvd_pow ht
        have := (Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp hz
        exact False.elim ((Nat.not_even_iff_odd.mpr oz) (by rw [this]; decide))
      · exact Or.inl ht
    · obtain ⟨s,hs,dv⟩ := (pz.prime.dvd_finsetProd_iff _).mp hd
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq pz (prime s hs)).mp dv).symm ▸ hs)
  have odd (u : ℕ) (hu : 1≤u) : Odd (R u) := by
    apply Nat.odd_iff.mpr
    have h : 2∣2^u*(2^l-1) := (dvd_pow_self 2 (by omega : u≠0)).mul_right _
    dsimp [R]; omega
  have next (u : ℕ) : 1+R (u+1)=2*R u := by dsimp [R]; rw [pow_succ]; ring
  by_contra missing
  have off (u : ℕ) (hu : 2≤u) (hv : u≤l+1) (pr : (R u).Prime) : ¬R u∣c := by
    intro hd
    exact missing ⟨R u,Nat.mem_primeFactors.mpr ⟨pr,hd,hc.ne'⟩,u,hu,hv,rfl⟩
  have rootS : R (l+1)∈S := by
    apply (entry root_pr (odd _ (by omega)) _).resolve_left (off _ (by omega) (by omega) root_pr)
    rw [←pair]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have chain (u : ℕ) (hu : 1≤u) (hv : u≤l+1) :
      (R u).Prime ∧ (2≤u → R u∈S) := by
    revert hu
    induction hv using Nat.decreasingInduction with
    | of_succ u h ih =>
      intro hu
      have prior := ih (by omega)
      have prS := prior.2 (by omega)
      have wshift := shift _ prS
      rw [next,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by decide) (by have := start u; omega),
          weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) Nat.prime_two] at wshift
      have up : R (u+1) ≤ 2^(l+(u+1)) := by have := delta (u+1); omega
      have cp := Nat.clog_le_of_le_pow up
      have wc : ((R u).primeFactorsList.map (Nat.clog 2)).sum ≤ l+u := by
        change 1+((R u).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (R (u+1)) at wshift
        omega
      have lo := Nat.pow_le_pow_right (by decide : 0<2) (show u≤l by omega)
      have pos := Nat.one_le_pow u 2 (by decide)
      have gap : (2^u-1)^2<R u := by
        unfold R
        have hmul := Nat.mul_le_mul_left (2^u) (Nat.sub_le_sub_right lo 1)
        have hpred := Nat.sub_add_cancel pos
        nlinarith only [hmul,hpred]
      have pcur := prime_near_dyadic (start u) (odd _ hu) (delta u).symm gap wc
      refine ⟨pcur,fun two => (entry pcur (odd _ hu) ?_).resolve_left (off _ two (by omega) pcur)⟩
      apply dvd_mul_of_dvd_right _ _
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) prS)
      rw [next]; exact dvd_mul_left ..
    | self => exact fun _ => ⟨root_pr,fun _ => rootS⟩
  have bad := Erdos1052.GaussianChainObstruction.all_prime_iff.mp (fun u h1 h2 => (chain u h1 h2).1)
  omega

end OMA.TightCore

namespace OMA.TightCore
open Finset
open OMA.GaussianWeight

/-- All exponents a=2 mod 4 belong to a list determined by the fixed core
alone. The list contains at most two entries plus its distinct prime count. -/
theorem finite_exponent_list {a c U : ℕ} (ha : a%4=2) {S : Finset ℕ}
    (hc : 0<c) (hU : 0<U) (prime : ∀ p∈S,p.Prime)
    (flat : (2^a+1)*U*(∏p∈S,(1+p))=2^(a+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) :
    a∈({2,6} : Finset ℕ) ∪ c.primeFactors.image
      (fun p => 4*Nat.log 2 (ordCompl[2] (p-1)+1)+2) := by
  classical
  let l := a/4
  have eq : a=4*l+2 := by dsimp [l]; omega
  by_cases small : l<2
  · apply Finset.mem_union_left
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · obtain ⟨p,hp,u,hu,_,he⟩ := tight_core_witness (l:=l) (by omega) hc hU prime (eq ▸ flat) tight
    have pos : 1 ≤ 2^l := Nat.one_le_pow l 2 (by decide)
    have evenPow : 2 ∣ 2^l := dvd_pow_self 2 (by omega)
    have nd : ¬2 ∣ 2^l-1 := by omega
    have op : ordCompl[2] (p-1)=2^l-1 := by
      rw [he,Nat.add_sub_cancel,Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two nd]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨p,hp,by rw [op,Nat.sub_add_cancel pos,Nat.log_pow (by decide)]; omega⟩

/-- A simple numerical bound on the binary exponent in the same family. -/
theorem binary_exponent_cap {a c U : ℕ} (ha : a%4=2) {S : Finset ℕ}
    (hc : 0<c) (hU : 0<U) (prime : ∀ p∈S,p.Prime)
    (flat : (2^a+1)*U*(∏p∈S,(1+p))=2^(a+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) : a ≤ max 6 (4*Nat.log 2 (c+1)+2) := by
  have h := finite_exponent_list ha hc hU prime flat tight
  rcases Finset.mem_union.mp h with sm | bg
  · apply le_trans _ (le_max_left ..)
    simp only [Finset.mem_insert,Finset.mem_singleton] at sm
    omega
  · obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp bg
    apply le_trans _ (le_max_right ..)
    have hp := Nat.le_of_dvd hc (Nat.dvd_of_mem_primeFactors pm)
    have pos := (Nat.prime_of_mem_primeFactors pm).two_le
    have odd_le := Nat.le_of_dvd (show 0<p-1 by omega) (Nat.ordCompl_dvd (p-1) 2)
    have hlog := Nat.log_mono_right (b:=2) (show ordCompl[2] (p-1)+1 ≤ c+1 by omega)
    omega

/-- Count direct roots with no restriction on order, multiplicative index,
distance to a dyadic endpoint, or the primality of any auxiliary cofactor. -/
theorem uncut_direct_count {a c U : ℕ} (ha : a%4=2) {S : Finset ℕ}
    (hc : 0<c) (hU : 0<U) (prime : ∀ p∈S,p.Prime)
    (flat : (2^a+1)*U*(∏p∈S,(1+p))=2^(a+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) :
    (S.filter (fun q => 2*q-1∈S ∧ 2*q-1∣2^a+1)).card ≤ max 6 (4*Nat.log 2 (c+1)+2) := by
  classical
  let T := S.filter (fun q => 2*q-1∈S ∧ 2*q-1∣2^a+1)
  have inc : Set.MapsTo (fun q : ℕ => 2*q-1) (T : Set ℕ) (2^a+1).primeFactors := by
    intro q h
    obtain ⟨_,hs,hd⟩ := Finset.mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨prime _ hs,hd,by positivity⟩
  have count := Finset.card_le_card_of_injOn (s:=T) (t:=(2^a+1).primeFactors) (fun q : ℕ => 2*q-1) inc
    (fun q h r g e => by
      change 2*q-1=2*r-1 at e
      have := (prime _ (Finset.mem_filter.mp h).1).two_le
      have := (prime _ (Finset.mem_filter.mp g).1).two_le
      omega)
  have primprod := Nat.prod_primeFactors_dvd (2^a+1)
  have source := Nat.le_of_dvd (show 0<2^a+1 by positivity) primprod
  have lower : 2^(2^a+1).primeFactors.card ≤ ∏p∈(2^a+1).primeFactors,p := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' fun p h => (Nat.prime_of_mem_primeFactors h).two_le
  have pos : 2 ≤ 2^a := Nat.le_self_pow (by omega : a≠0) _
  have Nle : (2^a+1).primeFactors.card ≤ a := by
    by_contra! bad
    have lo := Nat.pow_le_pow_right (by decide : 0<2) (show a+1 ≤ (2^a+1).primeFactors.card by omega)
    rw [pow_succ] at lo
    omega
  exact count.trans (Nle.trans (binary_exponent_cap ha hc hU prime flat tight))

end OMA.TightCore
namespace OMA.GaussianWeight
open Erdos1052.AurifeuilleTower
private theorem lower (m : ℕ) : 2*m+1 ≤ ((4^m+1).primeFactorsList.map (Nat.clog 2)).sum := by
  have size := major (4^m+1) (by positivity)
  by_contra! fail
  have cap := Nat.pow_le_pow_right (by decide : 0<2) (show ((4^m+1).primeFactorsList.map (Nat.clog 2)).sum≤2*m by omega)
  rw [pow_mul] at cap
  norm_num at cap
  omega

private theorem weight_step {m k : ℕ} (hm : Odd m) (hk : Odd k) (hm3 : 3 ≤ m) (hk3 : 3≤k) :
    ((4^m+1).primeFactorsList.map (Nat.clog 2)).sum + 2*(m*k-m)+1 ≤ ((4^(m*k)+1).primeFactorsList.map (Nat.clog 2)).sum := by
  obtain ⟨f,g,prod,main,comp⟩ := complementary_layers hm hk hm3 hk3
  have hpow : 0 < (2:ℕ)^(m*k-m) := by positivity
  have f0 : 0<f := by omega
  have g0 : 0<g := by omega
  have hf : m*k-m < (f.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have cap := Nat.pow_le_pow_right (by decide : 0<2) h
    have bound := major f f0.ne'
    omega
  have hg : m*k-m ≤ (g.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (show (g.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ m*k-m by omega)
    rw [pow_succ] at cap
    have bound := major g g0.ne'
    omega
  rw [prod,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by positivity) g0.ne',weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by positivity) f0.ne']
  omega

private theorem weight_list (L : List ℕ) (hL : ∀ p∈L, Odd p ∧ 3≤p) :
    Odd L.prod ∧ 3^L.length ≤ L.prod ∧ 2*L.prod+L.length ≤ ((4^L.prod+1).primeFactorsList.map (Nat.clog 2)).sum := by
  induction L with
  | nil => exact ⟨by decide,by decide,by decide +kernel⟩
  | cons k L ih =>
    obtain ⟨hk,h3⟩ := hL k List.mem_cons_self
    obtain ⟨hm,sz,prev⟩ := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    refine ⟨by simpa using hk.mul hm,?_,?_⟩
    · simpa [pow_succ,Nat.mul_comm] using Nat.mul_le_mul h3 sz
    · by_cases high : 3≤L.prod
      · have next := weight_step hm hk high h3
        have le : L.prod ≤ L.prod*k := Nat.le_mul_of_pos_right _ (by omega)
        simp only [List.prod_cons,List.length_cons,Nat.mul_comm k L.prod]
        omega
      · have small : L.length=0 := by
          by_contra! pos
          have h := (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤L.length)).trans sz
          norm_num at h
          omega
        simpa [small] using lower (k*L.prod)

/-- Every odd prime of the index after the first gives a rounding excess,
including repeated primes. -/
theorem seed_lower {m : ℕ} (hm : Odd m) :
    2*m + m.primeFactorsList.length ≤ ((4^m+1).primeFactorsList.map (Nat.clog 2)).sum := by
  have good : ∀ p∈m.primeFactorsList, Odd p ∧ 3≤p := by
    intro p h
    have odd := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList h)
    have two := (Nat.prime_of_mem_primeFactorsList h).two_le
    exact ⟨odd,by have := Nat.odd_iff.mp odd; omega⟩
  simpa only [Nat.prod_primeFactorsList hm.pos.ne'] using (weight_list m.primeFactorsList good).2.2

end OMA.GaussianWeight

/- A prime divisor of an odd binary index inherits a tight weight cap whenever
the prime multiplicities use the whole core surplus. The smaller seed is
reached by successive coherent Gaussian quotient pairs. -/
namespace OMA.SaturatedIndex
open Finset
open OMA.GaussianWeight

private theorem ratio_step {r k : ℕ} (ro : Odd r) (ko : Odd k) (r3 : 3≤r) (k3 : 3≤k) :
    ∃ C : ℕ, 4^(r*k)+1=(4^r+1)*C ∧ 2*(r*k-r)+1 ≤ (C.primeFactorsList.map (Nat.clog 2)).sum := by
  obtain ⟨f,g,prod,main,comp⟩ := Erdos1052.AurifeuilleTower.complementary_layers ro ko r3 k3
  have pos : 0 < (2:ℕ)^(r*k-r) := by positivity
  have fp : 0<f := by omega
  have gp : 0<g := by omega
  have wf := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) fp.ne'
  have wg := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) gp.ne'
  have lf : r*k-r < (f.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have cap := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have lg : r*k-r ≤ (g.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (show (g.primeFactorsList.map (Nat.clog 2)).sum+1≤r*k-r by omega)
    rw [pow_succ] at cap
    omega
  refine ⟨f*g,by rw [prod]; ring,?_⟩
  rw [weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) fp.ne' gp.ne']
  omega

private theorem ratio_list {r : ℕ} (ro : Odd r) (r3 : 3≤r) (L : List ℕ)
    (hL : ∀k∈L, Odd k ∧ 3≤k) :
    Odd (r*L.prod) ∧ r ≤ r*L.prod ∧ ∃ C : ℕ,
       4^(r*L.prod)+1=(4^r+1)*C ∧ 2*(r*L.prod-r)+L.length ≤ (C.primeFactorsList.map (Nat.clog 2)).sum := by
  induction L with
  | nil => exact ⟨by simpa,by simp,1,by simp,by simp⟩
  | cons k L ih =>
    obtain ⟨ko,k3⟩ := hL k List.mem_cons_self
    obtain ⟨od,le,C,prod,cost⟩ := ih fun q h => hL q (List.mem_cons_of_mem _ h)
    obtain ⟨Q,step,gain⟩ := ratio_step od ko (by omega) k3
    have cp : C≠0 := fun h => by rw [h,mul_zero] at prod; exact Nat.noConfusion prod
    have qp : Q≠0 := fun h => by rw [h,mul_zero] at step; exact Nat.noConfusion step
    have rel : r*(k*L.prod)=(r*L.prod)*k := by ring
    simp only [List.prod_cons,List.length_cons,rel]
    have inc := Nat.le_mul_of_pos_right (r*L.prod) (show 0<k by omega)
    refine ⟨od.mul ko,le.trans inc,C*Q,by rw [step,prod]; ring,?_⟩
    rw [weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) cp qp]
    omega

/-- Removing the first occurrence of a prime gives a precise, additive
rounding gain for the entire complementary seed quotient. -/
theorem divisor_ratio {m r : ℕ} (hm : Odd m) (pr : r.Prime) (div : r∣m) :
    ∃ C : ℕ, 4^m+1=(4^r+1)*C ∧
      2*(m-r)+m.primeFactorsList.length ≤ (C.primeFactorsList.map (Nat.clog 2)).sum+1 := by
  have ro := hm.of_dvd_nat div
  have r3 : 3≤r := by have := pr.two_le; have := Nat.odd_iff.mp ro; omega
  obtain ⟨k,fac⟩ := div
  have ko := hm.of_dvd_nat (show k∣m from ⟨r,by simpa [Nat.mul_comm] using fac⟩)
  have ls : ∀p∈k.primeFactorsList, Odd p ∧ 3≤p := by
    intro p h
    have op := ko.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList h)
    have p2 := (Nat.prime_of_mem_primeFactorsList h).two_le
    exact ⟨op,by have := Nat.odd_iff.mp op; omega⟩
  obtain ⟨_,_,C,prod,gain⟩ := ratio_list ro r3 _ ls
  rw [Nat.prod_primeFactorsList ko.pos.ne',←fac] at prod gain
  have count := (Nat.perm_primeFactorsList_mul pr.ne_zero ko.pos.ne').length_eq
  simp only [←fac,Nat.primeFactorsList_prime pr,List.length_append,List.length_singleton] at count
  exact ⟨C,prod,by omega⟩

/-- Under saturation every odd prime divisor inherits the minimal additive
weight on its local seed, and every simple-prime shift has zero excess. -/
theorem saturated_local {m c U r : ℕ} (hm : Odd m) (hc : 0<c) (hU : 0<U) {S : Finset ℕ}
    (pr : ∀p∈S,p.Prime)
    (flat : (4^m+1)*U*(∏p∈S,(1+p))=2^(2*m+1)*c*(∏p∈S,p))
    (sat : (c.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ (U.primeFactorsList.map (Nat.clog 2)).sum+m.primeFactorsList.length) (rr : r.Prime) (dr : r∣m) :
    ((4^r+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*r+1 ∧ ∀ p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p := by
  obtain ⟨C,quot,cost⟩ := divisor_ratio hm rr dr
  have cp : C≠0 := fun h => by rw [h,mul_zero] at quot; exact Nat.noConfusion quot
  have h4 (j : ℕ) : (2:ℕ)^(2*j)=4^j := by rw [pow_mul]; rfl
  have wf := weight_balance (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) hc.ne' hU.ne' pr (a:=2*m)
    (by simpa only [h4] using flat)
  rw [h4,quot,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by positivity) cp] at wf
  have diff : (∑p∈S,(((1+p).primeFactorsList.map (Nat.clog 2)).sum-Nat.clog 2 p))+(∑p∈S,Nat.clog 2 p)=∑p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Nat.sub_add_cancel (shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) p)
  have cap : 2*r+1 ≤ ((4^r+1).primeFactorsList.map (Nat.clog 2)).sum := by
    have major := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show 4^r+1≠0 by positivity)
    by_contra! h
    have near := Nat.pow_le_pow_right (by decide : 0<2) (show ((4^r+1).primeFactorsList.map (Nat.clog 2)).sum≤2*r by omega)
    rw [h4] at near
    omega
  have le := Nat.le_of_dvd hm.pos dr
  refine ⟨by omega,?_⟩
  intro p hp
  have sum := Finset.single_le_sum (fun q (_ : q∈S) => Nat.zero_le (((1+q).primeFactorsList.map (Nat.clog 2)).sum-Nat.clog 2 q)) hp
  have inc := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) p
  omega

/-- After rescaling the remaining quotient to the fixed factors, the local
prime-chain witness is an odd prime and therefore divides the original core. -/
theorem saturated_prime_bound {m c U r : ℕ} (hm : Odd m) (hc : 0<c) (hU : 0<U) {S : Finset ℕ}
    (pr : ∀p∈S,p.Prime)
    (flat : (4^m+1)*U*(∏p∈S,(1+p))=2^(2*m+1)*c*(∏p∈S,p))
    (sat : (c.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ (U.primeFactorsList.map (Nat.clog 2)).sum+m.primeFactorsList.length) (rr : r.Prime) (dr : r∣m) :
    r ≤ 2*c+3 := by
  have ro := hm.of_dvd_nat dr
  rcases ro with ⟨l,rl⟩
  have rform : r=2*l+1 := by omega
  by_cases hl : 2≤l
  · obtain ⟨C,quot,cost⟩ := divisor_ratio hm rr dr
    have cp : C≠0 := fun h => by rw [h,mul_zero] at quot; exact Nat.noConfusion quot
    let e := 2*(m-r)
    let c' := 2^e*c
    let U' := C*U
    have cP : 0<c' := Nat.mul_pos (by positivity) hc
    have uP : 0<U' := Nat.mul_pos (Nat.pos_of_ne_zero cp) hU
    have rem := Nat.le_of_dvd hm.pos dr
    have conv : 2^(4*l+2)=4^r := by rw [show 4*l+2=2*r by omega,pow_mul]; rfl
    have flat' : (2^(4*l+2)+1)*U'*(∏p∈S,(1+p))=2^(4*l+2+1)*c'*(∏p∈S,p) := by
      change (2^(4*l+2)+1)*(C*U)*(∏p∈S,(1+p))=2^(4*l+2+1)*(2^e*c)*(∏p∈S,p)
      rw [conv,←Nat.mul_assoc,←quot,flat,←Nat.mul_assoc _ _ c,←pow_add]
      congr 3
      dsimp [e]; omega
    have tight : (c'.primeFactorsList.map (Nat.clog 2)).sum ≤ (U'.primeFactorsList.map (Nat.clog 2)).sum := by
      dsimp [c',U']
      rw [weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by positivity) hc.ne',weight_two_pow (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl),
        weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) cp hU.ne']
      dsimp [e]
      omega
    obtain ⟨q,hq,u,hu,_,eq⟩ := OMA.TightCore.tight_core_witness hl cP uP pr flat' tight
    have qp := Nat.prime_of_mem_primeFactors hq
    have qdvd := Nat.dvd_of_mem_primeFactors hq
    have exp : 2≤(2:ℕ)^u := Nat.le_self_pow (by omega) _
    have hlpow : l < (2:ℕ)^l := Nat.lt_two_pow_self
    have qbig : l<q := by
      rw [eq]
      nlinarith only [Nat.mul_le_mul_right (2^l-1) exp,hlpow,Nat.sub_add_cancel (Nat.one_le_pow l 2 (by decide)),hl]
    have qc : q∣c := (qp.dvd_mul.mp qdvd).resolve_left (fun h =>
      (show q≠2 by omega) ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h)))
    have := Nat.le_of_dvd hc qc
    omega
  · omega

/-- Saturation bounds the entire index, including all repeated or distinct
odd primes, purely in terms of the original odd core and the allowed surplus. -/
theorem saturated_index_bound {m c U : ℕ} (hm : Odd m) (hc : 0<c) (hU : 0<U) {S : Finset ℕ}
    (pr : ∀p∈S,p.Prime)
    (flat : (4^m+1)*U*(∏p∈S,(1+p))=2^(2*m+1)*c*(∏p∈S,p))
    (sat : (c.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ (U.primeFactorsList.map (Nat.clog 2)).sum+m.primeFactorsList.length) : m ≤ (2*c+3)^m.primeFactorsList.length := by
  have good : ∀ q∈m.primeFactorsList,q≤2*c+3 := fun q h => saturated_prime_bound hm hc hU pr flat sat
    (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h)
  have list (L : List ℕ) (bounds : ∀q∈L,q≤2*c+3) : L.prod ≤ (2*c+3)^L.length := by
    induction L with
    | nil => simp
    | cons k L ih =>
      simp only [List.prod_cons,List.length_cons,pow_succ']
      exact Nat.mul_le_mul (bounds k List.mem_cons_self) (ih (fun q h => bounds q (List.mem_cons_of_mem _ h)))
  simpa [Nat.prod_primeFactorsList hm.pos.ne'] using list m.primeFactorsList good

/-- A prime square can supply at most one spare bit. This bound does not
require a factorization of its odd-core divisor sum. -/
theorem square_surplus {p : ℕ} (hp : p.Prime) : ((p^2).primeFactorsList.map (Nat.clog 2)).sum ≤ ((1+p^2).primeFactorsList.map (Nat.clog 2)).sum+1 := by
  let k := Nat.clog 2 p
  have pos : 0<k := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using hp.one_lt)
  have lo : 2^(k-1)<p := Nat.pow_pred_clog_lt_self (by decide) hp.one_lt
  have square : 2^((k-1)*2) < p^2 := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left lo (by decide)
  have wc : ((p^2).primeFactorsList.map (Nat.clog 2)).sum=2*k := by
    rw [pow_two,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) hp.ne_zero hp.ne_zero,weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) hp]
    dsimp [k]; omega
  have major := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show 1+p^2≠0 by positivity)
  by_contra! bad
  have le : ((1+p^2).primeFactorsList.map (Nat.clog 2)).sum≤(k-1)*2 := by omega
  have cap := Nat.pow_le_pow_right (by decide : 0<2) le
  omega

/-- For any fixed prime-square core and `a=2m`, only prime indices can be
unbounded. Every composite odd index obeys the displayed explicit bound. -/
theorem square_core_index {m p : ℕ} (hm : Odd m) (hp : p.Prime) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime)
    (flat : (4^m+1)*(1+p^2)*(∏q∈S,(1+q))=2^(2*m+1)*p^2*(∏q∈S,q)) :
    m.Prime ∨ m ≤ (2*p^2+3)^2 := by
  have bound := square_surplus hp
  have pos : 0<p^2 := pow_pos hp.pos _
  have Upos : 0<1+p^2 := by positivity
  have h4 : (2:ℕ)^(2*m)=4^m := by rw [pow_mul]; rfl
  have w := weight_balance (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pos.ne' Upos.ne' pr (a:=2*m)
    (by simpa only [h4] using flat)
  rw [h4] at w
  have inc := Finset.sum_le_sum (s:=S) fun q (_ : q∈S) => shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) q
  have low := seed_lower hm
  have cap : m.primeFactorsList.length ≤ 2 := by omega
  by_cases one : m=1
  · right; subst m; exact Nat.one_le_pow _ _ (by omega)
  by_cases prime : m.Prime
  · exact Or.inl prime
  right
  have many : 2 ≤ m.primeFactorsList.length := by
    have prod := Nat.prod_primeFactorsList hm.pos.ne'
    cases h : m.primeFactorsList with
    | nil => simp [h] at prod; omega
    | cons r L =>
      cases L with
      | nil =>
        simp [h] at prod
        have rr : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
        exact (prime (prod ▸ rr)).elim
      | cons q L => simp
  exact (saturated_index_bound hm pos Upos pr flat (by omega)).trans
    (Nat.pow_le_pow_right (by omega) cap)

end OMA.SaturatedIndex
namespace OMA.SaturatedIndex
open Finset OMA.GaussianWeight

/-- An arbitrary normalized balance bounds the multiplicity in its odd index. -/
theorem index_budget {m c U : ℕ} (hm : Odd m) (hc : 0<c) (hU : 0<U) {S : Finset ℕ}
    (pr : ∀p∈S,p.Prime)
    (flat : (4^m+1)*U*(∏p∈S,(1+p))=2^(2*m+1)*c*(∏p∈S,p)) :
    m.primeFactorsList.length ≤ (c.primeFactorsList.map (Nat.clog 2)).sum+1 := by
  by_cases one : m=1
  · simp [one]
  obtain ⟨r,rr,dr⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨C,quotient,gain⟩ := divisor_ratio hm rr dr
  have nz : C≠0 := fun h => by rw [h,mul_zero] at quotient; exact Nat.noConfusion quotient
  have pow4 (j : ℕ) : (2:ℕ)^(2*j)=4^j := by rw [pow_mul]; rfl
  have wf := weight_balance (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) hc.ne' hU.ne' pr (a:=2*m)
    (by simpa only [pow4] using flat)
  rw [pow4,quotient,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by positivity) nz] at wf
  have shift := Finset.sum_le_sum (s:=S) (fun p _ => shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) p)
  have ws := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show 4^r+1≠0 by positivity)
  have low : 2*r < ((4^r+1).primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have exp := Nat.pow_le_pow_right (by decide : 0<2) h
    rw [pow4] at exp
    omega
  have le := Nat.le_of_dvd hm.pos dr
  omega

end OMA.SaturatedIndex

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1
open scoped BigOperators Classical
open OMA.GaussianWeight

/-- Count successors supplied by neither fixed nor binary seed factors. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      let P := E.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 1 ∧
        s % 3 = 1 ∧ s % 5 = 1 ∧ s % 8 = 5)
      let U := ∏p∈c.primeFactors,(1+p^c.factorization p)
      (P.filter (fun q => ¬(2*q-1)∣U ∧ ¬(2*q-1)∣2^a+1)).card ≤ K

/-- Count the direct binary successors only in the remaining range of index multiplicities. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      let P := E.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 1 ∧
        s % 3 = 1 ∧ s % 5 = 1 ∧ s % 8 = 5)
      let U := ∏p∈c.primeFactors,(1+p^c.factorization p)
      a%4=2 → (a/2).primeFactorsList.length + (U.primeFactorsList.map (Nat.clog 2)).sum ≤ (c.primeFactorsList.map (Nat.clog 2)).sum →
      (P.filter (fun q => (2*q-1)∣2^a+1)).card ≤ K


/-- A prime divisor of `2 ^ a + 1` that is five modulo eight forces `a` to
be twice an odd integer. -/
theorem seed_five_mod_eight {a t : ℕ} (ht : t.Prime) (h8 : t % 8 = 5)
    (hd : t ∣ 2 ^ a + 1) : a % 4 = 2 := by
  let _ : Fact t.Prime := ⟨ht⟩
  let _ : Fact (2 < t) := ⟨by omega⟩
  have hs : (2 : ZMod t) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ t).2 hd
  have haEven : a % 2 = 0 := by
    by_contra h
    have hsquare : IsSquare (-2 : ZMod t) := by
      refine ⟨2 ^ ((a + 1) / 2), ?_⟩
      rw [← pow_add, show (a + 1) / 2 + (a + 1) / 2 = a + 1 by omega, pow_succ, hs]
      simp
    have := (ZMod.exists_sq_eq_neg_two_iff (p := t) (by omega)).mp hsquare
    omega
  by_contra h
  have ha4 : 4 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := ha4
  have htwo : (2 : ZMod t) ≠ 0 := by
    intro hz
    have hd2 := (ZMod.natCast_eq_zero_iff 2 t).1 (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have ho : Odd ((t - 1) / 4) := Nat.odd_iff.mpr (by omega)
  have hswap : a * ((t - 1) / 4) = (t - 1) * k := by
    rw [hk, Nat.mul_right_comm, show 4 * ((t - 1) / 4) = t - 1 by omega]
  have hpow := congrArg (fun z : ZMod t => z ^ ((t - 1) / 4)) hs
  change ((2 : ZMod t) ^ a) ^ ((t - 1) / 4) = (-1) ^ ((t - 1) / 4) at hpow
  rw [← pow_mul, hswap, pow_mul, ZMod.pow_card_sub_one_eq_one htwo, one_pow, ho.neg_one_pow] at hpow
  exact ZMod.neg_one_ne_one hpow.symm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro plain rest c hc powerful
  obtain ⟨N,hn⟩ := plain c hc powerful
  obtain ⟨B,hb⟩ := rest c hc powerful
  let U := ∏p∈c.primeFactors,(1+p^c.factorization p)
  let K := (2*c+3) ^ ((c.primeFactorsList.map (Nat.clog 2)).sum+1)
  refine ⟨U.primeFactors.card+N+B+2*K,?_⟩
  intro a S b u ha hcard hsub pr bal
  let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  let P := E.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 1 ∧
        s % 3 = 1 ∧ s % 5 = 1 ∧ s % 8 = 5)
  let core := P.filter (fun q => 2*q-1∣U)
  let exterior := P.filter (fun q => ¬(2*q-1)∣U ∧ ¬(2*q-1)∣2^a+1)
  let seed := P.filter (fun q => 2*q-1∣2^a+1)
  have info (q : ℕ) (h : q∈P) : 2*q-1 ∈ S ∧ (2*q-1)%8=5 := by
    obtain ⟨_,s,hs,eq,_,_,_,_,h8⟩ := Finset.mem_filter.mp h
    have e : 2*q-1 = s := by omega
    exact e ▸ ⟨hs,h8⟩
  have Upos : 0<U := Finset.prod_pos (fun _ _ => by omega)
  have fixed : core.card ≤ U.primeFactors.card := by
    apply Finset.card_le_card_of_injOn (fun q => 2*q-1)
    · intro q h
      obtain ⟨hq,hd⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨(pr _ (info q hq).1).1,hd,Upos.ne'⟩
    · intro x _ y _ eq
      dsimp at eq
      omega
  have off : exterior.card ≤ N := hn a S ha hcard hsub pr bal
  have var : seed.card ≤ B+2*K := by
    by_cases ne : seed.Nonempty
    · obtain ⟨q,hq⟩ := ne
      obtain ⟨hqP,hdiv⟩ := Finset.mem_filter.mp hq
      have h4 := seed_five_mod_eight (pr _ (info q hqP).1).1 (info q hqP).2 hdiv
      by_cases under : (a/2).primeFactorsList.length + (U.primeFactorsList.map (Nat.clog 2)).sum ≤ (c.primeFactorsList.map (Nat.clog 2)).sum
      · exact (hb a S ha hcard hsub pr bal h4 under).trans (by omega)
      let m := a/2
      have me : 2*m=a := by dsimp [m]; omega
      have om : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
      have flat : (4^m+1)*U*(∏p∈S,(1+p))=2^(2*m+1)*c*(∏p∈S,p) := by
        have eq := bal
        change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p)) =
          2*(2^a*c)*(∏p∈S,p) at eq
        rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.sigma_power_two_times (by omega) hc] at eq
        rw [show 4^m=2^a by rw [←me,pow_mul]; rfl,me,pow_succ]
        convert eq using 1; ring
      have bound := OMA.SaturatedIndex.saturated_index_bound om hc.pos Upos (fun p h => (pr p h).1) flat
        (by change (c.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ (U.primeFactorsList.map (Nat.clog 2)).sum+(a/2).primeFactorsList.length; omega)
      have len := OMA.SaturatedIndex.index_budget om hc.pos Upos (fun p h => (pr p h).1) flat
      have exp : a ≤ 2*K := by
        change m.primeFactorsList.length ≤ (c.primeFactorsList.map (Nat.clog 2)).sum+1 at len
        have pp := Nat.pow_le_pow_right (by omega : 0<2*c+3) len
        change m ≤ (2*c+3)^m.primeFactorsList.length at bound
        dsimp only [K]
        omega
      have inc : Set.MapsTo (fun q : ℕ => 2*q-1) (seed : Set ℕ) (2^a+1).primeFactors := by
        intro q h
        obtain ⟨hp,hd⟩ := Finset.mem_filter.mp h
        exact Nat.mem_primeFactors.mpr ⟨(pr _ (info q hp).1).1,hd,by positivity⟩
      have count := Finset.card_le_card_of_injOn (s:=seed) (t:=(2^a+1).primeFactors) (fun q : ℕ => 2*q-1) inc
        (fun x _ y _ e => by dsimp at e; omega)
      have major := Nat.le_of_dvd (show 0<2^a+1 by positivity) (Nat.prod_primeFactors_dvd (2^a+1))
      have lower : 2^(2^a+1).primeFactors.card ≤ ∏p∈(2^a+1).primeFactors,p := by
        rw [←Finset.prod_const]
        exact Finset.prod_le_prod' fun p h => (Nat.prime_of_mem_primeFactors h).two_le
      have size : (2^a+1).primeFactors.card ≤ a := by
        by_contra! high
        have x := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤(2^a+1).primeFactors.card by omega)
        rw [pow_succ] at x
        have := Nat.le_self_pow (by omega : a≠0) 2
        omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]; simp
  have cover : P ⊆ (core ∪ exterior) ∪ seed := by
    intro q h
    by_cases hd : 2*q-1∣2^a+1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hd⟩)
    apply Finset.mem_union_left
    by_cases fixed : 2*q-1∣U
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,fixed⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,fixed,hd⟩)
  have := Finset.card_union_le core exterior
  have := Finset.card_union_le (core ∪ exterior) seed
  have := Finset.card_le_card cover
  change P.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1
