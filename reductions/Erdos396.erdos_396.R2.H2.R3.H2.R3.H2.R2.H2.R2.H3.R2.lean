import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2
import Mathlib

/-!
# Prime factors in consecutive square-root-smooth windows

The first estimate asks for many windows with no prime factor above the square-root threshold.
The second asks how many of those windows survive a finite carry test on the intermediate
prime factors. For primes up to X, the proof below bounds the discarded fraction of the
progression by 12(k+1)(2/3)^(s-1), independently of M, on intervals of length at least X^(2s).
It adapts the Kummer word estimates of @Krgrocon (#216184 and #216705) and the affine
parameter sieve from #221940 to the progression in @dogaozden's reduction #61843.
-/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R2
open Finset

/-- Positive upper density of square-root-smooth windows on fixed progressions. -/
def H1 : Prop :=
  let S (k M T : ℕ) := (range T).filter (fun t =>
    ∀ i ∈ range (k+1), ∀ p ∈ (M*(t+1)-1-i).primeFactors, p^2 ≤ 2*(M*(t+1)-1-i))
  ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, k+1 < M →
    ∀ s ≥ 2, ∀ L : ℕ, ∃ X ≥ L, δ*(X^(2*s):ℕ) ≤ ((S k M (X^(2*s))).card:ℝ)

/-- A positive share of the smooth windows passes the finite intermediate-prime tests. -/
def H2 : Prop :=
  let S (k M T : ℕ) := (range T).filter (fun t =>
    ∀ i ∈ range (k+1), ∀ p ∈ (M*(t+1)-1-i).primeFactors, p^2 ≤ 2*(M*(t+1)-1-i))
  let R (k M X s : ℕ) := (S k M (X^(2*s))).filter (fun t =>
    ∀ i ∈ range (k+1), ∀ p ∈ (M*(t+1)-1-i).primeFactors, X < p → p^2 ≤ M*(t+1)-1-i →
      ∃ j ∈ Icc 1 (2*s), p^j ≤ 2*(((M*(t+1)-1-i)/p)%p^j))
  ∀ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ U : ℕ, ∃ s ≥ U, ∀ M : ℕ, k+1 < M →
    ∃ L : ℕ, ∀ X ≥ L, η*((S k M (X^(2*s))).card:ℝ) ≤ ((R k M X s).card:ℝ)

section

namespace Erdos396SmallPrimes

private def pack (p : ℕ) (z : ℕ × ℕ) : ℕ := z.2 + p * z.1

private def appendDigits (p : ℕ) (s : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (s.product (Finset.range m)).image (pack p)

private theorem mem_appendDigits {p m n : ℕ} {s : Finset ℕ} (hp : 0 < p) (hm : m ≤ p) :
    n ∈ appendDigits p s m ↔ n / p ∈ s ∧ n % p < m := by
  constructor
  · intro h
    obtain ⟨⟨q, d⟩, hin, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hq, hd⟩ := Finset.mem_product.mp hin
    have hdm : d < m := Finset.mem_range.mp hd
    have hdp := lt_of_lt_of_le hdm hm
    simpa [pack, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hdp,
      Nat.mod_eq_of_lt hdp] using And.intro hq hdm
  · rintro ⟨hq, hd⟩
    exact Finset.mem_image.mpr ⟨(n / p, n % p), Finset.mem_product.mpr
      ⟨hq, Finset.mem_range.mpr hd⟩, Nat.mod_add_div n p⟩

private theorem card_appendDigits (p m : ℕ) (s : Finset ℕ) (hp : 0 < p) (hm : m ≤ p) :
    (appendDigits p s m).card = s.card * m := by
  unfold appendDigits
  rw [Finset.card_image_of_injOn]
  · exact (Finset.card_product s (Finset.range m)).trans (by rw [Finset.card_range])
  intro ⟨q,d⟩ hx ⟨t,e⟩ hy h
  have hd := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_product.mp hx).2) hm
  have he := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_product.mp hy).2) hm
  have hq := congrArg (· / p) h
  have hr := congrArg (· % p) h
  apply Prod.ext
  · simpa [pack, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt he] using hq
  · simpa [pack, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt he] using hr

private def words (p m : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j+1 => appendDigits p (words p m j) m

private def digitsBelow (p m : ℕ) : ℕ → ℕ → Prop
  | 0, n => n = 0
  | j+1, n => digitsBelow p m j (n / p) ∧ n % p < m

private theorem mem_words {p m : ℕ} (hp : 0 < p) (hm : m ≤ p) (j n : ℕ) :
    n ∈ words p m j ↔ digitsBelow p m j n := by
  induction j generalizing n with
  | zero => simp [words, digitsBelow]
  | succ j ih => rw [words, digitsBelow, mem_appendDigits hp hm, ih]

private theorem card_words {p m : ℕ} (hp : 0 < p) (hm : m ≤ p) (j : ℕ) :
    (words p m j).card = m ^ j := by
  induction j with
  | zero => simp [words]
  | succ j ih => rw [words, card_appendDigits _ _ _ hp hm, ih, pow_succ]

private theorem count_shifted_no_carry_words {p L : ℕ} (hp : 0 < p) (hL : L ≤ p) (j : ℕ) :
    (appendDigits p (words p ((p+1)/2) j) L).card = L * ((p+1)/2)^j := by
  have hm : (p+1)/2 ≤ p := by omega
  rw [card_appendDigits _ _ _ hp hL, card_words hp hm, Nat.mul_comm]


end Erdos396SmallPrimes

namespace Erdos396SmallPrimes

private theorem no_carry_mod {p n : ℕ} (hp : p.Prime)
    (hzero : (Nat.choose (n+n) n).factorization p = 0) (i : ℕ) :
    n % p^(i+1) + n % p^(i+1) < p^(i+1) := by
  let b := max (Nat.log p (n+n)) (i+1) + 1
  have hb : Nat.log p (n+n) < b := Nat.lt_succ_of_le (le_max_left _ _)
  have hi : i+1 < b := Nat.lt_succ_of_le (le_max_right _ _)
  simp only [Nat.factorization_choose' hp hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_Ico, not_le, and_imp] at hzero
  exact hzero (by omega) hi

private theorem digit_lt_half {p n : ℕ} (hp : p.Prime)
    (hz : (Nat.choose (n+n) n).factorization p = 0) (i : ℕ) :
    n / p^i % p < (p+1)/2 := by
  have hn := no_carry_mod hp hz i
  rw [pow_succ, Nat.mod_mul] at hn
  by_contra! h
  have hdouble : p ≤ n / p^i % p + n / p^i % p := by omega
  have bound := Nat.mul_le_mul_left (p^i) hdouble
  rw [Nat.mul_add] at bound
  have low : p^i * (n / p^i % p) ≤ n % p^i + p^i * (n / p^i % p) := Nat.le_add_left _ _
  exact (Nat.not_lt_of_ge (bound.trans (Nat.add_le_add low low))) hn

private theorem residue_mem_words {p m : ℕ} (hp : 0 < p) (hm : m ≤ p) (n j : ℕ)
    (h : ∀ i < j, n / p^i % p < m) : n % p^j ∈ words p m j := by
  induction j generalizing n with
  | zero => simp [words, Nat.mod_one]
  | succ j ih =>
    rw [words, mem_appendDigits hp hm, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p (p^j))]
    constructor
    · apply ih
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h (i+1) (Nat.succ_lt_succ hi)
    · simpa using h 0 (Nat.zero_lt_succ j)

private theorem kummer_residue_mem {p L n : ℕ} (hp : p.Prime) (hL : L ≤ p)
    (hres : n % p < L) (hz : (Nat.choose (n+n) n).factorization p = 0) (j : ℕ) :
    n % p^(j+1) ∈ appendDigits p (words p ((p+1)/2) j) L := by
  rw [mem_appendDigits hp.pos hL, pow_succ', Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p (p^j))]
  refine ⟨residue_mem_words hp.pos (by omega) _ _ ?_, hres⟩
  intro i _
  rw [Nat.div_div_eq_div_mul, ← pow_succ']
  exact digit_lt_half hp hz (i+1)


end Erdos396SmallPrimes
namespace Erdos396SmallPrimes
private theorem product_residue {p L n : ℕ} (hp : p.Prime) (hL : L ≤ p) (hn : L ≤ n)
    (hdiv : p ∣ n.descFactorial L) : n % p < L := by
  rw [Nat.descFactorial_eq_prod_range] at hdiv
  obtain ⟨i, hi, hiDiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  have hiL := Finset.mem_range.mp hi
  have hip : i < p := lt_of_lt_of_le hiL hL
  have hin : i ≤ n := by omega
  obtain ⟨t, ht⟩ := hiDiv
  have decomp : n = i + p*t := by omega
  rw [decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  exact hiL

end Erdos396SmallPrimes

namespace Binom396
open Finset Nat

/-- Two different primes larger than Q cannot both divide a positive integer at most Q². -/
private theorem reciprocal_shell {Q : ℕ} (hQ : 0 < Q) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ Q < p ∧ p ≤ Q^2) : (∑ p ∈ S, (1:ℝ)/p) ≤ 2 := by
  classical
  let X := Q^2
  let A := S.sigma (fun p => range (X/p))
  let f (x : (p : ℕ) × ℕ) := x.1*(x.2+1)-1
  have facts {x : (p : ℕ) × ℕ} (hx : x ∈ A) :
      x.1.Prime ∧ Q < x.1 ∧ x.1*(x.2+1) ≤ X ∧ x.2+1 ≤ Q := by
    obtain ⟨hp, hi⟩ := mem_sigma.mp hx
    obtain ⟨prime,gt,le⟩ := hs _ hp
    have mul : (x.2+1)*x.1 ≤ X := (Nat.le_div_iff_mul_le prime.pos).mp (mem_range.mp hi)
    have small : x.2+1 ≤ Q := by
      by_contra! big
      dsimp [X] at mul
      nlinarith [Nat.mul_le_mul (show Q+1 ≤ x.2+1 by omega) (show Q+1 ≤ x.1 by omega)]
    exact ⟨prime,gt,Nat.mul_comm _ _ ▸ mul,small⟩
  have maps : Set.MapsTo f A (range X) := by
    intro x hx
    obtain ⟨pr,_,le,_⟩ := facts hx
    have pos : 0 < x.1*(x.2+1) := Nat.mul_pos pr.pos (Nat.zero_lt_succ x.2)
    apply mem_range.mpr
    change x.1*(x.2+1)-1 < X
    omega
  have inj : Set.InjOn f (A : Set ((p : ℕ) × ℕ)) := by
    intro x hx y hy eq
    obtain ⟨px,gx,_,sx⟩ := facts hx
    obtain ⟨py,gy,_,sy⟩ := facts hy
    have xp := Nat.mul_pos px.pos (Nat.zero_lt_succ x.2)
    have yp := Nat.mul_pos py.pos (Nat.zero_lt_succ y.2)
    have same : x.1*(x.2+1) = y.1*(y.2+1) := by
      change x.1*(x.2+1)-1=y.1*(y.2+1)-1 at eq
      change 0 < x.1*(x.2+1) at xp
      change 0 < y.1*(y.2+1) at yp
      omega
    have dy : x.1 ∣ y.1*(y.2+1) := same ▸ dvd_mul_right _ _
    have eqp : x.1 = y.1 := by
      rcases px.dvd_mul.mp dy with d | d
      · exact (Nat.prime_dvd_prime_iff_eq px py).mp d
      · have := Nat.le_of_dvd (Nat.zero_lt_succ _) d; omega
    have eqi : x.2=y.2 := by
      rw [eqp] at same
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left py.pos same)
    exact Sigma.ext eqp (heq_of_eq eqi)
  have cnt : ∑ p ∈ S, X/p ≤ X := by
    simpa [A] using (Finset.card_le_card_of_injOn _ maps inj)
  have each (p) (hp : p ∈ S) : (X:ℝ)*(1/(p:ℝ)) ≤ 2*((X/p:ℕ):ℝ) := by
    obtain ⟨pr,_,le⟩ := hs p hp
    have v : 0 < X/p := Nat.div_pos le pr.pos
    have rem := Nat.mod_lt X pr.pos
    have eu := Nat.mod_add_div X p
    have enough := Nat.le_mul_of_pos_right p v
    have h : X ≤ (2*(X/p))*p := by nlinarith
    have rp : (0:ℝ)<p := by exact_mod_cast pr.pos
    rw [←mul_div_assoc,mul_one,div_le_iff₀ rp]
    exact_mod_cast h
  have h := Finset.sum_le_sum each
  rw [←Finset.mul_sum,←Finset.mul_sum] at h
  have hc : (∑ p ∈ S, ((X/p:ℕ):ℝ)) ≤ X := by exact_mod_cast cnt
  have rx : (0:ℝ)<X := by dsimp [X]; positivity
  nlinarith

end Binom396

namespace Binom396.Affine
open Finset

private theorem ring_fiber {R : Type*} [CommMonoid R] [Fintype R] [IsCyclic Rˣ]
    [DecidableEq R] {D : ℕ} (hD : D ≠ 0) (c y : R) (hy : IsUnit y) :
    (univ.filter (fun x : R => c*x^D=y)).card ≤ D := by
  classical
  let F := univ.filter (fun x : R => c*x^D=y)
  change F.card ≤ D
  by_cases empty : F = ∅
  · simp [empty]
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have root (x : F) : c*(x:R)^D = y := (mem_filter.mp x.property).2
  have hua (x : F) : IsUnit (x:R) :=
    (isUnit_pow_iff hD).mp (isUnit_of_mul_isUnit_right (root x ▸ hy : IsUnit (c*(x:R)^D)))
  let v (x : F) : Rˣ := (hua x).unit
  let a' : F := ⟨a,ha⟩
  have hc : IsUnit c := isUnit_of_mul_isUnit_left (root a' ▸ hy : IsUnit (c*(a':R)^D))
  have same (x : F) : (v x)^D = (v a')^D := by
    apply Units.ext
    simpa [v] using hc.mul_left_cancel ((root x).trans (root a').symm)
  let H := (powMonoidHom D : Rˣ →* Rˣ).ker
  let lift (x : F) : H := ⟨v x / v a', by
    change (v x / v a')^D = 1
    rw [div_pow, same x, div_self']⟩
  have inj : Function.Injective lift := by
    intro x z eq
    have r := congrArg Subtype.val eq
    change (v x / v a') = (v z / v a') at r
    have h := congrArg (fun u : Rˣ => (u:R)) (div_left_inj.mp r)
    apply Subtype.ext
    simpa [v] using h
  calc
    F.card = Nat.card F := by simp
    _ ≤ Nat.card H := Nat.card_le_card_of_injective lift inj
    _ = (Nat.card Rˣ).gcd D := IsCyclic.card_powMonoidHom_ker Rˣ D
    _ ≤ D := Nat.gcd_le_right _ (Nat.pos_of_ne_zero hD)

private theorem affine_monomial_transfer {p s D : ℕ} (hp : p.Prime) (odd : p ≠ 2) (hD : D ≠ 0)
    (T : ℕ) (c A b : ZMod (p^s)) (hA : IsUnit A) (targets : Finset (ZMod (p^s)))
    (hu : ∀ y ∈ targets, IsUnit y) :
    ((range T).filter (fun (t : ℕ) => c*(A*(t:ZMod (p^s))+b)^D ∈ targets)).card ≤
      (T / p^s + 1) * (targets.card * D) := by
  classical
  letI : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : IsCyclic (ZMod (p^s))ˣ := ZMod.isCyclic_units_of_prime_pow p hp odd s
  let f (x : ZMod (p^s)) := c*(A*x+b)^D
  let V := univ.filter (fun x => f x ∈ targets)
  have bound : V.card ≤ targets.card*D := calc
    _ = ∑ y ∈ targets, (univ.filter (fun x => f x=y)).card :=
      (sum_card_fiberwise_eq_card_filter univ targets f).symm
    _ ≤ ∑ _y ∈ targets, D := by
      apply sum_le_sum
      intro y hy
      have maps : Set.MapsTo (fun x : ZMod (p^s) => A*x+b)
          (univ.filter (fun x => f x=y)) (univ.filter (fun z => c*z^D=y)) := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      have injective : Function.Injective (fun x : ZMod (p^s) => A*x+b) :=
        fun x z eq => hA.mul_left_cancel (add_right_cancel eq)
      exact (Finset.card_le_card_of_injOn _ maps injective.injOn).trans (ring_fiber hD c y (hu y hy))
    _ = _ := by simp
  let A := (range T).filter fun (t : ℕ) => f t ∈ targets
  let blocks := (range (T / p^s+1)).product V
  have maps : Set.MapsTo (fun t : ℕ => (t/p^s,(t:ZMod (p^s)))) A blocks := by
    intro t ht
    obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp ht1).le)),
      mem_filter.mpr ⟨mem_univ _, ht2⟩⟩
  have inj : Set.InjOn (fun t : ℕ => (t/p^s,(t:ZMod (p^s)))) (A:Set ℕ) := by
    intro x _ y _ eq
    have hq := congrArg Prod.fst eq
    have hr := congrArg (fun z : ℕ × ZMod (p^s) => z.2.val) eq
    change x/p^s = y/p^s at hq
    simp only [ZMod.val_natCast] at hr
    calc
      x = x%p^s+p^s*(x/p^s) := (Nat.mod_add_div ..).symm
      _ = y%p^s+p^s*(y/p^s) := by rw [hq,hr]
      _ = y := Nat.mod_add_div .. 
  exact (Finset.card_le_card_of_injOn _ maps inj).trans (by
    simpa [blocks] using Nat.mul_le_mul_left (T/p^s+1) bound)

end Binom396.Affine
namespace Binom396.Affine
open Nat Finset Erdos396SmallPrimes

private theorem polynomial_zero_count {D p L : ℕ} (hp : p.Prime) (odd : p ≠ 2) (hL : L < p) (hD : D ≠ 0)
    (c T j A b : ℕ) (unit : p.Coprime A) (n : ℕ → ℕ) :
    ((range T).filter (fun (t : ℕ) => n t+1=c*(A*t+b)^D ∧ L ≤ n t ∧ p ∣ (n t).descFactorial L ∧
      ((n t).centralBinom).factorization p = 0)).card ≤
      (T / p^(j+1)+1) * ((L*((p+1)/2)^j)*D) := by
  classical
  let q := p^(j+1)
  let W := appendDigits p (words p ((p+1)/2) j) L
  let V : Finset (ZMod q) := (W.image (fun r : ℕ => (r : ZMod q)+1)).filter IsUnit
  have hu (y) (hy : y ∈ V) : IsUnit y := (mem_filter.mp hy).2
  have size : V.card ≤ L*((p+1)/2)^j := (card_filter_le ..).trans
    (card_image_le.trans (count_shifted_no_carry_words hp.pos hL.le j).le)
  have inc : ((range T).filter (fun (t : ℕ) => n t+1=c*(A*t+b)^D ∧ L ≤ n t ∧ p ∣ (n t).descFactorial L ∧
      ((n t).centralBinom).factorization p = 0)) ⊆
      (range T).filter (fun (t : ℕ) => (c:ZMod q)*((A:ZMod q)*(t:ZMod q)+b)^D ∈ V) := by
    intro t ht
    obtain ⟨ht,eq,hl,hd,z⟩ := mem_filter.mp ht
    have res := product_residue hp hL.le hl hd
    have w := kummer_residue_mem hp hL.le res (by simpa [Nat.centralBinom_eq_two_mul_choose,two_mul] using z) j
    have fmt : (c:ZMod q)*((A:ZMod q)*(t:ZMod q)+b)^D = ((n t+1 : ℕ):ZMod q) := by rw [eq]; push_cast; rfl
    apply mem_filter.mpr ⟨ht, ?_⟩
    rw [fmt]; apply mem_filter.mpr
    constructor
    · refine mem_image.mpr ⟨n t % q, w, ?_⟩
      rw [ZMod.natCast_mod,Nat.cast_add_one]
    · rw [ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have md := Nat.mod_eq_zero_of_dvd h
      rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt (by omega)] at md
      omega
  exact (card_le_card inc).trans ((affine_monomial_transfer hp odd hD T (c:ZMod q) A b ((ZMod.isUnit_iff_coprime ..).mpr (unit.symm.pow_right _)) V hu).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right D size)))

end Binom396.Affine
namespace AffineCarry396
open Finset Nat

private def Carry (p n : ℕ) : Prop := ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*(n%p^j)

private theorem shift_power {p q i : ℕ} (hp : 0<p) (low : 2*i<p) (j : ℕ) :
    p^(j+1) ≤ 2*((p*q+i)%p^(j+1)) ↔ p^j ≤ 2*(q%p^j) := by
  have lo : i<p := by omega
  rw [pow_succ',Nat.mod_mul,Nat.mul_add_mod,Nat.mod_eq_of_lt lo,Nat.mul_add_div hp,
    Nat.div_eq_of_lt lo,add_zero]
  constructor
  · intro h
    by_contra! small
    have a := Nat.mul_le_mul_left p (show 2*(q%p^j)+1 ≤ p^j by omega)
    nlinarith only [a,h,low]
  · intro h
    have a := Nat.mul_le_mul_left p h
    nlinarith only [a,Nat.zero_le i]

private theorem shift_carry {p q i : ℕ} (hp : 1<p) (low : 2*i<p) :
    Carry p (p*q+i) ↔ Carry p q := by
  constructor
  · rintro ⟨j,hj,hh⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have h := (shift_power (by omega) low d).mp hh
    refine ⟨d,?_,h⟩
    by_contra! z
    have hd : d=0 := by omega
    simp [hd,Nat.mod_one] at h
  · rintro ⟨j,hj,h⟩
    exact ⟨j+1,by omega,(shift_power (by omega) low j).mpr h⟩

private theorem one_digit {p q : ℕ} (hp : 1<p) (hq : q<p) :
    ¬ Carry p q ↔ 2*q<p := by
  constructor
  · intro h
    by_contra! hc
    exact h ⟨1,by omega,by simpa [Nat.mod_eq_of_lt hq] using hc⟩
  · rintro h ⟨j,hj,hh⟩
    have lb : p ≤ p^j := Nat.le_self_pow (by omega) _
    have := Nat.mod_le q (p^j)
    omega

private def endpoint (M t : ℕ) := M*(t+1)-1
private def Good (k B M t : ℕ) : Prop := ∀ p, p.Prime → B<p → ∀ i≤k,
  endpoint M t % p=i → Carry p (endpoint M t)

end AffineCarry396
namespace AffineCarry396
open Finset Nat

private theorem no_carry_iff {p n : ℕ} (hp : p.Prime) :
    ¬ Carry p n ↔ n.centralBinom.factorization p=0 := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
  constructor
  · intro h
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _),Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro j hj hh
    exact h ⟨j,(mem_Ico.mp hj).1,by simpa [two_mul] using hh⟩
  · rintro h ⟨j,hj,hh⟩
    obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have z := Erdos396SmallPrimes.no_carry_mod hp h d
    exact (not_le_of_gt z) (by simpa [two_mul] using hh)

private def badAt (k M T p : ℕ) := (range T).filter (fun t =>
  (endpoint M t)%p≤k ∧ (endpoint M t).centralBinom.factorization p=0)

private theorem fixed_prime {k M p : ℕ} (pr : p.Prime) (big : 2*k+2<p) (hM : k+1<M)
    (T j : ℕ) : (badAt k M T p).card ≤
      (T/p^(j+1)+1)*((k+1)*((p+1)/2)^j) := by
  let n := endpoint M
  have bound := Binom396.Affine.polynomial_zero_count (D:=1) (L:=k+1) pr (by omega)
    (by omega) (by decide) M T j 1 1 (Nat.coprime_one_right _) n
  simp only [one_mul,pow_one,mul_one] at bound
  apply le_trans _ bound
  apply card_le_card
  intro t ht
  obtain ⟨ht,small,zero⟩ := mem_filter.mp ht
  have le := Nat.le_mul_of_pos_right M (by omega : 0<t+1)
  have h1 : n t+1=M*(t+1) := by dsimp [n,endpoint]; omega
  have h2 : k+1≤n t := by omega
  change n t % p ≤ k at small
  refine mem_filter.mpr ⟨ht,h1,h2,?_,zero⟩
  rw [Nat.descFactorial_eq_prod_range]
  apply (pr.prime.dvd_finsetProd_iff _).mpr
  refine ⟨n t%p,mem_range.mpr (by omega),?_⟩
  exact ⟨n t/p,by have := Nat.mod_add_div (n t) p;omega⟩

private theorem prime_rate {k M T p j : ℕ} (pr : p.Prime) (big : 2*k+2<p) (hM : k+1<M)
    (full : p^(j+1) ≤ T) : ((badAt k M T p).card : ℝ) ≤
    (2*(T:ℝ)*(k+1))*(1/p)*(2/3:ℝ)^j := by
  have natural := fixed_prime pr big hM T j
  have old := (Nat.cast_le (α:=ℝ)).mpr natural
  push_cast at old
  have div := Nat.div_mul_le_self T (p^(j+1))
  have bound : (T/p^(j+1)+1)*p^(j+1) ≤ 2*T := by rw [Nat.add_mul,one_mul];omega
  have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
  have blocks : ((T/p^(j+1):ℕ):ℝ)+1 ≤ 2*T/(p:ℝ)^(j+1) := by
    apply (le_div_iff₀ (pow_pos pp _)).mpr
    exact_mod_cast bound
  have a := Nat.div_mul_le_self (p+1) 2
  have aa : (((p+1)/2:ℕ):ℝ)*2 ≤ (p:ℝ)+1 := by exact_mod_cast a
  have p3 : (3:ℝ)≤p := by exact_mod_cast (show 3≤p by omega)
  have half : (((p+1)/2:ℕ):ℝ) ≤ (2/3:ℝ)*p := by linarith
  calc
    _ ≤ _ := old
    _ ≤ (2*T/(p:ℝ)^(j+1))*((k+1)*((2/3:ℝ)*p)^j) := by gcongr
    _ = _ := by rw [mul_pow,pow_succ];field_simp <;> ring

private def shell (k M T Q : ℕ) := ((Ioc Q (Q^2)).filter Nat.Prime).biUnion (badAt k M T)

private theorem shell_bound {k M T Q j : ℕ} (base : 2*k+2≤Q) (hM : k+1<M)
    (full : (Q^2)^(j+1)≤T) :
    ((shell k M T Q).card:ℝ) ≤ (4*(T:ℝ)*(k+1))*(2/3:ℝ)^j := by
  let S := (Ioc Q (Q^2)).filter Nat.Prime
  have props (p) (h : p∈S) : p.Prime ∧ Q<p ∧ p≤Q^2 :=
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have rate (p) (h : p∈S) := prime_rate (props p h).1 (base.trans_lt (props p h).2.1)
    hM ((Nat.pow_le_pow_left (props p h).2.2 (j+1)).trans full)
  have raw : (shell k M T Q).card ≤ ∑ p∈S, (badAt k M T p).card := card_biUnion_le
  have casted : ((shell k M T Q).card:ℝ) ≤ ∑ p∈S, ((badAt k M T p).card:ℝ) := by exact_mod_cast raw
  have total := sum_le_sum rate
  rw [←sum_mul,←mul_sum] at total
  have recip := Binom396.reciprocal_shell (by omega : 0<Q) S props
  calc
    _ ≤ _ := casted.trans total
    _ ≤ (2*(T:ℝ)*(k+1))*2*(2/3:ℝ)^j := by gcongr
    _ = _ := by ring

end AffineCarry396
namespace AffineCarry396
open Nat Finset

private def scale (B a : ℕ) := B^(2^a)
private theorem scale_zero (B : ℕ) : scale B 0=B := by simp [scale]
private theorem scale_succ (B a : ℕ) : scale B (a+1)=(scale B a)^2 := by
  simp [scale,pow_succ,pow_mul]

private def shells (k M T B a : ℕ) := (range a).biUnion (fun h => shell k M T (scale B h))

/-- The missing-carry loss has no square-divisor term and is uniform in M. -/
private theorem shells_bound {k M T B a s : ℕ} (base : 2*k+2≤B) (hM : k+1<M)
    (hs : 1≤ s) (full : (scale B a)^s≤ T) :
    ((shells k M T B a).card:ℝ) ≤ (12*(T:ℝ)*(k+1))*(2/3:ℝ)^(s-1) := by
  have step (h) (hh : h<a) : ((shell k M T (scale B h)).card:ℝ) ≤
      ((4*(T:ℝ)*(k+1))*(2/3:ℝ)^(s-1))*(2/3:ℝ)^(a-1-h) := by
    let d:=a-1-h
    have split : (h+1)+d=a := by dsimp [d];omega
    have rel : (scale B (h+1))^(2^d)=scale B a := by
      change (B^(2^(h+1)))^(2^d)=B^(2^a)
      rw [←pow_mul,←pow_add,split]
    have sd : s+d≤2^d*s := by
      have dl := (Nat.lt_two_pow_self : d<2^d)
      nlinarith [Nat.mul_le_mul_right s (show d+1≤2^d by omega),
        Nat.mul_le_mul_left d hs]
    have bh : B≤ scale B h := Nat.le_self_pow (by positivity) _
    have epos : 0<scale B (h+1) := pow_pos (by omega : 0<B) _
    have fit : ((scale B h)^2)^(s-1+d+1) ≤ T := by
      rw [←scale_succ,show s-1+d+1=s+d by omega]
      apply le_trans (Nat.pow_le_pow_right epos sd)
      rwa [pow_mul,rel]
    have b:=shell_bound (base.trans bh) hM fit
    rw [pow_add] at b
    exact b.trans_eq (by dsimp [d];ring)
  have raw : (shells k M T B a).card ≤ ∑ h∈range a,(shell k M T (scale B h)).card :=
    card_biUnion_le
  have casted : ((shells k M T B a).card:ℝ) ≤ ∑ h∈range a,((shell k M T (scale B h)).card:ℝ) :=
    by exact_mod_cast raw
  have b:=sum_le_sum fun h (hh : h∈range a) => step h (mem_range.mp hh)
  rw [←mul_sum,sum_range_reflect (fun j=>(2/3:ℝ)^j) a] at b
  have geo : (∑ j∈range a,(2/3:ℝ)^j)≤3 := by
    have eqn:=geom_sum_mul_neg (2/3:ℝ) a
    nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2/3) a]
  calc
    _ ≤ _ := casted.trans b
    _ ≤ ((4*(T:ℝ)*(k+1))*(2/3:ℝ)^(s-1))*3 := by gcongr
    _ = _ := by ring

private theorem in_shells {k M T B a p t : ℕ} (gt : B<p) (le : p≤ scale B a) (pr : p.Prime)
    (bad : t∈badAt k M T p) : t∈shells k M T B a := by
  induction a with
  | zero => rw [scale_zero] at le;omega
  | succ a ih =>
    by_cases old : p≤ scale B a
    · obtain ⟨h,hh,mem⟩:=mem_biUnion.mp (ih old)
      exact mem_biUnion.mpr ⟨h,mem_range.mpr (by have := mem_range.mp hh;omega),mem⟩
    · exact mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(scale_succ B a) ▸ le⟩,pr⟩,bad⟩⟩

private theorem sandwich {B X : ℕ} (base : 2≤B) (hX : B≤X) :
    ∃ a, X≤ scale B a ∧ scale B a≤X^2 := by
  have grows : ∃ a, X≤ scale B a := by
    refine ⟨X,?_⟩
    have step : X ≤ 2^X := (Nat.lt_two_pow_self).le
    have pw : 2^X ≤ B^X := Nat.pow_le_pow_left base _
    exact step.trans (pw.trans (Nat.pow_le_pow_right (by omega) step))
  let a:=Nat.find grows
  have lo : X≤ scale B a := Nat.find_spec grows
  refine ⟨a,lo,?_⟩
  cases eqn : a with
  | zero => simpa only [scale_zero] using hX.trans (Nat.le_self_pow (by decide : 2≠0) X)
  | succ d =>
    have prev : ¬ X≤ scale B d := Nat.find_min grows (show d<a by omega)
    rw [scale_succ]
    exact Nat.pow_le_pow_left (by omega) 2

/-- On any interval, deleting all primes B<p≤X costs at most the displayed fraction of T. -/
private theorem truncate {k M T B X s : ℕ} (base : 2*k+2≤B) (hM : k+1<M) (hX : B≤X)
    (hs : 1≤ s) (full : X^(2*s)≤ T) :
    ∃ A⊆range T, (A.card:ℝ)≤(12*(T:ℝ)*(k+1))*(2/3:ℝ)^(s-1) ∧
      ∀ t∈range T, t∉A → ∀ p, p.Prime → B<p → p≤X →
        (endpoint M t)%p≤k → Carry p (endpoint M t) := by
  obtain ⟨a,lo,hi⟩:=sandwich (by omega) hX
  have fit := (Nat.pow_le_pow_left hi s).trans ((pow_mul X 2 s) ▸ full)
  refine ⟨shells k M T B a,?_,shells_bound base hM hs fit,?_⟩
  · intro t ht
    obtain ⟨h,hh,mem⟩:=mem_biUnion.mp ht
    obtain ⟨p,hp,bad⟩:=mem_biUnion.mp mem
    exact (mem_filter.mp bad).1
  · intro t ht outside p pr gt le hmod
    by_contra fail
    exact outside (in_shells gt (le.trans lo) pr (mem_filter.mpr
      ⟨ht,hmod,(no_carry_iff pr).mp fail⟩))

end AffineCarry396
namespace AffineCarry396
open Nat Finset

private def smooth (k M T : ℕ) := (range T).filter (fun t =>
  ∀i∈range (k+1),∀p∈(endpoint M t-i).primeFactors, p^2≤2*(endpoint M t-i))

private def retained (k M X s : ℕ) := (smooth k M (X^(2*s))).filter (fun t =>
  ∀i∈range (k+1),∀p∈(endpoint M t-i).primeFactors, X<p → p^2≤endpoint M t-i →
  ∃ j∈Icc 1 (2*s), p^j≤2*(((endpoint M t-i)/p)%p^j))

private theorem high_good {k B M X s t : ℕ} (base : 2*k+2≤B) (hM : k+1<M) (hX : B≤X)
    (mem : t∈retained k M X s) (p : ℕ) (pr : p.Prime) (big : X<p)
    (i : ℕ) (hi : i≤k) (at_i : endpoint M t%p=i) : Carry p (endpoint M t) := by
  let n := endpoint M t
  have hlow : 2*i<p := by omega
  have et := Nat.le_mul_of_pos_right M (by omega : 0<t+1)
  have nbig : k<n := by dsimp [n,endpoint];omega
  have lo : i∈range (k+1) := mem_range.mpr (by omega)
  let q:=n/p
  have divided := Nat.div_add_mod n p
  change n%p=i at at_i
  have split : n=p*q+i := by dsimp [q];omega
  have prod : n-i=p*q := by omega
  have pd : p∈(n-i).primeFactors := Nat.mem_primeFactors.mpr
    ⟨pr,⟨q,prod⟩,by omega⟩
  have root := (mem_filter.mp (mem_filter.mp mem).1).2 i lo p pd
  change p^2≤2*(n-i) at root
  change Carry p n
  rw [split,shift_carry pr.one_lt hlow]
  by_cases short : q<p
  · apply Classical.byContradiction
    intro fail
    have small := (one_digit pr.one_lt short).mp fail
    have bad := Nat.mul_lt_mul_of_pos_left small pr.pos
    rw [prod] at root
    nlinarith
  · have p2 : p^2≤n-i := by rw [prod,pow_two];exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨j,hj,good⟩:=(mem_filter.mp mem).2 i lo p pd big p2
    change p^j≤2*(((n-i)/p)%p^j) at good
    rw [prod,Nat.mul_div_cancel_left _ pr.pos] at good
    exact ⟨j,(mem_Icc.mp hj).1,good⟩

private theorem sqrt_budget {B M X s : ℕ} (hB : 1≤B) (bX : B≤X) (mX : M≤X) (hs : 2≤ s) :
    B*(X^(2*s)/B + (M*X^(2*s)).sqrt+1) ≤ 3*X^(2*s) := by
  let T:=X^(2*s)
  have xp : 0<X := by omega
  have x3 : X^3≤T := Nat.pow_le_pow_right xp (by omega)
  have b3 : B^2*M≤X^3 := by
    rw [show X^3=X^2*X by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left bX 2) mX
  have le : B^2*M≤T := b3.trans x3
  have root := Nat.sqrt_le' (M*T)
  have square : (B*(M*T).sqrt)^2≤T^2 := calc
    _ = B^2*((M*T).sqrt)^2 := mul_pow .. 
    _ ≤ B^2*(M*T) := Nat.mul_le_mul_left _ root
    _ = (B^2*M)*T := (Nat.mul_assoc ..).symm
    _ ≤ T*T := Nat.mul_le_mul_right T le
    _ = _ := (pow_two T).symm
  have rt := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp square
  have div := Nat.div_mul_le_self T B
  have bt : B≤T := bX.trans (Nat.le_self_pow (by omega : 2*s≠0) X)
  change B*(T/B+(M*T).sqrt+1)≤3*T
  nlinarith only [rt,div,bt]

private def SmoothMass : Prop := ∀k : ℕ, ∃δ : ℝ, 0<δ ∧ ∀M : ℕ, k+1<M →
  ∀s≥2, ∀L : ℕ, ∃X≥L, δ*(X^(2*s):ℕ) ≤ ((smooth k M (X^(2*s))).card:ℝ)

private def ConditionalMass : Prop := ∀k : ℕ, ∃η : ℝ, 0<η ∧ ∀S : ℕ, ∃s≥S, ∀M : ℕ, k+1<M →
  ∃L : ℕ, ∀X≥L, η*((smooth k M (X^(2*s))).card:ℝ) ≤ ((retained k M X s).card:ℝ)

private theorem of_masses (H : SmoothMass) (J : ConditionalMass) (k : ℕ) :
    ∃ B : ℕ, 2*k+2≤B ∧ ∀M : ℕ, k+1<M →
      ∃T : ℕ, ∃G : Finset ℕ, G⊆range T ∧
      (k+1)*(T/B+(M*T).sqrt+1)<G.card ∧ ∀t∈G,Good k B M t := by
  obtain ⟨δ,dp,dense⟩:=H k
  obtain ⟨η,ep,keep⟩:=J k
  let r:=η*δ
  have rp : 0<r := mul_pos ep dp
  obtain ⟨b,hb⟩:=exists_nat_gt (12*((k:ℝ)+1)/r)
  let B:=max (2*k+2) b
  have base : 2*k+2≤B := le_max_left .. 
  have bpos : 0<(B:ℝ) := by exact_mod_cast (show 0<B by omega)
  have size : 12*((k:ℝ)+1)<B*r := (div_lt_iff₀ rp).mp
    (hb.trans_le (by exact_mod_cast (le_max_right (2*k+2) b)))
  have eps : 0<r/(24*((k:ℝ)+1)) := by positivity
  obtain ⟨d,hd⟩:=exists_pow_lt_of_lt_one eps (by norm_num : (2/3:ℝ)<1)
  obtain ⟨s,hs,K⟩:=keep (d+2)
  have small := (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)
    (show d≤ s-1 by omega)).trans_lt hd
  have cost := (lt_div_iff₀ (by positivity : 0<24*((k:ℝ)+1))).mp small
  refine ⟨B,base,?_⟩
  intro M hm
  obtain ⟨L,large⟩:=K M hm
  obtain ⟨X,xlo,mass⟩:=dense M hm s (by omega) (max L (max B M))
  have xL : L≤X := (le_max_left ..).trans xlo
  have xB : B≤X := (le_max_left B M).trans ((le_max_right L _).trans xlo)
  have xM : M≤X := (le_max_right B M).trans ((le_max_right L _).trans xlo)
  let T:=X^(2*s)
  have tp : 0<(T:ℝ) := by exact_mod_cast (pow_pos (by omega : 0<X) (2*s))
  have surv : r*(T:ℝ)≤((retained k M X s).card:ℝ) :=
    (by simpa only [r,mul_assoc] using (mul_le_mul_of_nonneg_left mass ep.le).trans (large X xL))
  obtain ⟨A,As,c,allsmall⟩:=truncate base hm xB (by omega : 1≤ s) (le_refl T)
  let G:=retained k M X s \ A
  have cover : (retained k M X s).card ≤ G.card+A.card := by
    have sub : retained k M X s ⊆ G∪A := by
      intro t ht;by_cases ha : t∈A
      · exact mem_union_right _ ha
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,ha⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  have cov : ((retained k M X s).card:ℝ)≤G.card+A.card := by exact_mod_cast cover
  change (A.card:ℝ)≤12*(T:ℝ)*(k+1)*(2/3:ℝ)^(s-1) at c
  have floor : r*T/2 < (G.card:ℝ) := by
    nlinarith only [cov,c,surv,mul_lt_mul_of_pos_right cost tp]
  have rad := sqrt_budget (by omega : 1≤B) xB xM (by omega : 2≤ s)
  let U:=T/B+(M*T).sqrt+1
  have rad' : (B:ℝ)*U≤3*T := by exact_mod_cast rad
  have bound : ((k:ℝ)+1)*U < r*T/2 := by
    apply (lt_of_mul_lt_mul_left (a:= (B:ℝ)) _ bpos.le)
    nlinarith only [mul_le_mul_of_nonneg_left rad' (by positivity : 0≤(k:ℝ)+1),
      mul_lt_mul_of_pos_right size tp]
  refine ⟨T,G,?_,by exact_mod_cast bound.trans floor,?_⟩
  · intro t ht
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).1
  · intro t ht p pr gt i hi hit
    obtain ⟨hr,ha⟩:=mem_sdiff.mp ht
    by_cases le : p≤X
    · exact allsmall t (mem_filter.mp (mem_filter.mp hr).1).1 ha p pr gt le (hit.trans_le hi)
    · exact high_good base hm xB hr p pr (by omega) i hi hit

end AffineCarry396

open AffineCarry396

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2.H3 := by
  intro smoothMass conditionalMass k
  obtain ⟨B,hB,step⟩ := of_masses smoothMass conditionalMass k
  exact ⟨B,hB,fun M hM _ => step M hM⟩
end
end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R2
