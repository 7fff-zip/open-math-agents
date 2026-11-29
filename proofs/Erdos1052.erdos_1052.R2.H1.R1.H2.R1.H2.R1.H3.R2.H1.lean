import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unitary perfect numbers with dyadic exponent at most eleven

Adapted from @Denyven (#69885). Subbarao, Cook, Newberry and Weber classified exponents through ten in 1972.
@ChristFollower873461 formulated the exponent-eleven search in #62489. The Euler product is
from @Salofe's #60352, and the valuation identity follows Mikko Nyman's proof of
Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H2.

After fixing the dyadic component, reduce the fraction for the odd components that
remain. Its odd denominator divides their product, and their number is at most the
remaining dyadic valuation. The product inequality bounds the smallest remaining
prime power. The last one's value, when present, is determined by a linear equation.
Every finite search below is evaluated in the kernel.
-/

open Finset
namespace UnitaryComponentBounds

theorem slope {x y : ℕ} (h : x ≤ y) : (y+1)*x ≤ (x+1)*y := by
  nlinarith only [h]

/-- Replacing individual denominators by lower bounds increases the product
of the abundancy factors (x+1)/x. Cross-multiplication also covers zero. -/
theorem family_ratio {ι : Type*} (U : Finset ι) (small big : ι → ℕ)
    (h : ∀ i ∈ U, small i ≤ big i) :
    (∏ i ∈ U, (big i+1)) * (∏ i ∈ U, small i) ≤
    (∏ i ∈ U, (small i+1)) * (∏ i ∈ U, big i) := by
  have both : (∏ i ∈ U, (big i+1)*small i) ≤ (∏ i ∈ U, (small i+1)*big i) :=
    Finset.prod_le_prod' (fun i hi => slope (h i hi))
  simpa only [Finset.prod_mul_distrib] using both

theorem next_balance {N D x E P Q : ℕ} (pos : 0<D)
    (bal : D*((E+1)*((x+1)*P)) = N*(E*(x*Q))) :
    let g := (D*(x+1)).gcd (N*x)
    (D*(x+1)/g).Coprime (N*x/g) ∧
      (D*(x+1)/g)*((E+1)*P) = (N*x/g)*(E*Q) := by
  let u := D*(x+1)
  let v := N*x
  let g := u.gcd v
  have hu : 0<u := Nat.mul_pos pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have old : u*((E+1)*P) = v*(E*Q) := calc
    _ = D*((E+1)*((x+1)*P)) := by dsimp [u]; ring
    _ = N*(E*(x*Q)) := bal
    _ = _ := by dsimp [v]; ring
  change (u/g).Coprime (v/g) ∧ (u/g)*((E+1)*P) = (v/g)*(E*Q)
  refine ⟨Nat.coprime_div_gcd_div_gcd hg,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    ((u/g)*((E+1)*P))*g = ((u/g)*g)*((E+1)*P) := by ring
    _ = u*((E+1)*P) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left u v)]
    _ = v*(E*Q) := old
    _ = ((v/g)*g)*(E*Q) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
    _ = ((v/g)*(E*Q))*g := by ring

end UnitaryComponentBounds

open Finset
namespace UnitaryComponentSearch
open UnitaryComponentBounds

structure State where
  num : ℕ
  den : ℕ
  low : ℕ
  used : ℕ
  weight : ℕ
deriving DecidableEq, Repr

def State.next (s : State) (x : ℕ) : State :=
  let u := s.den*(x+1)
  let v := s.num*x
  let g := u.gcd v
  ⟨v/g,u/g,x+2,s.used*x,s.weight+(x+1).factorization 2⟩

structure Witness (s : State) (a : ℕ) (U : Finset ℕ) (e : ℕ → ℕ) : Prop where
  den_pos : 0 < s.den
  reduced : s.den.Coprime s.num
  even_exp : 0 < a
  used_odd : Odd s.used
  prime : ∀ p ∈ U, p.Prime
  odd : ∀ p ∈ U, p ≠ 2
  exponent : ∀ p ∈ U, 0 < e p
  lower : ∀ p ∈ U, s.low ≤ p^(e p)
  free : ∀ p ∈ U, p.Coprime s.used
  balance : s.den*((2^a+1)*(∏ p ∈ U, (p^(e p)+1))) = s.num*(2^a*(∏ p ∈ U, p^(e p)))
  weight : a+1 = s.weight + ∑ p ∈ U, (p^(e p)+1).factorization 2

theorem Witness.positive {s a U e} (w : Witness s a U e) {p} (hp : p ∈ U) :
    0 < p^(e p) := pow_pos (w.prime p hp).pos _

theorem Witness.weight_floor {s a U e} (w : Witness s a U e) : s.weight+U.card-1 ≤ a := by
  have count : U.card ≤ ∑ p ∈ U,(p^(e p)+1).factorization 2 := by
    calc
      _ = ∑ _p ∈ U, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
        Nat.prime_two.factorization_pos_of_dvd (by omega)
          (even_iff_two_dvd.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow.add_one))
  have := w.weight
  omega

theorem Witness.next_of_min {s a U e} (w : Witness s a U e) {p} (hp : p ∈ U)
    (least : ∀ q ∈ U, p^(e p) ≤ q^(e q)) : Witness (s.next (p^(e p))) a (U.erase p) e := by
  let x := p^(e p)
  have xo : Odd x := ((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow
  have prod := Finset.mul_prod_erase U (fun q => q^(e q)) hp
  have shifted := Finset.mul_prod_erase U (fun q => q^(e q)+1) hp
  have summed := Finset.add_sum_erase U (fun q => (q^(e q)+1).factorization 2) hp
  let u := s.den*(x+1)
  let v := s.num*x
  let g := u.gcd v
  have hd : 0<u := Nat.mul_pos w.den_pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hd
  have old : s.den*((2^a+1)*((x+1)*(∏ q ∈ U.erase p,(q^(e q)+1)))) =
      s.num*(2^a*(x*(∏ q ∈ U.erase p,q^(e q)))) := by
    dsimp only [x]
    rw [shifted,prod,w.balance]
  have transferred := next_balance w.den_pos old
  have ex : p ∣ x := dvd_pow_self p (w.exponent p hp).ne'
  refine ⟨Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left u v)) hg,transferred.1,w.even_exp,
    w.used_odd.mul xo,?_,?_,?_,?_,?_,transferred.2,?_⟩
  · exact fun q hq => w.prime q (Finset.mem_of_mem_erase hq)
  · exact fun q hq => w.odd q (Finset.mem_of_mem_erase hq)
  · exact fun q hq => w.exponent q (Finset.mem_of_mem_erase hq)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have minq : x ≤ q^(e q) := least q mem
    have neq : x ≠ q^(e q) := by
      intro eq
      have dvd : p ∣ q^(e q) := eq ▸ ex
      exact ne ((Nat.prime_dvd_prime_iff_eq (w.prime p hp) (w.prime q mem)).mp
        ((w.prime p hp).dvd_of_dvd_pow dvd)).symm
    have qo : Odd (q^(e q)) := ((w.prime q mem).odd_of_ne_two (w.odd q mem)).pow
    obtain ⟨i,hi⟩ := xo
    obtain ⟨j,hj⟩ := qo
    change x+2 ≤ q^(e q)
    omega
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    exact (w.free q mem).mul_right (((Nat.coprime_primes (w.prime q mem) (w.prime p hp)).mpr ne).pow_right _)
  · change a+1 = s.weight+(x+1).factorization 2 + _
    have wt := w.weight
    dsimp only [x] at *
    omega

end UnitaryComponentSearch

open Finset

namespace OddUnitaryComponents

/- The Euler identity below is from @Salofe, open-math-agents #60352. -/
theorem upy_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upy_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upy_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upy_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upy_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upy_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upy_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upy_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upy_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upy_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_pf_prod n T hT
  · intro d hd
    exact upy_right_inv n hn d hd
  · intro T _
    rfl

theorem upy_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upy_sum_eq_prod n h.2, upy_sum_all n h.2, h.1]
  ring



private theorem two_mem {n : ℕ} (hn : n ≠ 0) (hcard : 2 ≤ n.primeFactors.card)
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ∈ n.primeFactors := by
  by_contra h
  have even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have odd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
      (show p ≠ 2 by rintro rfl; exact h hp)
    simpa only [add_comm] using even_iff_two_dvd.mp (odd.pow (n := n.factorization p)).add_one
  have powDiv : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2)
      (fun p => 1 + p ^ n.factorization p) even
  have double : 2 * 2 ∣ 2 * n := (pow_dvd_pow 2 hcard).trans (balance ▸ powDiv)
  exact h (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) double, hn⟩)

/-- All variables used by a search over unchosen odd prime bases. -/
structure BaseData (n k : ℕ) (U : Finset ℕ) (e : ℕ → ℕ) (a : ℕ) : Prop where
  card : U.card = k
  exp_pos : 0 < a
  prime_data : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ 0 < e p
  ordinary : n = 2 ^ a * ∏ p ∈ U, p ^ e p
  valuation : a + 1 = ∑ p ∈ U, (p ^ e p + 1).factorization 2
  balance : (2 ^ a + 1) * ∏ p ∈ U, (p ^ e p + 1) =
    2 * (2 ^ a * ∏ p ∈ U, p ^ e p)

theorem bases_of_balance {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    (hc : n.primeFactors.card = k + 1)
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    BaseData n k (n.primeFactors.erase 2) n.factorization (n.factorization 2) := by
  classical
  let a := n.factorization 2
  let P := n.primeFactors.erase 2
  let part := fun p : ℕ => p ^ n.factorization p
  have hm : 2 ∈ n.primeFactors := two_mem hn (by omega) balance
  have h2 := Nat.mem_primeFactors.mp hm
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn h2.2.1
  have size : P.card = k := by rw [show P = n.primeFactors.erase 2 by rfl, card_erase_of_mem hm, hc]; omega
  have facts {p : ℕ} (hp : p ∈ P) :
      p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp mem
    exact ⟨pr,ne,pr.factorization_pos_of_dvd hn dvd⟩
  have ordinary : 2 ^ a * ∏ p ∈ P, part p = n := by
    exact (mul_prod_erase n.primeFactors part hm).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  have shifted : (2^a+1) * ∏ p ∈ P, (part p+1) = 2*n := by
    simpa only [P,part,a,Nat.add_comm] using
      (mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hm).trans balance
  have nodvd : ¬ 2 ∣ 2^a+1 := by
    obtain ⟨b,hb⟩ : ∃ b, a = b+1 := ⟨a-1,by omega⟩
    rw [hb,pow_succ]
    omega
  have v := congrArg (fun t : ℕ => t.factorization 2) shifted
  change ((2^a+1) * ∏ p ∈ P, (part p+1)).factorization 2 = (2*n).factorization 2 at v
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (by intros; positivity)),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_prod (by intros; positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,zero_add] at v
  refine ⟨size, ha, (fun _ hp => facts hp), ordinary.symm, ?_,
    shifted.trans (congrArg (2 * ·) ordinary.symm)⟩
  change a + 1 = ∑ p ∈ P, (part p + 1).factorization 2
  exact (Nat.add_comm a 1).trans v.symm

end OddUnitaryComponents


namespace UnitaryComponentSearch
open OddUnitaryComponents

def initial : State := ⟨2,1,3,1,0⟩

theorem witness_of_baseData {n k : ℕ}
    (b : BaseData n k (n.primeFactors.erase 2) n.factorization (n.factorization 2)) :
    Witness initial (n.factorization 2) (n.primeFactors.erase 2) n.factorization := by
  let U := n.primeFactors.erase 2
  let e := n.factorization
  have data (p) (hp : p ∈ U) := b.prime_data p hp
  refine ⟨by decide,by decide,b.exp_pos,by decide,
    (fun p hp => (data p hp).1),(fun p hp => (data p hp).2.1),
    (fun p hp => (data p hp).2.2),?_,(fun _ _ => Nat.coprime_one_right _),?_,?_⟩
  · intro p hp
    have pr := (data p hp).1
    have ne := (data p hp).2.1
    have h2 := pr.two_le
    calc
      initial.low ≤ p := by change 3 ≤ p; omega
      _ = p^1 := (pow_one _).symm
      _ ≤ p^(e p) := Nat.pow_le_pow_right pr.pos (data p hp).2.2
  · simpa only [initial,one_mul] using b.balance
  · simpa only [initial,zero_add] using b.valuation

end UnitaryComponentSearch

/-! A fixed dyadic exponent absorbs its entire abundancy factor at every search node. -/

open Finset
namespace FixedDyadic
open UnitaryComponentSearch

structure Fraction where
  N : ℕ
  D : ℕ
deriving DecidableEq, Repr

def effective (s : State) (a : ℕ) : Fraction :=
  let u := s.den * (2^a+1)
  let v := s.num * 2^a
  let g := u.gcd v
  ⟨v/g,u/g⟩

def slots (s : State) (a : ℕ) : ℕ := a+1 - s.weight

def enough (z : Fraction) (t m : ℕ) : Prop := z.N*m^t ≤ z.D*(m+1)^t

instance (z : Fraction) (t m : ℕ) : Decidable (enough z t m) :=
  inferInstanceAs (Decidable (_ ≤ _))

structure Residual (z : Fraction) (s : State) (U : Finset ℕ) (e : ℕ → ℕ) : Prop where
  den_pos : 0 < z.D
  reduced : z.D.Coprime z.N
  balance : z.D*(∏ p ∈ U, (p^(e p)+1)) = z.N*(∏ p ∈ U, p^(e p))
  divides : z.D ∣ (∏ p ∈ U, p^(e p))
  odd : Odd z.D
  free : s.used.Coprime z.D
  forced : z.D.primeFactors ⊆ U

theorem residual {s a U e} (w : Witness s a U e) : Residual (effective s a) s U e := by
  let u := s.den*(2^a+1)
  let v := s.num*2^a
  let g := u.gcd v
  have hu : 0<u := Nat.mul_pos w.den_pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have hd : 0<u/g := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) hg
  have cop : (u/g).Coprime (v/g) := Nat.coprime_div_gcd_div_gcd hg
  have bal : (u/g)*(∏ p ∈ U,(p^(e p)+1)) = (v/g)*(∏ p ∈ U,p^(e p)) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [Nat.mul_right_comm (u/g),Nat.mul_right_comm (v/g),
      Nat.div_mul_cancel (Nat.gcd_dvd_left u v),Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
    simpa only [u,v,Nat.mul_assoc] using w.balance
  have dv : u/g ∣ ∏ p ∈ U,p^(e p) :=
    cop.dvd_of_dvd_mul_left ⟨_,bal.symm⟩
  have odd : (2 : ℕ).Coprime (∏ p ∈ U,p^(e p)) :=
    Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_two_left.mpr ((w.prime p hp).odd_of_ne_two (w.odd p hp))).pow_right _
  have fr : s.used.Coprime (∏ p ∈ U,p^(e p)) :=
    Nat.Coprime.prod_right fun p hp => (w.free p hp).symm.pow_right _
  change Residual ⟨v/g,u/g⟩ s U e
  refine ⟨hd,cop,bal,dv,Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_right dv odd),
    Nat.Coprime.of_dvd_right dv fr,?_⟩
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have divides := (Nat.dvd_of_mem_primeFactors hp).trans dv
  obtain ⟨q,hq,hpow⟩ := (pr.prime.dvd_finsetProd_iff (fun q => q^(e q))).mp divides
  exact ((Nat.prime_dvd_prime_iff_eq pr (w.prime q hq)).mp (pr.dvd_of_dvd_pow hpow)) ▸ hq

theorem slots_bound {s a U e} (w : Witness s a U e) : U.card ≤ slots s a := by
  have := w.weight_floor
  have := w.weight
  dsimp [slots]
  omega

theorem strict {s a U e} (w : Witness s a U e) (h : U.Nonempty) :
    (effective s a).D < (effective s a).N := by
  let z := effective s a
  have r := residual w
  have inc : (∏ p ∈ U,p^(e p)) < ∏ p ∈ U,(p^(e p)+1) :=
    Finset.prod_lt_prod_of_nonempty (fun _ hp => w.positive hp) (fun _ _ => Nat.lt_succ_self _) h
  have strong := Nat.mul_lt_mul_of_pos_left inc r.den_pos
  rw [r.balance] at strong
  exact Nat.lt_of_mul_lt_mul_right strong

theorem enough_of_lower {s a U e} (w : Witness s a U e) {m : ℕ}
    (lower : ∀ p ∈ U,m ≤ p^(e p)) : enough (effective s a) (slots s a) m := by
  let z := effective s a
  let k := U.card
  let t := slots s a
  have r := residual w
  have family := UnitaryComponentBounds.family_ratio U (fun _ => m) (fun p => p^(e p)) lower
  simp only [Finset.prod_const] at family
  have pos : 0 < ∏ p ∈ U,p^(e p) := Finset.prod_pos fun _ hp => w.positive hp
  have base : z.N*m^k ≤ z.D*(m+1)^k := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      z.N*m^k*(∏ p ∈ U,p^(e p)) = (z.N*(∏ p ∈ U,p^(e p)))*m^k := by ring
      _ = z.D*((∏ p ∈ U,(p^(e p)+1))*m^k) := by rw [← r.balance]; ring
      _ ≤ z.D*((m+1)^k * ∏ p ∈ U,p^(e p)) := Nat.mul_le_mul_left _ family
      _ = _ := by ring
  have steps : k ≤ t := slots_bound w
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le steps
  change z.N*m^t ≤ z.D*(m+1)^t
  rw [hb,pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul base (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem sole_component {s a U e} (w : Witness s a U e) {p : ℕ} (hp : p ∈ U)
    (cap : slots s a ≤ 1) : p^(e p) =
      (effective s a).D / ((effective s a).N - (effective s a).D) := by
  let z := effective s a
  have size := slots_bound w
  have eq : U = {p} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hp)
    (by simpa only [Finset.card_singleton] using size.trans cap)).symm
  have bal := (residual w).balance
  have lt := strict w ⟨p,hp⟩
  change z.D < z.N at lt
  rw [eq] at bal
  simp only [Finset.prod_singleton] at bal
  change z.D*(p^(e p)+1) = z.N*p^(e p) at bal
  have factor : (z.N-z.D)*p^(e p) = z.D := by
    have alt : z.D*(p^(e p)+1) = ((z.N-z.D)+z.D)*p^(e p) := by
      rw [Nat.sub_add_cancel lt.le]; exact bal
    nlinarith only [alt]
  change p^(e p) = z.D/(z.N-z.D)
  calc
    _ = ((z.N-z.D)*p^(e p))/(z.N-z.D) := (Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt lt)).symm
    _ = z.D/(z.N-z.D) := congrArg (·/(z.N-z.D)) factor

end FixedDyadic

open Finset
namespace FixedDyadic
open UnitaryComponentSearch

def recognized (n : ℕ) : Prop := n=6 ∨ n=60 ∨ n=90 ∨ n=87360

instance (n : ℕ) : Decidable (recognized n) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def value (a : ℕ) (s : State) (U : Finset ℕ) (e : ℕ → ℕ) : ℕ :=
  2^a * (s.used * ∏ p ∈ U, p^(e p))

theorem settled {s a U e} (w : Witness s a U e)
    (same : (effective s a).N = (effective s a).D)
    (known : recognized (2^a*s.used)) : recognized (value a s U e) := by
  have empty : U = ∅ := by
    by_contra ne
    have h := strict w (Finset.nonempty_iff_ne_empty.mpr ne)
    omega
  simpa only [value,empty,Finset.prod_empty,mul_one] using known

def impossible (s : State) (a : ℕ) : Prop :=
  let z := effective s a
  let t := slots s a
  z.N < z.D ∨ z.D%2≠1 ∨ ¬ s.used.Coprime z.D ∨ t=0 ∨ t < z.D.primeFactors.card ∨ ¬ enough z t s.low

instance (s : State) (a : ℕ) : Decidable (impossible s a) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

theorem possible {s a U e} (w : Witness s a U e) (nonempty : U.Nonempty) : ¬ impossible s a := by
  rintro (lt | even | clash | zero | many | deficit)
  · exact (Nat.not_lt_of_ge (strict w nonempty).le) lt
  · exact even (Nat.odd_iff.mp (residual w).odd)
  · exact clash (residual w).free
  · have pos := Finset.card_pos.mpr nonempty
    have floor := slots_bound w
    omega
  · exact (Nat.not_lt_of_ge ((Finset.card_le_card (residual w).forced).trans (slots_bound w))) many
  · exact deficit (enough_of_lower w w.lower)

def grow (z : Fraction) (t : ℕ) : ℕ → ℕ → ℕ
  | 0,r => r
  | f+1,r => if enough z t r then grow z t f (2*r) else r

def bisect (z : Fraction) (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,l,_ => l
  | f+1,l,r =>
    if r≤l+1 then l else
      let m := (l+r)/2
      if enough z t m then bisect z t f m r else bisect z t f l m

def cutoff (z : Fraction) (t low : ℕ) : ℕ :=
  bisect z t 70 low (grow z t 64 (low+1))

def good (s : State) (x : ℕ) : Bool :=
  decide (s.low ≤ x ∧ x%2=1 ∧ x.Coprime s.used ∧ x.primeFactors.card=1)

theorem good_pow {s a U e} (w : Witness s a U e) {p : ℕ} (hp : p ∈ U) :
    good s (p^(e p)) = true := by
  apply decide_eq_true
  exact ⟨w.lower p hp,Nat.odd_iff.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow),
    (w.free p hp).pow_left _,
    isPrimePow_iff_card_primeFactors_eq_one.mp ⟨p,e p,(w.prime p hp).prime,w.exponent p hp,rfl⟩⟩

def visits (C : Finset ℕ) (s : State) (child : ℕ → Bool) : Bool :=
  @decide (∀ x ∈ C, good s x = true → child x = true)
    (Finset.decidableDforallFinset (s := C) (p := fun x _ => good s x = true → child x = true))

theorem visits_true {C s child} (h : visits C s child = true) :
    ∀ x ∈ C, good s x = true → child x = true :=
  @of_decide_eq_true _ (Finset.decidableDforallFinset (s := C)
    (p := fun x _ => good s x = true → child x = true)) h

def row (s : State) (a : ℕ) (child : ℕ → Bool) : Bool :=
  let z := effective s a
  let t := slots s a
  if t ≤ 1 then visits {z.D/(z.N-z.D)} s child else
    let cut := cutoff z t s.low
    decide (¬ enough z t (cut+1)) && visits (Finset.Icc s.low cut) s child

theorem row_covers {s a U e child} (w : Witness s a U e) (closed : row s a child = true)
    {p : ℕ} (hp : p ∈ U) (least : ∀ q ∈ U, p^(e p) ≤ q^(e q)) : child (p^(e p))=true := by
  let z := effective s a
  let t := slots s a
  let cut := cutoff z t s.low
  have gate := good_pow w hp
  by_cases tiny : slots s a ≤ 1
  · simp only [row,if_pos tiny] at closed
    apply visits_true closed _ _ gate
    exact Finset.mem_singleton.mpr (sole_component w hp tiny)
  · simp only [row,if_neg tiny] at closed
    obtain ⟨outside,tested⟩ := Bool.and_eq_true_iff.mp closed
    have stop := of_decide_eq_true outside
    have upper : p^(e p) ≤ cut := by
      by_contra! larger
      exact stop (enough_of_lower w (fun q hq => (Nat.succ_le_of_lt larger).trans (least q hq)))
    exact visits_true tested _ (Finset.mem_Icc.mpr ⟨w.lower p hp,upper⟩) gate

def check : ℕ → ℕ → State → Bool
  | 0,a,s => decide ((effective s a).N=(effective s a).D ∧ recognized (2^a*s.used))
  | fuel+1,a,s =>
    if (effective s a).N=(effective s a).D then decide (recognized (2^a*s.used))
    else if impossible s a then true
    else row s a fun x => check fuel a (s.next x)

theorem check_sound {fuel a s U e} (w : Witness s a U e) (ok : check fuel a s = true) :
    recognized (value a s U e) := by
  induction fuel generalizing s U with
  | zero =>
    obtain ⟨same,known⟩ := of_decide_eq_true ok
    exact settled w same known
  | succ fuel ih =>
    simp only [check] at ok
    split at ok
    next same => exact settled w same (of_decide_eq_true ok)
    next unequal =>
      have nonempty : U.Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro empty
        have h := (residual w).balance
        rw [empty] at h
        simp only [Finset.prod_empty,mul_one] at h
        exact unequal h.symm
      split at ok
      next fail => exact ((possible w nonempty) fail).elim
      next =>
        obtain ⟨p,hp,least⟩ := Finset.exists_min_image U (fun p => p^(e p)) nonempty
        have accept := row_covers w ok hp least
        have next := w.next_of_min hp least
        have known := ih next accept
        have eq := Finset.mul_prod_erase U (fun q => q^(e q)) hp
        change recognized (2^a * (s.used * p^(e p) * ∏ q ∈ U.erase p, q^(e q))) at known
        simpa only [value,Nat.mul_assoc,eq] using known

end FixedDyadic

open Finset
namespace FixedDyadic
open UnitaryComponentSearch OddUnitaryComponents

theorem at_least_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ≤ n.primeFactors.card := by
  have balance := upy_formula n hn
  by_contra! small
  by_cases empty : n.primeFactors.card=0
  · rw [Finset.card_eq_zero.mp empty] at balance
    simp only [Finset.prod_empty] at balance
    omega
  · have single : n.primeFactors.card=1 := by omega
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp single
    have ordinary := Nat.prod_primeFactors_pow_factorization hn.2.ne'
    rw [hp] at balance ordinary
    simp only [Finset.prod_singleton] at balance ordinary
    have one : n=1 := by omega
    simp [one] at single

theorem classified_of_check {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (checked : check (n.factorization 2+2) (n.factorization 2) initial = true) : recognized n := by
  let k := n.primeFactors.card-1
  have floor := at_least_two hn
  have hk : 0 < k := by dsimp [k]; omega
  have card : n.primeFactors.card=k+1 := by dsimp [k]; omega
  have b := bases_of_balance hn.2.ne' hk card (upy_formula n hn)
  have answer := check_sound (witness_of_baseData b) checked
  have eq : value (n.factorization 2) initial (n.primeFactors.erase 2) n.factorization = n := by
    simpa only [value,initial,one_mul] using b.ordinary.symm
  exact eq ▸ answer

end FixedDyadic

open FixedDyadic UnitaryComponentSearch

namespace FixedDyadic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a1 : check 3 1 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a2 : check 4 2 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a3 : check 5 3 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a4 : check 6 4 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a5 : check 7 5 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a6 : check 8 6 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a7 : check 9 7 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a8 : check 10 8 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a9 : check 11 9 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a10 : check 12 10 initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_a11 : check 13 11 initial = true := by decide +kernel


theorem classify_eleven (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 ≤ 11) : n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  have card := at_least_two hn
  have pos := (OddUnitaryComponents.bases_of_balance (k := n.primeFactors.card-1) hn.2.ne' (by omega) (by omega)
    (OddUnitaryComponents.upy_formula n hn)).exp_pos
  apply classified_of_check hn
  generalize n.factorization 2 = a at ha pos ⊢
  interval_cases a <;> first
    | exact check_a1
    | exact check_a2
    | exact check_a3
    | exact check_a4
    | exact check_a5
    | exact check_a6
    | exact check_a7
    | exact check_a8
    | exact check_a9
    | exact check_a10
    | exact check_a11

end FixedDyadic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2.H1 := FixedDyadic.classify_eleven
