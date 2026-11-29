import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field

/-!
Step H1 of PR 64262, the fixed-257 divisor-count bound.
Credit: @tctx. The unitary balance and simple-prime supply lemmas are due
to @adammcarter (event PRs 915, 1834 and 3768). The seed valuation and
exclusion are from the fixed-257 parent, PR 41778, with the modular
divisibility verification by @lewiszou. The descendant construction
follows @VestigeClub's BinarySourceComponent.component_set for the
repeated-3 branch and the public Erdos1052MiddleAllocation.grouped proof
for the repeated-257 branch. The cyclotomic divisor labels extend
MixedCyclotomicFibers.lean. The binary forest cancellation, signed
Möbius estimates and finite path-weight certificates are documented at
https://github.com/tctx/left-to-solve-public-proofs/tree/codex/erdos1052-scout/research/erdos1052 .
-/
section
/-
The divisor-indexed fibres are the absolute cyclotomic values used in
`MixedCyclotomicFibers.lean`. Evaluation and cancellation follow its
`cyclotomic_half_dvd` argument, applied here to the complete product.
-/
namespace BinaryFibreFactorization
open Finset Polynomial

noncomputable def fibre (b d : ℕ) : ℕ := ((cyclotomic (2*d) ℤ).eval (b : ℤ)).natAbs

private theorem natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [prod_insert ha, Int.natAbs_mul, ih]

/-- For odd `m`, the divisors introduced by doubling `m` are `2*d` with `d ∣ m`. -/
theorem new_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2*·) := by
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have h2m : 2*m ≠ 0 := by omega
  ext x
  simp only [mem_sdiff, mem_image]
  constructor
  · rintro ⟨hxm,hn⟩
    have hx : 2 ∣ x := by
      by_contra h
      have odd : Odd x := Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using h)
      exact hn (Nat.mem_divisors.mpr ⟨(Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left
        (Nat.dvd_of_mem_divisors hxm),hm0⟩)
    obtain ⟨d,rfl⟩ := hx
    exact ⟨d,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      (Nat.dvd_of_mem_divisors hxm),hm0⟩,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hd),h2m⟩,?_⟩
    intro h
    have two : 2 ∣ m := (dvd_mul_right 2 d).trans (Nat.dvd_of_mem_divisors h)
    obtain ⟨t,ht⟩ := hm
    omega

/-- Exact factorization of the odd-exponent shifted power. -/
theorem product_fibres {b m : ℕ} (hb : 1 < b) (hm : Odd m) :
    b^m+1 = ∏ d ∈ m.divisors, fibre b d := by
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (dvd_mul_left m 2) (by omega : 2*m ≠ 0)
  rw [new_divisors hm, Finset.prod_image (by intro x _ y _ h; dsimp at h; omega)] at h
  have value := congrArg (Polynomial.eval (b:ℤ)) h
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at value
  have nz : (b:ℤ)^m-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Nat.one_lt_pow hm0 hb).ne'
  have cancel : (b:ℤ)^m+1 = ∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (b:ℤ) := by
    apply mul_left_cancel₀ nz
    rw [value,two_mul,pow_add]
    ring
  have valueAbs := congrArg Int.natAbs cancel
  calc
    b^m+1 = ((b^m+1 : ℕ) : ℤ).natAbs := (Int.natAbs_natCast _).symm
    _ = ((b:ℤ)^m+1).natAbs := by simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    _ = _ := valueAbs.trans (natAbs_prod _ _)

/-- The binary seed in the 257 branch. -/
theorem binary_seed {m : ℕ} (hm : Odd m) :
    256^m+1 = ∏ d ∈ m.divisors, fibre 256 d := product_fibres (by decide) hm

/-- The distinguished label supplies exactly the seed prime at base 256. -/
theorem fibre_one {b : ℕ} (hb : 1 < b) : fibre b 1 = b+1 := by
  simpa using (product_fibres hb (show Odd 1 by decide)).symm

/-- Each positive label has a nontrivial fibre. -/
theorem one_lt_fibre {b d : ℕ} (hb : 1 < b) (hd : 0 < d) : 1 < fibre b d := by
  have bound := sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (show 1<2*d by omega) (show b≠1 by omega)
  have nonzero : 0 < (b-1)^(2*d).totient := pow_pos (by omega) _
  exact (show 1 ≤ (b-1)^(2*d).totient by omega).trans_lt bound

/-- Different divisor labels have coprime fibres in a squarefree seed. -/
theorem coprime_fibres {b m d e : ℕ} (hb : 1 < b) (hm : Odd m)
    (hs : Squarefree (b^m+1)) (hd : d ∈ m.divisors) (he : e ∈ m.divisors) (hne : d≠e) :
    Nat.Coprime (fibre b d) (fibre b e) := by
  apply Nat.coprime_of_squarefree_mul
  apply Squarefree.squarefree_of_dvd _ hs
  rw [product_fibres hb hm, ← Finset.prod_pair (f := fibre b) hne]
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.insert_subset hd (Finset.singleton_subset_iff.mpr he)

/-- Every prime in the seed has exactly one divisor label. -/
theorem unique_fibre {b m p : ℕ} (hb : 1 < b) (hm : Odd m) (hs : Squarefree (b^m+1))
    (hp : p.Prime) (hdiv : p ∣ b^m+1) : ∃! d, d ∈ m.divisors ∧ p ∣ fibre b d := by
  rw [product_fibres hb hm] at hdiv
  obtain ⟨d,hd,pd⟩ := (hp.prime.dvd_finsetProd_iff (fibre b)).mp hdiv
  refine ⟨d,⟨hd,pd⟩,?_⟩
  rintro e ⟨he,pe⟩
  by_contra ne
  exact hp.not_dvd_one ((coprime_fibres hb hm hs he hd ne).gcd_eq_one ▸ Nat.dvd_gcd pe pd)

/-- Under squarefreeness every odd prime of a fibre has its exact order,
not only the representative supplied by `divisor_order_witness`. -/
theorem order_of_fibre_prime {b m d p : ℕ} (hb : 1 < b) (hm : Odd m)
    (hs : Squarefree (b^m+1)) (hd : d ∈ m.divisors) (hp : p.Prime) (hp2 : p≠2)
    (hf : p ∣ fibre b d) : orderOf (b : ZMod p) = 2*d := by
  have : Fact p.Prime := ⟨hp⟩
  have dd := Nat.dvd_of_mem_divisors hd
  have od := Odd.of_dvd_nat hm dd
  have dp := Nat.pos_of_mem_divisors hd
  have pd : p ∣ b^d+1 := by
    rw [product_fibres hb od]
    exact hf.trans (Finset.dvd_prod_of_mem (fibre b) (Nat.mem_divisors.mpr ⟨dvd_refl _,dp.ne'⟩))
  have away : ¬p∣2*d := by
    intro bad
    rcases hp.dvd_mul.mp bad with h | ⟨k,h⟩
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · have kd : k∣d := by rw [h]; exact dvd_mul_left k p
      have ok := Odd.of_dvd_nat od kd
      have kp : 0 < k := by by_contra! small; simp [Nat.eq_zero_of_le_zero small] at h; omega
      have less : k < d := by rw [h]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt kp
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr pd
      push_cast at z
      rw [h,Nat.mul_comm p k,pow_mul,ZMod.pow_card] at z
      have pk : p ∣ b^k+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact z)
      rw [product_fibres hb ok] at pk
      obtain ⟨e,he,pe⟩ := (hp.prime.dvd_finsetProd_iff (fibre b)).mp pk
      have em : e ∈ m.divisors := Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors he).trans (kd.trans dd),(Nat.mem_divisors.mp hd).2⟩
      have ne : e≠d := (lt_of_le_of_lt (Nat.divisor_le he) less).ne
      exact hp.not_dvd_one ((coprime_fibres hb hm hs em hd ne).gcd_eq_one ▸ Nat.dvd_gcd pe hf)
  have : NeZero ((2*d:ℕ):ZMod p) := ⟨fun h => away ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  let f := (cyclotomic (2*d) ℤ).eval (b:ℤ)
  have pi : (p:ℤ) ∣ f := Int.natAbs_dvd_natAbs.mp (by simpa [fibre, f] using hf)
  have root : (cyclotomic (2*d) (ZMod p)).IsRoot (b:ZMod p) := by
    change (cyclotomic (2*d) (ZMod p)).eval (b:ZMod p)=0
    have changeRing := cyclotomic.eval_apply (b:ℤ) (2*d) (Int.castRingHom (ZMod p))
    simpa [f] using changeRing.trans (show (f:ZMod p)=0 from (ZMod.intCast_zmod_eq_zero_iff_dvd f p).mpr pi)
  exact (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm

theorem dvd_fibre_iff_order {b m d p : ℕ} (hb : 1 < b) (hm : Odd m)
    (hs : Squarefree (b^m+1)) (hd : d ∈ m.divisors) (hp : p.Prime) (hp2 : p≠2)
    (hseed : p ∣ b^m+1) : p ∣ fibre b d ↔ orderOf (b : ZMod p) = 2*d := by
  refine ⟨order_of_fibre_prime hb hm hs hd hp hp2,?_⟩
  intro h
  obtain ⟨e,⟨he,pe⟩,_⟩ := unique_fibre hb hm hs hp hseed
  have eqn := (order_of_fibre_prime hb hm hs he hp hp2 pe).symm.trans h
  have eq : e=d := by omega
  simpa [eq] using pe

end BinaryFibreFactorization
end

section
/- This module integrates the checked squarefree Möbius envelope with radical
substitution. Its only local dependency is the original binary-fibre factorization. -/

namespace BinaryFibreFactorization
open Finset Polynomial UniqueFactorizationMonoid

/-- Substitution by `X^k` raises the index by `k` when `k` has no new prime factors. -/
theorem expand_cyclotomic_of_prime_support (R : Type*) [CommRing R] (n k : ℕ)
    (hk : 0 < k) (support : ∀ p : ℕ, p.Prime → p∣k → p∣n) :
    expand R k (cyclotomic n R) = cyclotomic (n*k) R := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases one : k=1
    · simp [one]
    obtain ⟨p,hp,pk⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨v,hv⟩ := pk
    have vp : 0 < v := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hv
      omega
    have small : v < k := by rw [hv]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt vp
    have vk : v∣k := by rw [hv]; exact dvd_mul_left v p
    have pn : p∣n := support p hp ⟨v,hv⟩
    calc
      expand R k (cyclotomic n R) = expand R p (expand R v (cyclotomic n R)) := by
        rw [hv,expand_mul]
      _ = expand R p (cyclotomic (n*v) R) := by
        rw [ih v small vp (fun q hq qv => support q hq (qv.trans vk))]
      _ = cyclotomic ((n*v)*p) R := cyclotomic_expand_eq_cyclotomic hp
        (dvd_mul_of_dvd_left pn v) R
      _ = cyclotomic (n*k) R := by rw [hv]; congr 1; ring

/-- The full polynomial substitution for the binary divisor fibre, over every commutative ring. -/
theorem cyclotomic_double_radical (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    cyclotomic (2*d) R = expand R (d/radical d) (cyclotomic (2*radical d) R) := by
  let r := radical d
  let k := d/r
  have rd : r∣d := radical_dvd_self
  have factor : r*k=d := by change r*(d/r)=d; rw [Nat.mul_comm, Nat.div_mul_cancel rd]
  have kp : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at factor
    omega
  have kd : k∣d := by rw [←factor]; exact dvd_mul_left k r
  have support (p : ℕ) (hp : p.Prime) (pk : p∣k) : p∣2*r := by
    have pr : p∣r := by
      change p ∣ radical d
      rw [Nat.radical_eq_prod_primeFactors]
      exact Finset.dvd_prod_of_mem (fun q : ℕ => q) (Nat.mem_primeFactors.mpr ⟨hp,pk.trans kd,hd.ne'⟩)
    exact pr.trans (dvd_mul_left r 2)
  change cyclotomic (2*d) R = expand R k (cyclotomic (2*r) R)
  rw [expand_cyclotomic_of_prime_support R (2*r) k kp support, Nat.mul_assoc, factor]

/-- At every natural base, evaluation at label `d` equals the radical label evaluated
at the powered base. In particular this applies to all odd nonsquarefree labels. -/
theorem fibre_radical (b : ℕ) {d : ℕ} (hd : 0 < d) :
    fibre b d = fibre (b^(d/radical d)) (radical d) := by
  unfold fibre
  rw [cyclotomic_double_radical ℤ hd, expand_eval, Nat.cast_pow]

/-- Normalization by the leading power commutes with radical substitution at odd labels. -/
theorem normalized_fibre_radical (b : ℕ) {d : ℕ} (odd : Odd d) :
    (fibre b d : ℚ) / (b:ℚ)^d.totient =
      (fibre (b^(d/radical d)) (radical d) : ℚ) /
        ((b^(d/radical d):ℕ):ℚ)^(radical d).totient := by
  have hd : 0 < d := by obtain ⟨k,hk⟩ := odd; omega
  have oddRad : Odd (radical d) := Odd.of_dvd_nat odd radical_dvd_self
  have degree := congrArg Polynomial.natDegree (cyclotomic_double_radical ℤ hd)
  simp only [natDegree_expand,natDegree_cyclotomic,Nat.totient_two_mul_of_odd odd,
    Nat.totient_two_mul_of_odd oddRad] at degree
  have deg : d.totient = d/radical d * (radical d).totient := degree.trans (Nat.mul_comm ..)
  rw [fibre_radical b hd, deg, Nat.cast_pow, pow_mul]

/-- The same evaluation formula using just the finite product of distinct primes. -/
theorem fibre_primeFactors_prod (b : ℕ) {d : ℕ} (hd : 0 < d) :
    fibre b d = fibre (b^(d/(∏ p ∈ d.primeFactors, p))) (∏ p ∈ d.primeFactors, p) := by
  simpa only [Nat.radical_eq_prod_primeFactors] using fibre_radical b hd

/-- When `d` is nonsquarefree, its radical quotient is at least the stated lower
bound on prime divisors of `d`. The assignment's threshold is `L = 5`. -/
theorem le_radical_quotient {d L : ℕ} (hd : 0 < d) (hs : ¬Squarefree d)
    (low : ∀ p : ℕ, p.Prime → p∣d → L ≤ p) : L ≤ d/radical d := by
  let k := d/radical d
  have factor : k*radical d=d := Nat.div_mul_cancel radical_dvd_self
  have kp : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at factor
    omega
  have ne : k≠1 := by
    intro one
    rw [one,one_mul] at factor
    exact hs (factor ▸ squarefree_radical)
  obtain ⟨p,hp,pk⟩ := Nat.exists_prime_and_dvd ne
  have kd : k∣d := by rw [←factor]; exact dvd_mul_right k (radical d)
  exact (low p hp (pk.trans kd)).trans (Nat.le_of_dvd kp pk)

end BinaryFibreFactorization


namespace FibreEnvelope
open Finset ArithmeticFunction

/-- Normalize the factorization of every divisor layer of X^m+1 and invert
on divisors. The result is directly in the small parameter 1/X. -/
theorem normalized_fibre {X : ℚ} (positive : 0 < X) {m : ℕ} (hm : 0 < m)
    (F : ℕ → ℚ) (nz : ∀d,0 < d → F d≠0)
    (layers : ∀d,0 < d → d∣m → (∏t∈d.divisors,F t)=X^d+1) :
    F m/X^m.totient =
      ∏t∈m.divisors,(1+(1/X)^t)^ArithmeticFunction.moebius (m/t) := by
  let norm (t : ℕ) := F t/X^t.totient
  let mass (t : ℕ) := 1+(1/X)^t
  let S : Set ℕ := {d | d∣m}
  have down (a b : ℕ) (div : a∣b) (inS : b∈S) : a∈S := div.trans inS
  have good (d : ℕ) (hd : 0 < d) (inS : d∈S) :
      (∏t∈d.divisors,norm t)=mass d := by
    dsimp only [norm,mass]
    rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Nat.sum_totient,layers d hd inS]
    rw [div_pow,one_pow]
    field_simp [positive.ne']
  have fnz (t : ℕ) (ht : 0 < t) : norm t≠0 := div_ne_zero (nz t ht) (pow_ne_zero _ positive.ne')
  have mnz (t : ℕ) (_ : 0 < t) : mass t≠0 := by dsimp [mass]; positivity
  have eq := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero S down fnz mnz).mp good m hm (dvd_refl m)
  rw [Nat.prod_divisorsAntidiagonal' (fun i j => mass j ^ ArithmeticFunction.moebius i)] at eq
  exact eq.symm

end FibreEnvelope

namespace FibreEnvelope
open BinaryFibreFactorization
/-- The normalized actual cyclotomic value at any odd index is a signed
product of factors with reciprocal powers of the integer base. -/
theorem normalized_cyclotomic {b m : ℕ} (hb : 1 < b) (hm : Odd m) :
    (fibre b m : ℚ)/(b:ℚ)^m.totient =
      ∏ t ∈ m.divisors, (1+(1/(b:ℚ))^t)^ArithmeticFunction.moebius (m/t) := by
  have pos : 0 < m := by obtain ⟨k,h⟩ := hm; omega
  apply normalized_fibre (by exact_mod_cast (show 0 < b by omega)) pos
      (fun d => (fibre b d : ℚ))
  · intro d hd
    exact_mod_cast (show fibre b d ≠ 0 from (by have := one_lt_fibre hb hd; omega))
  · intro d hd div
    exact_mod_cast (product_fibres hb (Odd.of_dvd_nat hm div)).symm

end FibreEnvelope

namespace FibreEnvelope
open Finset

/-- A product of factors 1+t and their reciprocals lies between 1-s and
1/(1-s), where s is the sum of the nonnegative perturbations. -/
theorem signed_product {ι : Type*} (S : Finset ι) (t f : ι → ℚ)
    (nonneg : ∀i∈S,0 ≤ t i)
    (forms : ∀i∈S,f i=1+t i ∨ f i=(1+t i)⁻¹)
    (small : (∑i∈S,t i)<1) :
    1-(∑i∈S,t i) ≤ ∏i∈S,f i ∧ (∏i∈S,f i)≤1/(1-∑i∈S,t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi] at small ⊢
    rw [prod_insert hi]
    have x := nonneg i (mem_insert_self ..)
    have z := sum_nonneg (s:=S) (f:=t) (fun j hj => nonneg j (mem_insert_of_mem hj))
    have h := ih (fun j hj => nonneg j (mem_insert_of_mem hj))
      (fun j hj => forms j (mem_insert_of_mem hj)) (by linarith)
    have unit : 0<1+t i := by linarith
    have lo : 1-t i ≤ f i := by
      rcases forms i (mem_insert_self ..) with eq|eq
      · rw [eq]; linarith
      · rw [eq,←one_div,le_div_iff₀ unit]; nlinarith [sq_nonneg (t i)]
    have upper : f i ≤ 1+t i := by
      rcases forms i (mem_insert_self ..) with eq|eq
      · exact eq.le
      · rw [eq,←one_div,div_le_iff₀ unit]; nlinarith [sq_nonneg (t i)]
    have posprod : 0≤∏j∈S,f j := by linarith [h.1]
    constructor
    · have cmp := mul_le_mul lo h.1 (by linarith) (by linarith : 0 ≤ f i)
      nlinarith [mul_nonneg x z]
    · apply (le_div_iff₀ (by linarith)).mpr
      have cmp := mul_le_mul_of_nonneg_right upper posprod
      have top := (le_div_iff₀ (by linarith)).mp h.2
      calc (f i*(∏j∈S,f j))*(1-(t i+∑j∈S,t j)) ≤
              ((1+t i)*(∏j∈S,f j))*(1-(t i+∑j∈S,t j)) :=
                mul_le_mul_of_nonneg_right cmp (by linarith)
           _ ≤ (∏j∈S,f j)*(1-∑j∈S,t j) := by
              have loss : (1+t i)*(1-(t i+∑j∈S,t j))≤1-∑j∈S,t j := by
                nlinarith [sq_nonneg (t i),mul_nonneg x z]
              nlinarith [mul_le_mul_of_nonneg_left loss posprod]
           _ ≤ 1 := top


/-- A finite selection of powers from y^b onward obeys the full geometric tail bound. -/
theorem sparse_tail (T : Finset ℕ) (b : ℕ) (above : ∀t∈T,b ≤ t)
    {y : ℚ} (pos : 0 ≤ y) (small : y<1) :
    (∑t∈T,y^t) ≤ y^b/(1-y) := by
  let stop := b+T.sup id+1
  have sub : T⊆Ico b stop := by
    intro t ht
    have high : t ≤ T.sup id := Finset.le_sup (f:=id) ht
    exact mem_Ico.mpr ⟨above t ht,by dsimp [stop]; omega⟩
  have cmp := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => y^t) sub
    (fun t _ _ => pow_nonneg pos t)
  have geom := geom_sum_Ico_mul_neg y (m:=b) (n:=stop) (by dsimp [stop]; omega)
  apply cmp.trans
  apply (le_div_iff₀ (by linarith)).mpr
  rw [geom]
  linarith [pow_nonneg pos stop]

/-- Bracket any signed cyclotomic tail starting at exponent b. -/
theorem sparse_signed_product (T : Finset ℕ) (b : ℕ) (above : ∀t∈T,b ≤ t)
    {y : ℚ} (pos : 0 ≤ y) (small : y<1) (budget : y^b/(1-y)<1)
    (f : ℕ → ℚ) (signs : ∀t∈T, f t=1+y^t ∨ f t=(1+y^t)⁻¹) :
    1-y^b/(1-y) ≤ ∏t∈T,f t ∧ (∏t∈T,f t)≤1/(1-y^b/(1-y)) := by
  have mass := sparse_tail T b above pos small
  have bracket := signed_product T (fun t => y^t) f (fun t _ => pow_nonneg pos t) signs (mass.trans_lt budget)
  exact ⟨(by linarith : 1-y^b/(1-y)≤1-∑t∈T,y^t).trans bracket.1,
    bracket.2.trans (one_div_le_one_div_of_le (by linarith) (by linarith))⟩



/-- In an odd-support cyclotomic factor the first postconstant divisor has
positive Möbius sign. It dominates every subsequent signed factor. -/
theorem odd_mobius_mass (T : Finset ℕ) (l : ℕ) (hl : l∈T) (five : 5 ≤ l)
    (least : ∀t∈T,l ≤ t) (f : ℕ → ℚ) {y : ℚ} (pos : 0 < y) (small : y≤1/256)
    (forms : ∀t∈T,f t=1+y^t ∨ f t=(1+y^t)⁻¹) (lead : f l=1+y^l) :
    1+y-3*y^5 ≤ (1+y)/(∏t∈T,f t) ∧ (1+y)/(∏t∈T,f t)<1+y := by
  have y1 : y<1 := by linarith
  have yd : 0<1-y := by linarith
  have z0 : 0 < y^l := pow_pos pos _
  have z1 : y^l≤1 := pow_le_one₀ pos.le y1.le
  have half : y^(l+1)/(1-y)<1 := by
    rw [div_lt_iff₀ yd,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right z1 pos.le]
  have high (t : ℕ) (ht : t∈T.erase l) : l+1 ≤ t := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ht
    have := least t mem
    omega
  have tail := sparse_signed_product (T.erase l) (l+1) high pos.le y1 half f
    (fun t ht => forms t (Finset.mem_of_mem_erase ht))
  have big : 1<∏t∈T,f t := by
    rw [← Finset.mul_prod_erase T f hl,lead]
    have coeff : 1 < (1+y^l)*(1-y^(l+1)/(1-y)) := by
      rw [pow_succ]
      field_simp [yd.ne']
      have yz : y^l*y ≤ y := by simpa using mul_le_mul_of_nonneg_right z1 pos.le
      nlinarith [mul_pos z0 (show 0<1-2*y-y^l*y by linarith)]
    exact coeff.trans_le (mul_le_mul_of_nonneg_left tail.1 (by linarith))
  have yfive : y^5 ≤ y := by
    calc y^5 = y^4*y := by ring
         _ ≤ 1*y := mul_le_mul_of_nonneg_right (pow_le_one₀ pos.le y1.le) pos.le
         _ = y := one_mul _
  have b5 : y^5/(1-y)<1 := (div_lt_iff₀ yd).mpr (by linarith)
  have all := sparse_signed_product T 5 (fun t ht => five.trans (least t ht)) pos.le y1 b5 f forms
  have recBound : (1-y^5/(1-y))≤1/(∏t∈T,f t) := by
    apply (le_div_iff₀ (by linarith)).mpr
    have le := (le_div_iff₀ (show 0<1-y^5/(1-y) by linarith)).mp all.2
    linarith only [le, mul_comm (∏t∈T,f t) (1-y^5/(1-y))]
  constructor
  · have lower : 1+y-3*y^5 ≤ (1+y)*(1-y^5/(1-y)) := by
      field_simp [yd.ne']
      nlinarith [mul_nonneg (pow_nonneg pos.le 5) (show 0≤2-4*y by linarith)]
    have b := mul_le_mul_of_nonneg_left recBound (show 0≤1+y by linarith)
    simpa [div_eq_mul_inv] using lower.trans b
  · apply (div_lt_iff₀ (by linarith)).mpr
    nlinarith [mul_pos (show 0<1+y by linarith) (sub_pos.mpr big)]


/-- Inverting all signs converts the even-support normalized factor to the
odd-sign estimate, and also gives a strict lower bound of one. -/
theorem even_mobius_mass (T : Finset ℕ) (l : ℕ) (hl : l ∈ T) (five : 5 ≤ l)
    (least : ∀ t ∈ T, l ≤ t) (f : ℕ → ℚ) {y : ℚ} (pos : 0 < y) (small : y ≤ 1/256)
    (forms : ∀ t ∈ T, f t = 1+y^t ∨ f t = (1+y^t)⁻¹) (lead : f l = (1+y^l)⁻¹) :
    1 < (1+y)*(∏ t ∈ T, f t) ∧ (1+y)*(∏ t ∈ T, f t) < 1+y := by
  have invForms (t : ℕ) (ht : t ∈ T) :
      (f t)⁻¹ = 1+y^t ∨ (f t)⁻¹ = (1+y^t)⁻¹ := by
    rcases forms t ht with h | h
    · exact Or.inr (congrArg Inv.inv h)
    · exact Or.inl (by simp [h])
  have bounds := odd_mobius_mass T l hl five least (fun t => (f t)⁻¹) pos small
    invForms (by simp [lead])
  simp only [Finset.prod_inv_distrib, div_eq_mul_inv, inv_inv] at bounds
  have power : y^4 ≤ (1/256 : ℚ)^4 := pow_le_pow_left₀ pos.le small 4
  have gap : 0 < y*(1-3*y^4) := mul_pos pos (by norm_num at power; linarith)
  exact ⟨lt_of_lt_of_le (by nlinarith only [gap]) bounds.1, bounds.2⟩


open ArithmeticFunction Finset
/-- Möbius inversion at a squarefree index flips the sign at its least
prime. Every other nonconstant factor meets the signed-tail hypotheses. -/
theorem squarefree_mass_cases {k : ℕ} (hk : 1 < k) (hs : Squarefree k)
    (five : 5 ≤ k.minFac) {y : ℚ} (pos : 0 < y) (small : y ≤ 1/256) :
    let γ := ∏ t ∈ k.divisors, (1+y^t)^ArithmeticFunction.moebius (k/t)
    (ArithmeticFunction.moebius k = -1 → 1+y-3*y^5 ≤ γ⁻¹ ∧ γ⁻¹ < 1+y) ∧
    (ArithmeticFunction.moebius k = 1 → 1 < γ ∧ γ < 1+y) := by
  let T := k.divisors.erase 1
  let f := fun t : ℕ => (1+y^t)^ArithmeticFunction.moebius (k/t)
  have one : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  have lp := Nat.minFac_prime (show k ≠ 1 by omega)
  have ld := Nat.minFac_dvd k
  have lm : k.minFac ∈ T := mem_erase.mpr ⟨lp.ne_one,Nat.mem_divisors.mpr ⟨ld,by omega⟩⟩
  have least (t : ℕ) (ht : t ∈ T) : k.minFac ≤ t := by
    obtain ⟨ne,hd⟩ := mem_erase.mp ht
    have := Nat.pos_of_mem_divisors hd
    exact Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
  have forms (t : ℕ) (ht : t ∈ T) : f t = 1+y^t ∨ f t = (1+y^t)⁻¹ := by
    have div := Nat.dvd_of_mem_divisors (mem_of_mem_erase ht)
    have sq := hs.squarefree_of_dvd (Nat.div_dvd_of_dvd div)
    rcases moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr sq) with h | h
    · exact Or.inl (by simp [f,h])
    · exact Or.inr (by simp [f,h])
  have eq := Nat.div_mul_cancel ld
  have cp := Nat.coprime_of_squarefree_mul (eq.symm ▸ hs)
  have mult := isMultiplicative_moebius.map_mul_of_coprime cp
  rw [eq,moebius_apply_prime lp] at mult
  change (ArithmeticFunction.moebius k = -1 → _ ≤ (∏ t ∈ k.divisors, f t)⁻¹ ∧ _ ) ∧ _
  rw [← Finset.mul_prod_erase k.divisors f one]
  constructor
  · intro sign
    have lead : ArithmeticFunction.moebius (k/k.minFac) = 1 := by omega
    have bounds := odd_mobius_mass T k.minFac lm five least f pos small forms (by simp [f,lead])
    have unit : f 1 = (1+y)⁻¹ := by simp [f,sign]
    rw [unit]
    simpa [div_eq_mul_inv,T,mul_comm] using bounds
  · intro sign
    have lead : ArithmeticFunction.moebius (k/k.minFac) = -1 := by omega
    have bounds := even_mobius_mass T k.minFac lm five least f pos small forms (by simp [f,lead])
    have unit : f 1 = 1+y := by simp [f,sign]
    rw [unit]
    exact bounds

end FibreEnvelope
namespace FibreEnvelope
open BinaryFibreFactorization ArithmeticFunction
/-- Actual positive cyclotomic fibres at large base separate on opposite
sides of 1 according to the Möbius sign of their squarefree index. -/
theorem actual_squarefree_envelope {b k : ℕ} (base : 256 ≤ b) (odd : Odd k)
    (hk : 1 < k) (hs : Squarefree k) (five : 5 ≤ k.minFac) :
    let y : ℚ := 1/(b:ℚ)
    let γ : ℚ := (fibre b k : ℚ)/(b:ℚ)^k.totient
    (ArithmeticFunction.moebius k = -1 → 1+y-3*y^5 ≤ γ⁻¹ ∧ γ⁻¹ < 1+y) ∧
    (ArithmeticFunction.moebius k = 1 → 1 < γ ∧ γ < 1+y) := by
  dsimp only
  rw [normalized_cyclotomic (by omega) odd]
  apply squarefree_mass_cases hk hs five
  · exact one_div_pos.mpr (by exact_mod_cast (show 0 < b by omega))
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast base)
end FibreEnvelope

namespace FibreEnvelope
open BinaryFibreFactorization ArithmeticFunction UniqueFactorizationMonoid

private theorem powered_base_lower {b d : ℕ} (base : 256 ≤ b) (hd : 0 < d) :
    256 ≤ b^(d/radical d) := by
  have positive : 0 < d/radical d := by
    have factor : d/radical d * radical d=d := Nat.div_mul_cancel radical_dvd_self
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at factor
    omega
  exact base.trans (Nat.le_self_pow positive.ne' b)

/-- The Möbius envelopes for the actual fibre at any nontrivial odd label,
including nonsquarefree labels, with the leading power normalized away. -/
theorem actual_radical_envelope {b d : ℕ} (base : 256 ≤ b) (odd : Odd d)
    (hd : 1 < d) (five : 5 ≤ d.minFac) :
    let k := radical d
    let X := b^(d/k)
    let y : ℚ := 1/(X:ℚ)
    let γ : ℚ := (fibre b d : ℚ)/(b:ℚ)^d.totient
    (ArithmeticFunction.moebius k = -1 → 1+y-3*y^5 ≤ γ⁻¹ ∧ γ⁻¹ < 1+y) ∧
    (ArithmeticFunction.moebius k = 1 → 1 < γ ∧ γ < 1+y) := by
  have hk : 1 < radical d := Nat.one_lt_radical_iff.mpr hd
  have prime := Nat.minFac_prime hk.ne'
  have minFive : 5 ≤ (radical d).minFac := five.trans
    (Nat.minFac_le_of_dvd prime.two_le ((Nat.minFac_dvd _).trans radical_dvd_self))
  dsimp only
  rw [normalized_fibre_radical b odd]
  exact actual_squarefree_envelope (powered_base_lower (d:=d) base (by omega))
    (Odd.of_dvd_nat odd radical_dvd_self) hk squarefree_radical minFive

/-- The sign of the deviation from one and the uniform strict upper envelope. -/
theorem actual_radical_sign {b d : ℕ} (base : 256 ≤ b) (odd : Odd d)
    (hd : 1 < d) (five : 5 ≤ d.minFac) :
    let γ : ℚ := (fibre b d : ℚ)/(b:ℚ)^d.totient
    (ArithmeticFunction.moebius (radical d) = -1 → γ < 1) ∧
    (ArithmeticFunction.moebius (radical d) = 1 → 1 < γ) ∧ γ < 257/256 := by
  let X := b^(d/radical d)
  let y : ℚ := 1/(X:ℚ)
  let γ : ℚ := (fibre b d : ℚ)/(b:ℚ)^d.totient
  have Xge : 256 ≤ X := powered_base_lower (d:=d) base (by omega)
  have yp : 0 < y := one_div_pos.mpr (by exact_mod_cast (show 0 < X by omega))
  have small : y ≤ (1/256:ℚ) := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Xge)
  have pow4 := pow_le_pow_left₀ yp.le small 4
  have coefficient : 3*y^4<1 := by norm_num at pow4; linarith
  have tiny : 3*y^5 < y := by
    calc 3*y^5 = 3*y^4*y := by ring
         _ < 1*y := mul_lt_mul_of_pos_right coefficient yp
         _ = y := one_mul y
  obtain ⟨minus,plus⟩ := actual_radical_envelope base odd hd five
  have below (sign : ArithmeticFunction.moebius (radical d) = -1) : γ<1 := by
    have lower : 1+y-3*y^5 ≤ γ⁻¹ := (minus sign).1
    have invBig : 1 < γ⁻¹ := by linarith
    exact (one_lt_inv₀ (inv_pos.mp (lt_trans zero_lt_one invBig))).mp invBig
  have upperPlus (sign : ArithmeticFunction.moebius (radical d) = 1) : γ < 257/256 := by
    have upper : γ < 1+y := (plus sign).2
    linarith
  refine ⟨below,fun sign => (plus sign).1,?_⟩
  rcases moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr
    (squarefree_radical : Squarefree (radical d))) with sign | sign
  · exact upperPlus sign
  · exact (below sign).trans (by norm_num)

theorem gamma_lt_257_div_256 {b d : ℕ} (base : 256 ≤ b) (odd : Odd d)
    (hd : 1 < d) (five : 5 ≤ d.minFac) :
    (fibre b d : ℚ)/(b:ℚ)^d.totient < 257/256 :=
  (actual_radical_sign base odd hd five).2.2

end FibreEnvelope
end

section
/- Supply facts from the published original-balance reduction. -/
namespace OriginalSupply
open Finset
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


end OriginalSupply
open Finset
open OriginalSupply (facts S_sq)

namespace Fixed257CanonicalFibre

/-- Root a fibre at the ordinary primes dividing F and close downwards along
all ordinary prime divisors of each shift. -/
noncomputable def descendants (P : Finset ℕ) (F : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ r∈P, r∣F ∧
    Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) r p)

/- The grouping calculation is adapted from Erdos1052MiddleAllocation.grouped
in checker-991.lean; the root set here is the chosen binary subfactor. -/
private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr

/-- Exact forest cancellation from the original unitary balance. Both charges
are the actual sums of valuations on the canonical descendant set. -/
theorem fibre_product {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    F*(∏p∈T,(p+1)) =
      2^(∑p∈T,(p+1).factorization 2) * 257^(∑p∈T,(p+1).factorization 257) * ∏p∈T,p := by
  classical
  let T := descendants P F
  have sub : T⊆P := Finset.filter_subset _ _
  have posF : F≠0 := fun h => f2 (h ▸ dvd_zero 2)
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift,root,_,_,_,_,_,_⟩ := facts primeP core bal
  have hRoot {p : ℕ} (hp : p∈P) (hd : p∣F) : p∈T :=
    mem_filter.mpr ⟨hp,p,hp,hd,Relation.ReflTransGen.refl⟩
  have hShift {p q : ℕ} (hp : p∈T) (hq : q∈P) (hd : q∣p+1) : q∈T := by
    obtain ⟨hpP,r,hr,hrF,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,hr,hrF,path.tail ⟨hpP,hq,hd⟩⟩
  have hin {q : ℕ} (hq : q∈T) : q∣F ∨ ∃ p∈T,q∣p+1 := by
    obtain ⟨_,r,hr,hrF,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hrF
    | tail prev step => exact Or.inr ⟨_,mem_filter.mpr ⟨step.1,r,hr,hrF,prev⟩,step.2.2⟩
  let X := F * ∏p∈T,(p+1)
  have hprod : ∏p∈T,(p+1) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hX : X≠0 := mul_ne_zero posF hprod
  have supp (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp257 : p≠257) : p∣X ↔ p∈T := by
    constructor
    · intro hd
      rcases hp.dvd_mul.mp hd with d | d
      · exact hRoot (root p hp hp2 (excl hp257) (d.trans divF)) d
      · obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
        exact hShift hr (shift p hp hp2 (excl hp257) r (sub hr) hrd) hrd
    · intro h
      rcases hin h with d | ⟨r,hr,rd⟩
      · exact d.mul_right _
      · exact (rd.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hr)).mul_left F
  have hXdiv : X ∣ (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) :=
    mul_dvd_mul (dvd_mul_of_dvd_left divF _) (prod_dvd_prod_of_subset T P _ sub)
  have hSimple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro hd
    obtain ⟨pr,ne2,nez⟩ := hP p (sub hp)
    exact S_sq primeP core bal pr ne2 (excl nez) ((by simpa only [pow_two] using hd : p*p∣X).trans hXdiv)
  have hgroup := grouped hX (fun p hp => hP p (sub hp)) supp hSimple
  have valuation (q : ℕ) (nq : ¬q∣F) : X.factorization q=∑p∈T,(p+1).factorization q := by
    dsimp only [X]
    rw [Nat.factorization_mul posF hprod,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nq,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),zero_add]
  rw [valuation 2 f2,valuation 257 f257] at hgroup
  exact hgroup

theorem euler_mass {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    (∏p∈T,((p:ℚ)+1)/(p:ℚ)) =
      (2:ℚ)^(∑p∈T,(p+1).factorization 2) * (257:ℚ)^(∑p∈T,(p+1).factorization 257) / F := by
  classical
  let T := descendants P F
  have hn := fibre_product hP bal divF f2 f257
  have eq := congrArg (fun n : ℕ => (n:ℚ)) hn
  have fp : (F:ℚ)≠0 := by exact_mod_cast (show F≠0 from fun h => f2 (h ▸ dvd_zero 2))
  have sub : T⊆P := Finset.filter_subset _ _
  have den : (∏p∈T,(p:ℚ))≠0 :=
    prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (hP p (sub hp)).1.ne_zero)
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = _
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff den fp).mpr
  push_cast at eq
  simpa only [mul_comm (F:ℚ)] using eq

private theorem unique_root {α : Type*} {R : α → α → Prop}
    (one : ∀ {x y z}, R x z → R y z → x=y)
    {r s : α} (rseed : ∀ x, ¬ R x r) (sseed : ∀ x, ¬ R x s)
    {p : α} (A : Relation.ReflTransGen R r p) (B : Relation.ReflTransGen R s p) : r=s := by
  induction A with
  | refl =>
    cases B with
    | refl => rfl
    | tail _ edge => exact (rseed _ edge).elim
  | tail _ edge ih =>
    cases B with
    | refl => exact (sseed _ edge).elim
    | tail prev edge' =>
      obtain rfl := one edge edge'
      exact ih prev

/-- Coprime factors of the binary seed give genuinely disjoint canonical
fibres: an ordinary vertex has a unique parent, and a binary root has none. -/
theorem disjoint {a e F G : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (dF : F∣2^a+1) (dG : G∣2^a+1) (cop : Nat.Coprime F G) :
    Disjoint (descendants P F) (descendants P G) := by
  classical
  let R := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have excl {p : ℕ} (hp : p∈P) : p∉({257}:Finset ℕ) := by simpa using (hP p hp).2.2
  obtain ⟨_,_,owned,noParent,_,_,_,_⟩ := facts primeP core bal
  have one {x y z : ℕ} (X : R x z) (Y : R y z) : x=y :=
    owned z (hP z X.2.1).1 (hP z X.2.1).2.1 (excl X.2.1) x X.1 y Y.1 X.2.2 Y.2.2
  have noroot {r : ℕ} (inP : r∈P) (root : r∣2^a+1) (x : ℕ) (edge : R x r) : False :=
    noParent r (hP r inP).1 (hP r inP).2.1 (excl inP) root x edge.1 edge.2.2
  apply Finset.disjoint_left.mpr
  intro p hF hG
  obtain ⟨_,r,hr,rf,pathF⟩ := Finset.mem_filter.mp hF
  obtain ⟨_,s,hs,sg,pathG⟩ := Finset.mem_filter.mp hG
  have same : r=s := unique_root (R:=R) one (noroot hr (rf.trans dF))
    (noroot hs (sg.trans dG)) pathF pathG
  subst s
  have common := Nat.dvd_gcd rf sg
  rw [cop.gcd_eq_one] at common
  exact (hP r hr).1.not_dvd_one common


/-- Normalize a binary root factor by the chosen dyadic degree D. -/
theorem normalized_mass {a e F : ℕ} {P : Finset ℕ} (D : ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    let C := ∑p∈T,(p+1).factorization 257
    ∃ b : ℤ, (∏p∈T,((p:ℚ)+1)/(p:ℚ)) =
      (2:ℚ)^b*(257/256:ℚ)^C/((F:ℚ)/2^D) := by
  let T := descendants P F
  let S := ∑p∈T,(p+1).factorization 2
  let C := ∑p∈T,(p+1).factorization 257
  refine ⟨((S+8*C:ℕ):ℤ)-(D:ℤ), ?_⟩
  have mass := euler_mass hP bal divF f2 f257
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = (2:ℚ)^(((S+8*C:ℕ):ℤ)-(D:ℤ))*(257/256:ℚ)^C/((F:ℚ)/2^D)
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = (2:ℚ)^S*257^C/F at mass
  rw [mass,zpow_natCast_sub_natCast₀ (by norm_num : (2:ℚ)≠0),pow_add,pow_mul,
    show (2:ℚ)^8=256 by norm_num,div_pow]
  field_simp


private def factor (p : ℕ) : ℚ := ((p:ℚ)+1)/p

private theorem factor_gt {p : ℕ} (hp : p.Prime) : 1 < factor p := by
  have pos : (0:ℚ) < p := by exact_mod_cast hp.pos
  change 1 < ((p:ℚ)+1)/p
  rw [lt_div_iff₀ pos]
  linarith

theorem mass_gt_one {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) (nontrivial : 1 < F) :
    1 < ∏p∈descendants P F, ((p:ℚ)+1)/(p:ℚ) := by
  classical
  let T := descendants P F
  have sub : T⊆P := Finset.filter_subset _ _
  have nonempty : T.Nonempty := by
    by_contra! h
    have eq := fibre_product hP bal divF f2 f257
    change T=∅ at h
    change F*(∏p∈T,(p+1)) =
      2^(∑p∈T,(p+1).factorization 2) * 257^(∑p∈T,(p+1).factorization 257) * ∏p∈T,p at eq
    simp [h] at eq
    omega
  obtain ⟨q,hq⟩ := nonempty
  have unit : ∀p∈T, 1 < factor p := fun p hp => factor_gt (hP p (sub hp)).1
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=factor) (singleton_subset_iff.mpr hq)
    (fun p _ => by unfold factor; positivity) (fun p hp _ => (unit p hp).le)
  rw [Finset.prod_singleton] at cmp
  exact (unit q hq).trans_le cmp

private theorem full_mass {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ∏p∈P,factor p < 2 := by
  let A : ℚ := (2:ℚ)^a
  let C : ℚ := (257:ℚ)^e
  have Ecast : (A+1)*(1+C)*(∏p∈P,((p:ℚ)+1)) = 2*A*C*(∏p∈P,(p:ℚ)) := by
    simpa only [A,C,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_prod,pow_succ',mul_assoc] using congrArg (fun z : ℕ => (z:ℚ)) E
  have hPnz : ∏p∈P,(p:ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hP p hp).ne_zero
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < (A+1)*(1+C) := by positivity
  have weighted : (A+1)*(1+C)*(∏p∈P,factor p) = 2*A*C := by
    simp only [factor,Finset.prod_div_distrib]
    rw [← mul_div_assoc, div_eq_iff hPnz]
    exact Ecast
  apply (mul_lt_mul_iff_left₀ hc).mp
  rw [mul_comm (∏ p∈P, factor p), weighted]
  nlinarith

theorem pair_mass_lt_two {a e F G : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (dF : F∣2^a+1) (dG : G∣2^a+1) (cop : Nat.Coprime F G) :
    (∏p∈descendants P F,((p:ℚ)+1)/(p:ℚ)) * (∏p∈descendants P G,((p:ℚ)+1)/(p:ℚ)) < 2 := by
  classical
  change (∏p∈descendants P F,factor p) * (∏p∈descendants P G,factor p) < 2
  rw [← Finset.prod_union (disjoint hP bal dF dG cop)]
  have sub : descendants P F ∪ descendants P G ⊆ P :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=factor) sub
    (fun p _ => by unfold factor; positivity)
    (fun p hp _ => (factor_gt (hP p hp).1).le)
  exact cmp.trans_lt (full_mass (fun p hp => (hP p hp).1) bal)


/-- All ordinary shifts together spend exactly the repeat exponent less the seed charge. -/
theorem all_charge {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0 < e) (seed : (2^a+1).factorization 257=1) :
    1+∑p∈P,(p+1).factorization 257=e := by
  have nz : ¬257∣1+257^e := by
    rw [add_comm,Nat.dvd_add_right (dvd_pow_self 257 he.ne')]
    decide
  have hprod : ∏p∈P,(p+1) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hplain : ∏p∈P,p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have no : 257∉P := fun hp => (hP 257 hp).2.2 rfl
  have eq := congrArg (fun z : ℕ => z.factorization 257) bal
  change ((2^a+1)*(1+257^e)*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*(1+257^e)≠0) hprod,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^a+1≠0) (by positivity : 1+257^e≠0),Finsupp.add_apply,
    seed,Nat.factorization_eq_zero_of_not_dvd nz,Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity : 2^(a+1)*257^e≠0) hplain,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^(a+1)≠0) (by positivity : 257^e≠0),Finsupp.add_apply,
    fact_pow_apply Nat.prime_two,fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hP p hp).1) 257,if_neg no] at eq
  simpa using eq

/-- Any finite family of pairwise coprime divisorial subfactors spends no
more than the ordinary shifts in total, even when some factors equal one. -/
theorem family_charge {a e : ℕ} {P I : Finset ℕ} (F : ℕ → ℕ)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0 < e) (seed : (2^a+1).factorization 257=1)
    (dF : ∀ i∈I,F i∣2^a+1) (cp : ∀ i∈I, ∀ j∈I,i≠j → Nat.Coprime (F i) (F j)) :
    1+(∑i∈I, ∑p∈descendants P (F i),(p+1).factorization 257) ≤ e := by
  classical
  have dj : (I : Set ℕ).PairwiseDisjoint (fun i => descendants P (F i)) :=
    fun i hi j hj ne => disjoint hP bal (dF i hi) (dF j hj) (cp i hi j hj ne)
  have sub : (I.biUnion (fun i => descendants P (F i))) ⊆ P := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.filter_subset _ _) hi
  rw [← Finset.sum_biUnion dj]
  have cmp := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 257)
    sub (fun _ _ _ => Nat.zero_le _)
  have total := all_charge hP bal he seed
  omega


end Fixed257CanonicalFibre

namespace Fixed257FibreChargeCount
open Finset

/-- A prime-index fibre cannot spend precisely one charge if its mass is below 257/256. -/
theorem compensate {γ M : ℚ} {b : ℤ} {C : ℕ} (positive : 0 < C)
    (glo : 256/257 < γ) (ghi : γ<1) (lo : 1 < M) (hi : M<257/256)
    (eq : M=(2:ℚ)^b*(257/256)^C/γ) : 2 ≤ C := by
  by_contra! h
  have one : C=1 := by omega
  rw [one,pow_one] at eq
  have gp : 0<γ := by linarith
  have cross := (eq_div_iff (ne_of_gt gp)).mp eq
  by_cases bh : 0 ≤ b
  · have hpow : (1:ℚ)≤2^b := one_le_zpow₀ (by norm_num) bh
    have hmul := mul_lt_mul_of_pos_left ghi (by linarith : 0 < M)
    linarith
  · have hpow := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show b≤-1 by omega)
    norm_num at hpow
    have hmul := mul_lt_mul_of_pos_right lo gp
    linarith

/-- One uncharged fibre leaves strictly less than 257/256 Euler mass for any other fibre. -/
theorem small_other {U M : ℚ} (high : 2/(257/256:ℚ) < U) (pair : U*M≤2) :
    M<257/256 := by
  by_contra! h
  have up : 0 < U := by linarith
  have := mul_le_mul_of_nonneg_left h up.le
  linarith

/-- A unique empty charge is paid for by any one fibre with at least two
charges. All other fibres contribute at least one. -/
theorem count {F : Finset ℕ} {C : ℕ → ℕ}
    (unique : ∀ z∈F, ∀ y∈F, C z=0 → C y=0 → z=y)
    (extra : ∀ z∈F, C z=0 → ∃ q∈F, 2 ≤ C q) : F.card≤∑ d∈F,C d := by
  have positive_count (S : Finset ℕ) (h : ∀ d∈S, 1 ≤ C d) : S.card≤∑d∈S,C d := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum h
  by_cases zero : ∃ z∈F, C z=0
  · obtain ⟨z,hz,cz⟩ := zero
    obtain ⟨q,hq,cq⟩ := extra z hz cz
    have qz : q≠z := by rintro rfl; omega
    have qe : q∈F.erase z := mem_erase.mpr ⟨qz,hq⟩
    have rem := positive_count ((F.erase z).erase q) (by
      intro d hd
      obtain ⟨dz,hF⟩ := mem_erase.mp (mem_erase.mp hd).2
      by_contra! h
      exact dz (unique d hF z hz (by omega) cz))
    have cards₁ := Finset.card_erase_add_one hz
    have cards₂ := Finset.card_erase_add_one qe
    have sums₁ := Finset.sum_erase_add _ C hz
    have sums₂ := Finset.sum_erase_add _ C qe
    omega
  · exact positive_count F (fun d hd => Nat.one_le_iff_ne_zero.mpr (fun hc => zero ⟨d,hd,hc⟩))

/-- The seed consumes one copy of 257. Nontrivial divisors index the remaining
fibres; pairwise Euler bounds force unique zero and prime-index compensation. -/
theorem divisor_count {m e : ℕ} (hm : m≠0) (C : ℕ → ℕ) (M γ : ℕ → ℚ)
    (budget : 1+∑ d∈m.divisors.erase 1, C d ≤ e)
    (empty_mass : ∀ d∈m.divisors.erase 1, C d=0 → 2/(257/256:ℚ) < M d)
    (pair : ∀ d∈m.divisors.erase 1, ∀ r∈m.divisors.erase 1, d≠r → M d*M r≤2)
    (prime : ∀ r∈m.divisors.erase 1, r.Prime → 0 < C r ∧ 256/257<γ r ∧ γ r<1 ∧
      1 < M r ∧ ∃ b : ℤ, M r=(2:ℚ)^b*(257/256)^(C r)/γ r) : m.divisors.card ≤ e := by
  let F := m.divisors.erase 1
  have small (z) (hz : z∈F) (cz : C z=0) (r) (hr : r∈F) (ne : z≠r) :
      M r<257/256 := small_other (empty_mass z hz cz) (pair z hz r hr ne)
  have index := count (F:=F) (C:=C) (by
    intro z hz y hy cz cy
    by_contra ne
    have a := small z hz cz y hy ne
    have b := empty_mass y hy cy
    linarith) (by
    intro z hz cz
    have m1 : m≠1 := by rintro rfl; simp [F] at hz
    obtain ⟨r,rp,rm⟩ := Nat.exists_prime_and_dvd m1
    have hr : r∈F := mem_erase.mpr ⟨rp.ne_one,Nat.mem_divisors.mpr ⟨rm,hm⟩⟩
    obtain ⟨cp,glo,ghi,lo,b,eq⟩ := prime r hr rp
    have ne : z≠r := by rintro rfl; omega
    exact ⟨r,hr,compensate cp glo ghi lo (small z hz cz r hr ne) eq⟩)
  have card : F.card+1=m.divisors.card := Finset.card_erase_add_one (Nat.one_mem_divisors.mpr hm)
  change 1+∑d∈F,C d ≤ e at budget
  omega

/-- Actual finite disjoint charge labels supply the seed-plus-fibres budget. -/
theorem disjoint_budget (F pool : Finset ℕ) (seed : ℕ) (hs : seed∈pool)
    (credits : ℕ → Finset ℕ) (disj : (F : Set ℕ).PairwiseDisjoint credits)
    (available : ∀ d∈F, credits d ⊆ pool.erase seed) :
    1+∑d∈F,(credits d).card ≤ pool.card := by
  have sub : F.biUnion credits ⊆ pool.erase seed := by
    intro i hi
    obtain ⟨d,hd,hdi⟩ := mem_biUnion.mp hi
    exact available d hd hdi
  have total := Finset.card_le_card sub
  rw [Finset.card_biUnion disj] at total
  have slots := Finset.card_erase_add_one hs
  omega

/-- An uncharged positive-even-support fibre has γ>1. The integer binary
exponent must then be positive, forcing Euler mass above 2/(257/256). -/
theorem high_zero {γ M : ℚ} {b : ℤ} (glo : 1<γ) (ghi : γ<257/256)
    (lo : 1 < M) (eq : M=(2:ℚ)^b/γ) : 2/(257/256:ℚ) < M := by
  have gp : 0<γ := by linarith
  have cross := (eq_div_iff gp.ne').mp eq
  have gain := mul_lt_mul_of_pos_right lo gp
  have bi : 1 ≤ b := by
    by_contra! h
    have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show b≤0 by omega)
    rw [zpow_zero] at p
    linarith
  have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) bi
  rw [zpow_one] at p
  have upper := mul_lt_mul_of_pos_left ghi (by linarith : 0 < M)
  linarith

end Fixed257FibreChargeCount

namespace Fixed257ActualDivisorCount
open Finset BinaryFibreFactorization Fixed257CanonicalFibre

noncomputable def vertices (P : Finset ℕ) (d : ℕ) := descendants P (fibre 256 d)
noncomputable def charge (P : Finset ℕ) (d : ℕ) : ℕ :=
  ∑p∈vertices P d,(p+1).factorization 257
noncomputable def mass (P : Finset ℕ) (d : ℕ) : ℚ :=
  ∏p∈vertices P d, ((p:ℚ)+1)/(p:ℚ)
noncomputable def gamma (d : ℕ) : ℚ := (fibre 256 d : ℚ)/(256:ℚ)^d.totient

private theorem binary_eq (m : ℕ) : 2^(8*m)+1=256^m+1 := by
  rw [pow_mul]
  rfl

private theorem no_two {m : ℕ} (odd : Odd m) : ¬2∣2^(8*m)+1 := by
  have pos := odd.pos
  rw [Nat.dvd_add_right (dvd_pow_self 2 (by omega : 8*m≠0))]
  decide

/-- Ordinary seed factors are simple by the original supply balance.
The stated valuation accounts for the one remaining exceptional odd prime. -/
theorem seed_squarefree {m e : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) : Squarefree (256^m+1) := by
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have simple (p : ℕ) (hp : p∈P) := And.intro (hP p hp).1 (hP p hp).2.1
  obtain ⟨_,_,_,_,sq,_,_,_⟩ := OriginalSupply.facts simple core bal
  rw [←binary_eq]
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases two : p=2
  · subst p
    exact no_two odd ((dvd_mul_right 2 2).trans hd)
  by_cases exceptional : p=257
  · subst p
    have hpow : 257^2 ∣ 2^(8*m)+1 := by simpa [pow_two] using hd
    have val := (hz.pow_dvd_iff_le_factorization (by positivity : 2^(8*m)+1≠0)).mp hpow
    omega
  exact sq p hp two (by simpa using exceptional) hd

/-- For a prime index the normalized factor is determined by the geometric
sum identity. Both strict endpoints follow already at the smallest odd prime. -/
theorem prime_gamma {r : ℕ} (rp : r.Prime) (odd : Odd r) : 256/257 < gamma r ∧ gamma r<1 := by
  have h := binary_seed odd
  rw [rp.divisors,Finset.prod_pair rp.ne_one.symm,fibre_one (by decide : 1<256)] at h
  have eq := congrArg (fun z : ℕ => (z:ℚ)) h
  push_cast at eq
  let X : ℚ := 256^(r-1)
  have deg : r=(r-1)+1 := by have := rp.two_le; omega
  have exponent : (256:ℚ)^r=256*X := by
    calc
      _ = (256:ℚ)^((r-1)+1) := congrArg (fun t : ℕ => (256:ℚ)^t) deg
      _ = _ := pow_succ' ..
  have high : (1:ℚ) < X := one_lt_pow₀ (by norm_num) (by have := rp.two_le; omega)
  change (256:ℚ)^r+1=257*(fibre 256 r:ℚ) at eq
  rw [exponent] at eq
  simp only [gamma,Nat.totient_prime rp]
  change 256/257 < (fibre 256 r:ℚ)/X ∧ (fibre 256 r:ℚ)/X < 1
  constructor
  · apply (lt_div_iff₀ (by linarith : 0 < X)).mpr
    linarith
  · apply (div_lt_iff₀ (by linarith : 0 < X)).mpr
    linarith

/-- Every input except the two sign-specific analytic estimates below follows
from the original balance. The hypotheses concern actual cyclotomic values
and the actual canonical descendants of their prime factors. -/
theorem tau_le {m e : ℕ} {P : Finset ℕ} (odd : Odd m) (he : 0 < e)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1)
    (odd_pays : ∀d∈m.divisors.erase 1, gamma d≤1 → 0 < charge P d)
    (even_upper : ∀d∈m.divisors.erase 1, charge P d=0 → 1 < gamma d → gamma d<257/256) :
    m.divisors.card ≤ e := by
  let I := m.divisors.erase 1
  let F := fibre 256
  have sf := seed_squarefree odd hP bal seed
  have fd (d : ℕ) (hd : d∈I) : F d∣2^(8*m)+1 := by
    rw [binary_eq,binary_seed odd]
    exact Finset.dvd_prod_of_mem F (Finset.mem_of_mem_erase hd)
  have cp (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈I) (ne : i≠j) : Nat.Coprime (F i) (F j) :=
    coprime_fibres (by decide) odd sf (mem_of_mem_erase hi) (mem_of_mem_erase hj) ne
  have f2 (d : ℕ) (hd : d∈I) : ¬2∣F d := fun h => no_two odd (h.trans (fd d hd))
  have f257 (d : ℕ) (hd : d∈I) : ¬257∣F d := by
    have co := coprime_fibres (by decide : 1<256) odd sf (mem_of_mem_erase hd)
      (Nat.one_mem_divisors.mpr odd.pos.ne') (ne_of_mem_erase hd)
    rw [fibre_one (by decide : 1<256)] at co
    exact (by norm_num : Nat.Prime 257).coprime_iff_not_dvd.mp co.symm
  have large (d : ℕ) (hd : d∈I) : 1 < mass P d :=
    mass_gt_one hP bal (fd d hd) (f2 d hd) (f257 d hd)
      (one_lt_fibre (by decide) (Nat.pos_of_mem_divisors (mem_of_mem_erase hd)))
  have form (d : ℕ) (hd : d∈I) :
      ∃ b : ℤ, mass P d=(2:ℚ)^b*(257/256:ℚ)^(charge P d)/gamma d := by
    obtain ⟨b,eq⟩ := normalized_mass (8*d.totient) hP bal (fd d hd) (f2 d hd) (f257 d hd)
    refine ⟨b,?_⟩
    change mass P d=(2:ℚ)^b*(257/256:ℚ)^(charge P d)/((F d:ℚ)/(2:ℚ)^(8*d.totient)) at eq
    rw [pow_mul,show (2:ℚ)^8=256 by norm_num] at eq
    exact eq
  apply Fixed257FibreChargeCount.divisor_count odd.pos.ne' (charge P) (mass P) gamma
  · exact family_charge F hP bal he seed fd cp
  · intro d hd zero
    have above : 1 < gamma d := by
      by_contra! h
      have := odd_pays d hd h
      omega
    obtain ⟨b,eq⟩ := form d hd
    rw [zero,pow_zero,mul_one] at eq
    exact Fixed257FibreChargeCount.high_zero above (even_upper d hd zero above) (large d hd) eq
  · intro d hd r hr ne
    exact (pair_mass_lt_two hP bal (fd d hd) (fd r hr) (cp d hd r hr ne)).le
  · intro r hr rp
    have g := prime_gamma rp (Odd.of_dvd_nat odd (Nat.dvd_of_mem_divisors (mem_of_mem_erase hr)))
    exact ⟨odd_pays r hr g.2.le,g.1,g.2,large r hr,form r hr⟩

end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset
/-- A multiple of three in the odd binary exponent forces 97, whose shift
has a repeated ordinary factor 7. -/
theorem no_three {m e : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p)) : ¬3∣m := by
  rintro ⟨k,hk⟩
  have kd : k∣m := hk ▸ dvd_mul_left k 3
  have ok := Odd.of_dvd_nat odd kd
  have dk : (256^3+1 : ℕ) ∣ (256^3)^k+1 := by
    simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (256^3) 1
  have d97 := (show 97∣(256^3+1:ℕ) by decide).trans dk
  rw [←pow_mul,←hk,←binary_eq] at d97
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have primeP (p : ℕ) (hp : p∈P) := And.intro (hP p hp).1 (hP p hp).2.1
  obtain ⟨_,root,_,_,_,noSq,_,_⟩ := OriginalSupply.facts primeP core bal
  have h97 := root 97 (by norm_num) (by decide) (by decide) d97
  exact noSq 7 (by norm_num) (by decide) (by decide) 97 h97 (by decide)

end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset ArithmeticFunction UniqueFactorizationMonoid

/-- Count using only the two Möbius signs, uniformly for nonsquarefree d
through its radical. The prime-index gamma inequalities are internal. -/
theorem tau_from_signs {m e : ℕ} {P : Finset ℕ} (odd : Odd m) (he : 0 < e)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1)
    (odd_pays : ∀d∈m.divisors.erase 1, ArithmeticFunction.moebius (radical d) = -1 → 0 < charge P d)
    (even_mass : ∀d∈m.divisors.erase 1, ArithmeticFunction.moebius (radical d) = 1 → 1 < gamma d ∧ gamma d<257/256) :
    m.divisors.card ≤ e := by
  have sign (d : ℕ) : ArithmeticFunction.moebius (radical d) = 1 ∨ ArithmeticFunction.moebius (radical d) = -1 := by
    have nz := moebius_ne_zero_iff_squarefree.mpr (squarefree_radical (a:=d))
    rcases moebius_ne_zero_iff_eq_or.mp nz with a|a <;> omega
  apply tau_le odd he hP bal seed
  · intro d hd small
    rcases sign d with a|a
    · exact ((not_lt_of_ge small) (even_mass d hd a).1).elim
    · exact odd_pays d hd a
  · intro d hd zero _
    rcases sign d with a|a
    · exact (even_mass d hd a).2
    · have := odd_pays d hd a
      omega

end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset

/-- Every nontrivial divisor label has smallest prime at least five. -/
theorem label_minFac {m e d : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (hd : d∈m.divisors.erase 1) : 5 ≤ d.minFac := by
  have dp := Nat.minFac_prime (ne_of_mem_erase hd)
  have low := dp.two_le
  have dm := Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)
  have pm := (Nat.minFac_dvd d).trans dm
  have par := Odd.of_dvd_nat odd pm
  obtain ⟨k,hk⟩ := par
  have ne : d.minFac≠3 := fun eq => no_three odd hP bal (eq ▸ pm)
  omega

end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset BinaryFibreFactorization Fixed257CanonicalFibre

/-- A nontrivial actual fibre has Euler mass in (1,2) and its normalized
integer-power law. These are the inputs needed by the odd-sign obstruction. -/
theorem actual_local {m e d : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) (hd : d∈m.divisors.erase 1) :
    1 < mass P d ∧ mass P d<2 ∧ ∃ b : ℤ,
      mass P d=(2:ℚ)^b*(257/256:ℚ)^(charge P d)/gamma d := by
  classical
  have dm := mem_of_mem_erase hd
  let F := fibre 256 d
  have div : F∣2^(8*m)+1 := by
    rw [binary_eq,binary_seed odd]
    exact Finset.dvd_prod_of_mem _ dm
  have c := coprime_fibres (by decide : 1<256) odd (seed_squarefree odd hP bal seed)
    dm (Nat.one_mem_divisors.mpr odd.pos.ne') (ne_of_mem_erase hd)
  rw [fibre_one (by decide : 1<256)] at c
  have nz : ¬257∣F := (by norm_num : Nat.Prime 257).coprime_iff_not_dvd.mp c.symm
  have two : ¬2∣F := fun h => no_two odd (h.trans div)
  have large := mass_gt_one hP bal div two nz (one_lt_fibre (by decide) (Nat.pos_of_mem_divisors dm))
  have unit : descendants P 1=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_,r,hr,rd,_⟩ := mem_filter.mp hp
    exact (hP r hr).1.not_dvd_one rd
  have pair := pair_mass_lt_two (F:=F) (G:=1) hP bal div (one_dvd _) (Nat.coprime_one_right _)
  rw [unit,prod_empty,mul_one] at pair
  obtain ⟨b,eq⟩ := normalized_mass (8*d.totient) hP bal div two nz
  refine ⟨large,pair,b,?_⟩
  change mass P d=(2:ℚ)^b*(257/256:ℚ)^(charge P d)/((F:ℚ)/(2:ℚ)^(8*d.totient)) at eq
  rw [pow_mul,show (2:ℚ)^8=256 by norm_num] at eq
  exact eq

/-- On an uncharged odd-sign fibre, the dyadic multiplier equals one. -/
theorem no_dyadic_gap {M g : ℚ} {b : ℤ} (large : 1 < M) (small : M<2)
    (lo : 1/2 < g) (hi : g<1) (eq : M=(2:ℚ)^b/g) : M=g⁻¹ := by
  have gp : 0 < g := by linarith
  have mp : 0 < M := by linarith
  have cross := (eq_div_iff gp.ne').mp eq
  have a := mul_lt_mul_of_pos_left hi mp
  have h := mul_lt_mul_of_pos_right large gp
  have bzero : b=0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with neg|pos
    · have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show b≤-1 by omega)
      norm_num at p
      linarith
    · have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show 1 ≤ b by omega)
      rw [zpow_one] at p
      linarith
  simpa [bzero,one_div] using eq

end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset ArithmeticFunction UniqueFactorizationMonoid

/-- Every step of the divisor-count bound except the odd-support uncharged
forest obstruction, stated on the true canonical cyclotomic fibres. -/
theorem tau_of_odd_obstruction {m e : ℕ} {P : Finset ℕ} (odd : Odd m) (he : 0 < e)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1)
    (odd_pays : ∀d∈m.divisors.erase 1, ArithmeticFunction.moebius (radical d) = -1 → 0 < charge P d) :
    m.divisors.card ≤ e := by
  apply tau_from_signs odd he hP bal seed odd_pays
  intro d hd sign
  obtain ⟨ne,member⟩ := Finset.mem_erase.mp hd
  have positive := Nat.pos_of_mem_divisors member
  have envelope := FibreEnvelope.actual_radical_sign (b:=256) (by decide)
    (Odd.of_dvd_nat odd (Nat.dvd_of_mem_divisors member)) (by omega : 1 < d)
    (label_minFac odd hP bal hd)
  exact ⟨envelope.2.1 sign,envelope.2.2⟩

end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset ArithmeticFunction UniqueFactorizationMonoid BinaryFibreFactorization

/-- With zero charge the actual odd-sign forest mass equals the inverse
normalized cyclotomic value, throughout its full geometric obstruction window. -/
theorem uncharged_odd_window {m e d : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) (hd : d∈m.divisors.erase 1)
    (neg : ArithmeticFunction.moebius (radical d) = -1) (zero : charge P d=0) :
    let X := 256^(d/radical d)
    let y : ℚ := 1/(X:ℕ)
    1+y-3*y^5 ≤ mass P d ∧ mass P d<1+y := by
  let X : ℕ := 256^(d/radical d)
  let y : ℚ := 1/(X:ℚ)
  have ne := ne_of_mem_erase hd
  have mem := mem_of_mem_erase hd
  have pos := Nat.pos_of_mem_divisors mem
  have large : 1 < d := by omega
  have od := Odd.of_dvd_nat odd (Nat.dvd_of_mem_divisors mem)
  have five := label_minFac odd hP bal hd
  have window : 1+y-3*y^5≤(gamma d)⁻¹ ∧ (gamma d)⁻¹<1+y :=
    (FibreEnvelope.actual_radical_envelope (b:=256) (by decide) od large five).1 neg
  have below : gamma d<1 :=
    (FibreEnvelope.actual_radical_sign (b:=256) (by decide) od large five).1 neg
  obtain ⟨ml,mh,b,eq⟩ := actual_local odd hP bal seed hd
  rw [zero,pow_zero,mul_one] at eq
  have gt := one_lt_fibre (by decide : 1<256) pos
  have num : (0:ℚ)<(fibre 256 d:ℚ) := by exact_mod_cast (Nat.zero_lt_one.trans gt)
  have gp : 0 < gamma d := div_pos num (pow_pos (by norm_num : (0:ℚ)<256) _)
  have Xpos : 0 < X := by dsimp [X]; positivity
  have y1 : y≤1 := by
    apply (div_le_iff₀ (by exact_mod_cast Xpos : 0<(X:ℚ))).mpr
    simpa using (by exact_mod_cast Xpos : (1:ℚ) ≤ X)
  have h : 1/gamma d < 2 := by rw [one_div]; linarith [window.2]
  have lower := (div_lt_iff₀ gp).mp h
  have actual := no_dyadic_gap ml mh (by linarith) below eq
  change 1+y-3*y^5 ≤ mass P d ∧ mass P d < 1+y
  rwa [actual]

end Fixed257ActualDivisorCount
end

section
namespace SquarefreeOddMobiusFibre
open Finset

/-- A finite subset of the dyadic tail from exponent three has mass at most 1/4. -/
private theorem tail (S : Finset ℕ) (lo : ∀ s∈S, 3 ≤ s) :
    ∑ s∈S, (1/2:ℚ)^s ≤ 1/4 := by
  have sub : S ⊆ Ico 3 (S.sup id+1) := fun s hs =>
    mem_Ico.mpr ⟨lo s hs, Nat.lt_succ_of_le (Finset.le_sup (f:=id) hs)⟩
  calc
    _ ≤ ∑ s∈Ico 3 (S.sup id+1), (1/2:ℚ)^s :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ (1/2:ℚ)^3/(1-1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by norm_num

/-- A union of leaf-to-root paths may overlap. Every vertex is counted on at
least one path, and each parent is at least twice its child minus one. -/
theorem reciprocal_budget {P L : Finset ℕ} {n : ℕ → ℕ} {v : ℕ → ℕ → ℕ}
    (leaf : ∀ s∈L, Odd s ∧ (v s 0).Prime ∧ v s 0+1=256*2^s)
    (growth : ∀ s∈L, ∀ i, i+1 < n s → 2*v s i ≤ v s (i+1)+1)
    (cover : ∀ p∈P, ∃ s∈L, ∃ i < n s, v s i=p) :
    ∑ p∈P, 1/(p:ℚ) ≤ 1/510 := by
  have lo (s) (hs : s∈L) : 3 ≤ s := by
    obtain ⟨⟨j,hj⟩,hp,hv⟩ := leaf s hs
    by_contra! h
    have h1 : s=1 := by omega
    have rhs : 256*2^s=512 := by rw [h1]; decide
    have eq : v s 0=511 := by omega
    have composite : ¬ Nat.Prime 511 := Nat.not_prime_mul (a:=7) (b:=73) (by decide) (by decide)
    exact composite (eq ▸ hp)
  have floor' (s) (hs : s∈L) (i) (hi : i < n s) : (255*2^s)*2^i < v s i := by
    induction i with
    | zero =>
      have start := (leaf s hs).2.2
      have pow : 2≤2^s := by
        calc
          2 = 2^1 := by decide
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := lo s hs; omega)
      simp only [pow_zero,mul_one]
      omega
    | succ i ih =>
      have prev := ih (by omega)
      have next := growth s hs i hi
      rw [pow_succ,←mul_assoc]
      omega
  let Z := L.sigma (fun s => range (n s))
  let g := fun t : Sigma (fun _ : ℕ => ℕ) => v t.1 t.2
  have sub : P ⊆ Z.image g := by
    intro p hp
    obtain ⟨s,hs,i,hi,eq⟩ := cover p hp
    exact mem_image.mpr ⟨⟨s,i⟩,Finset.mem_sigma.mpr ⟨hs,mem_range.mpr hi⟩,eq⟩
  have atVertex (s) (hs : s∈L) (i) (hi : i < n s) :
      1/(v s i:ℚ) ≤ ((1/2:ℚ)^s/255)*(1/2)^i := by
    have b : (255*(2:ℚ)^s)*2^i ≤ v s i := by exact_mod_cast (floor' s hs i hi).le
    calc
      _ ≤ 1/((255*(2:ℚ)^s)*2^i) := one_div_le_one_div_of_le (by positivity) b
      _ = _ := by rw [div_pow,div_pow]; simp only [one_pow]; ring
  have row (s) (hs : s∈L) :
      ∑ i∈range (n s), 1/(v s i:ℚ) ≤ (2/255:ℚ)*(1/2)^s := by
    calc
      _ ≤ ∑ i∈range (n s), ((1/2:ℚ)^s/255)*(1/2)^i :=
        sum_le_sum (fun i hi => atVertex s hs i (mem_range.mp hi))
      _ = ((1/2:ℚ)^s/255)*∑ i∈range (n s), (1/2:ℚ)^i := (mul_sum ..).symm
      _ ≤ ((1/2:ℚ)^s/255)*2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := geom_sum_Ico_le_of_lt_one (m:=0) (n:=n s) (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
        rw [Nat.Ico_zero_eq_range] at h
        exact h.trans_eq (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑ p∈Z.image g, 1/(p:ℚ) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ t∈Z, 1/(g t:ℚ) := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = ∑ s∈L, ∑ i∈range (n s), 1/(v s i:ℚ) := Finset.sum_sigma .. 
    _ ≤ ∑ s∈L, (2/255:ℚ)*(1/2)^s := sum_le_sum row
    _ = (2/255:ℚ)*∑ s∈L, (1/2:ℚ)^s := (mul_sum ..).symm
    _ ≤ (2/255:ℚ)*(1/4) := mul_le_mul_of_nonneg_left (tail L lo) (by norm_num)
    _ = _ := by norm_num

private theorem euler_bound (P : Finset ℕ) (f : ℕ → ℚ) (nn : ∀ p, 0 ≤ f p) :
    (∏ p∈P,(1+f p))*(1-∑ p∈P,f p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp,sum_insert hp]
    have a : 0≤∑ q∈P,f q := sum_nonneg fun q _ => nn q
    have b : 0≤∏ q∈P,(1+f q) := prod_nonneg (fun q _ => by linarith [nn q])
    have c := mul_nonneg (nn p) (add_nonneg (nn p) a)
    calc
      _ = (∏ q∈P,(1+f q))*((1+f p)*(1-(f p+∑ q∈P,f q))) := by ring
      _ ≤ (∏ q∈P,(1+f q))*(1-∑ q∈P,f q) :=
        mul_le_mul_of_nonneg_left (by nlinarith) b
      _ ≤ _ := ih

/-- At X=256 the lower Möbius estimate is incompatible with an unmarked
forest. Primality removes the first possible leaf, 511=7*73. -/
theorem impossible {P L : Finset ℕ} {n : ℕ → ℕ} {v : ℕ → ℕ → ℕ}
    (leaf : ∀ s∈L, Odd s ∧ (v s 0).Prime ∧ v s 0+1=256*2^s)
    (growth : ∀ s∈L, ∀ i, i+1 < n s → 2*v s i ≤ v s (i+1)+1)
    (cover : ∀ p∈P, ∃ s∈L, ∃ i < n s, v s i=p)
    (cyclo : (1+1/256-3/256^5:ℚ) ≤ ∏ p∈P,(1+1/(p:ℚ))) : False := by
  have budget := reciprocal_budget leaf growth cover
  have up := euler_bound P (fun p => 1/(p:ℚ)) (fun _ => by positivity)
  have pos : 0 ≤ ∏ p∈P,(1+1/(p:ℚ)) := prod_nonneg fun _ _ => by positivity
  have h := mul_le_mul_of_nonneg_left (show (509/510:ℚ) ≤ 1-∑ p∈P,1/(p:ℚ) by linarith) pos
  exact (by norm_num : ¬ (1+1/256-3/256^5:ℚ)*(509/510) ≤ 1)
    (((mul_le_mul_of_nonneg_right cyclo (by norm_num : 0≤(509/510:ℚ))).trans h).trans up)

end SquarefreeOddMobiusFibre

namespace SquarefreeOddMobiusFibre
open Finset Function
/-- At base 256 every leaf-to-root path exists without the large-prime
threshold used for the finite table at higher powers of 256. -/
theorem impossible_of_closed {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 256 < p ∧ p%3=1)
    (cl : ∀q∈T, ∀r,r.Prime → r≠2 → r∣q+1 → r∈T)
    (unique : ∀r∈T, ∀p∈T, ∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (lower : (1+1/256-3/256^5:ℚ) ≤ ∏p∈T,(1+1/(p:ℚ))) : False := by
  classical
  let leaf (p : ℕ) := p∈T ∧ ∀r∈T,¬r∣p+1
  let start (s : ℕ) := 256*2^s-1
  let parent (r : ℕ) := if h : ∃p∈T,r∣p+1 then h.choose else 2*r
  have owner {r p : ℕ} (hr : r∈T) (hp : p∈T) (d : r∣p+1) : parent r=p := by
    have ex : ∃q∈T,r∣q+1 := ⟨p,hp,d⟩
    simpa [parent,ex] using unique r hr ex.choose ex.choose_spec.1 p hp ex.choose_spec.2 d
  have step {r p : ℕ} (hr : r∈T) (hp : p∈T) (d : r∣p+1) : 2*r ≤ p+1 := by
    obtain ⟨k,eq⟩ := d
    have kr : 2 ≤ k := by
      by_contra! small
      have rz := (pr r hr).2.2
      have pz := (pr p hp).2.2
      rcases (show k=0 ∨ k=1 by omega) with h|h <;> simp [h] at eq <;> omega
    have := Nat.mul_le_mul_left r kr
    omega
  have form {p : ℕ} (hp : leaf p) : ∃s,Odd s ∧ start s=p := by
    obtain ⟨b,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
    have pure : u=1 := by
      by_contra no
      obtain ⟨r,rp,d⟩ := Nat.exists_prime_and_dvd no
      have dv : r∣p+1 := by
        rw [show p+1=2^b*u from eq]
        exact dvd_mul_of_dvd_right d _
      have ne : r≠2 := fun e => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (e ▸ d))
      exact hp.2 r (cl p hp.1 r rp ne dv) dv
    rw [pure,mul_one] at eq
    have high := (pr p hp.1).2.1
    have bigger : 8 < b := by
      by_contra! no
      have h := Nat.pow_le_pow_right (n:=2) (by decide) no
      norm_num at h
      omega
    have parity : Odd b := by
      by_contra h
      obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp h
      have pow : (2:ℕ)^b ≡ 1 [MOD 3] := by
        rw [hj,← two_mul,pow_mul]
        simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
      change 2^b%3=1%3 at pow
      have := (pr p hp.1).2.2
      omega
    refine ⟨b-8,?_,?_⟩
    · obtain ⟨j,eq⟩ := parity
      exact ⟨j-4,by omega⟩
    · have decomp : 2^b=256*2^(b-8) := by
        conv_lhs => rw [show b=8+(b-8) by omega,pow_add]
        norm_num
      unfold start
      omega
  -- Beyond a root the path doubles. Only membership at the selected
  -- witness is needed; a longer artificial path preserves the upper bound.
  let up (r : ℕ) := if r∈T then parent r else 2*r
  have lifts (r : ℕ) : 2*r ≤ up r+1 := by
    by_cases hr : r∈T
    · by_cases supply : ∃p∈T,r∣p+1
      · simpa [up,hr,parent,supply] using step hr supply.choose_spec.1 supply.choose_spec.2
      · simp [up,hr,parent,supply]
    · simp [up,hr]
  -- For a path chosen by induction only true supplying steps are required.
  have actual (p : ℕ) (hp : p∈T) :
      ∃s,Odd s ∧ leaf (start s) ∧ ∃i : ℕ,up^[i] (start s)=p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases endp : ∀r∈T,¬r∣p+1
      · obtain ⟨t,ot,et⟩ := form (show leaf p from ⟨hp,endp⟩)
        exact ⟨t,ot,et ▸ ⟨hp,endp⟩,0,et⟩
      · push Not at endp
        obtain ⟨r,hr,d⟩ := endp
        have bound := step hr hp d
        have high := (pr r hr).2.1
        obtain ⟨t,ot,lf,j,reach⟩ := ih r (by omega) hr
        exact ⟨t,ot,lf,j+1,by rw [Function.iterate_succ_apply',reach]; simp [up,hr,owner hr hp d]⟩
  choose off offOdd starts ind reach using actual
  let offset (p : ℕ) := if hp : p∈T then off p hp else 0
  let depth (p : ℕ) := if hp : p∈T then ind p hp else 0
  apply impossible (L:=T.image offset) (n:=fun _ => T.sup depth+1)
    (v:=fun s i => up^[i] (start s)) _ _ _ lower
  · intro t h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have ep : offset p=off p hp := by simp [offset,hp]
    rw [ep]
    have positive : 0<256*2^(off p hp) := by positivity
    exact ⟨offOdd p hp,(pr _ (starts p hp).1).1,by simp [start]; omega⟩
  · intro t ht i _
    rw [Function.iterate_succ_apply']
    exact lifts _
  · intro p hp
    have bound := Finset.le_sup (f:=depth) hp
    have ed : depth p=ind p hp := by simp [depth,hp]
    exact ⟨offset p,mem_image_of_mem _ hp,ind p hp,by omega,by simpa [offset,hp] using reach p hp⟩
end SquarefreeOddMobiusFibre
end

section
namespace BinaryPathEstimate
open Finset
/-- A unary path whose successive shifts have dyadic multipliers stays
within one unit of its base when scaled by its cumulative dyadic exponent. -/
theorem path_bracket {X s n : ℕ} (xs : 1 < X) (sp : 0 < s)
    (v t b : ℕ → ℕ) (start : v 0+1=2^s*X) (index : t 0=s)
    (step : ∀ i,i+1 < n → 0 < b i ∧ v (i+1)+1=2^(b i)*v i ∧ t (i+1)=b i+t i)
    {i : ℕ} (hi : i < n) :
    2^(t i)*(X-1)+1 ≤ v i ∧ v i ≤ 2^(t i)*X := by
  induction i with
  | zero =>
    rw [index]
    have two : 2 ≤ 2^s := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) sp
    have eq : 2^s*(X-1)+2^s=2^s*X := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega
  | succ i ih =>
    obtain ⟨lo,up⟩ := ih (by omega)
    obtain ⟨bp,succ,idx⟩ := step i hi
    have two : 2 ≤ 2^(b i) := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) bp
    rw [idx,pow_add]
    constructor
    · have h := Nat.mul_le_mul_left (2^(b i)) lo
      rw [Nat.mul_add,Nat.mul_one] at h
      simpa only [Nat.mul_assoc] using
        (by omega : 2^(b i)*(2^(t i)*(X-1))+1 ≤ v (i+1))
    · have h := Nat.mul_le_mul_left (2^(b i)) up
      simpa only [Nat.mul_assoc] using
        (by omega : v (i+1) ≤ 2^(b i)*(2^(t i)*X))

/-- Per-vertex reciprocal inequalities add directly over all pre-merge
labels; the caller can choose the index type of its forest partition. -/
theorem sum_bracket {ι : Type*} (S : Finset ι) (v t : ι → ℕ) {X : ℕ} (xs : 1 < X)
    (bracket : ∀ j∈S, 2^(t j)*(X-1)+1 ≤ v j ∧ v j ≤ 2^(t j)*X) :
    (∑j∈S,(1:ℚ)/2^(t j))/(X:ℚ) ≤ ∑j∈S,(1:ℚ)/(v j) ∧
    (∑j∈S,(1:ℚ)/(v j))*((X:ℚ)-1) ≤ ∑j∈S,(1:ℚ)/2^(t j) := by
  rw [Finset.sum_div,Finset.sum_mul]
  constructor
  · apply sum_le_sum
    intro j hj
    have h := bracket j hj
    have pos : 0 < (v j:ℚ) := by exact_mod_cast (show 0 < v j by omega)
    rw [div_div]
    apply one_div_le_one_div_of_le pos
    exact_mod_cast h.2
  · apply sum_le_sum
    intro j hj
    have h := (bracket j hj).1
    have pos : 0 < (v j:ℚ) := by exact_mod_cast (show 0 < v j by omega)
    have lo : (2:ℚ)^(t j)*((X:ℚ)-1) ≤ v j := by
      have casted : (2:ℚ)^(t j)*((X-1:ℕ):ℚ) ≤ v j := by exact_mod_cast (show 2^(t j)*(X-1) ≤ v j by omega)
      simpa [Nat.cast_sub (show 1 ≤ X by omega)] using casted
    rw [one_div_mul_eq_div]
    apply (div_le_div_iff₀ pos (by positivity)).mpr
    linarith only [lo,mul_comm ((X:ℚ)-1) ((2:ℚ)^(t j)),one_mul (v j:ℚ)]

end BinaryPathEstimate

namespace MergedPathEstimate
open Finset
private theorem tail (S : Finset ℕ) (lo : ∀ s∈S, 1 ≤ s) :
    ∑ s∈S, (1/2:ℚ)^s ≤ 1 := by
  have sub : S ⊆ Ico 1 (S.sup id+1) := fun s hs =>
    mem_Ico.mpr ⟨lo s hs, Nat.lt_succ_of_le (Finset.le_sup (f:=id) hs)⟩
  calc
    _ ≤ ∑ s∈Ico 1 (S.sup id+1), (1/2:ℚ)^s :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ (1/2:ℚ)^1/(1-1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by norm_num


/-- Two distinct ordinary children of a merge give a quadratic starting
size for every path rising from that merge. -/
theorem first_merge {X s leaf child other q : ℕ} (large : X < other)
    (seed : leaf+1=2^s*X) (sp : 0 < s) (xs : 1 < X)
    (before : leaf ≤ child) (branch : 2*child*other ≤ q+1) :
    (2*X*(X-1))*2^s < q := by
  have pow2 : 2 ≤ 2^s := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) sp
  have rem : X-1+1=X := by omega
  have shift : 2^s*(X-1)+2^s=2^s*X := by rw [← Nat.mul_succ]; exact congrArg _ rem
  have lc : 2^s*(X-1)+1 ≤ child := by omega
  have t := Nat.mul_le_mul (Nat.mul_le_mul_left 2 lc) large.le
  nlinarith [t,branch]

/-- Covering the merged vertices by their upward paths may count a vertex
several times. The dyadic tail still gives a uniform reciprocal bound. -/
theorem merged_sum {P L : Finset ℕ} {n : ℕ → ℕ} {v : ℕ → ℕ → ℕ}
    {B : ℕ} (bp : 0 < B) (lo : ∀ s∈L, 1 ≤ s)
    (start : ∀ s∈L, 0 < n s → B*2^s < v s 0)
    (growth : ∀ s∈L, ∀ i, i+1 < n s → 2*v s i ≤ v s (i+1)+1)
    (cover : ∀ p∈P, ∃ s∈L, ∃ i < n s, v s i=p) :
    ∑ p∈P, 1/(p:ℚ) ≤ 2/(B:ℚ) := by
  have br : (0:ℚ) < B := by exact_mod_cast bp
  have floor' (s) (hs : s∈L) (i) (hi : i < n s) : (B*2^s)*2^i < v s i := by
    induction i with
    | zero => simpa using start s hs hi
    | succ i ih =>
      have prev := ih (by omega)
      have next := growth s hs i hi
      rw [pow_succ,←mul_assoc]
      omega
  let Z := L.sigma (fun s => range (n s))
  let g := fun t : Sigma (fun _ : ℕ => ℕ) => v t.1 t.2
  have sub : P ⊆ Z.image g := by
    intro p hp
    obtain ⟨s,hs,i,hi,eq⟩ := cover p hp
    exact mem_image.mpr ⟨⟨s,i⟩,Finset.mem_sigma.mpr ⟨hs,mem_range.mpr hi⟩,eq⟩
  have atVertex (s) (hs : s∈L) (i) (hi : i < n s) :
      1/(v s i:ℚ) ≤ ((1/2:ℚ)^s/(B:ℚ))*(1/2)^i := by
    have b : ((B:ℚ)*(2:ℚ)^s)*2^i ≤ v s i := by exact_mod_cast (floor' s hs i hi).le
    calc
      _ ≤ 1/(((B:ℚ)*(2:ℚ)^s)*2^i) := one_div_le_one_div_of_le (by positivity) b
      _ = _ := by rw [div_pow,div_pow]; simp only [one_pow]; ring
  have row (s) (hs : s∈L) :
      ∑ i∈range (n s), 1/(v s i:ℚ) ≤ (2/(B:ℚ))*(1/2)^s := by
    calc
      _ ≤ ∑ i∈range (n s), ((1/2:ℚ)^s/(B:ℚ))*(1/2)^i :=
        sum_le_sum (fun i hi => atVertex s hs i (mem_range.mp hi))
      _ = ((1/2:ℚ)^s/(B:ℚ))*∑ i∈range (n s), (1/2:ℚ)^i := (mul_sum ..).symm
      _ ≤ ((1/2:ℚ)^s/(B:ℚ))*2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := geom_sum_Ico_le_of_lt_one (m:=0) (n:=n s) (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
        rw [Nat.Ico_zero_eq_range] at h
        exact h.trans_eq (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑ p∈Z.image g, 1/(p:ℚ) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ t∈Z, 1/(g t:ℚ) := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = ∑ s∈L, ∑ i∈range (n s), 1/(v s i:ℚ) := Finset.sum_sigma .. 
    _ ≤ ∑ s∈L, (2/(B:ℚ))*(1/2)^s := sum_le_sum row
    _ = (2/(B:ℚ))*∑ s∈L, (1/2:ℚ)^s := (mul_sum ..).symm
    _ ≤ (2/(B:ℚ))*1 := mul_le_mul_of_nonneg_left (tail L lo) (by positivity)
    _ = _ := by ring

end MergedPathEstimate
namespace MergedPathEstimate
open Finset
/-- No bound on the length of an ancestor chain is needed. Finiteness of
the covered set supplies a common cutoff for the selected witnesses. -/
theorem iterate_sum {P L : Finset ℕ} (z parent : ℕ → ℕ) {B : ℕ}
    (bp : 0 < B) (lo : ∀ s∈L, 1 ≤ s) (start : ∀ s∈L,B*2^s < z s)
    (grow : ∀ r,2*(r-1) ≤ parent r-1)
    (cover : ∀ p∈P,∃ s∈L, ∃ i : ℕ, parent^[i] (z s)=p) :
    ∑ p∈P, 1/(p:ℚ) ≤ 2/(B:ℚ) := by
  classical
  choose label hlabel depth path using cover
  let level (p : ℕ) := if hp : p∈P then depth p hp else 0
  let cutoff := P.sup level + 1
  let v (s i : ℕ) := parent^[i] (z s)
  have positive (s) (hs : s∈L) (i) : 1 < v s i := by
    induction i with
    | zero =>
      have hp : 0 < B*2^s := Nat.mul_pos bp (Nat.two_pow_pos _)
      simpa [v] using (by have := start s hs; omega : 1 < z s)
    | succ i ih =>
      change 1 < parent^[i+1] (z s)
      rw [Function.iterate_succ_apply']
      have h := grow (v s i)
      change 1 < parent (v s i)
      omega
  apply merged_sum (B:=B) (n:=fun _ => cutoff) (v:=v) bp lo
  · intro s hs _
    simpa [v] using start s hs
  · intro s hs i _
    have h := grow (v s i)
    have p := positive s hs i
    change 2*v s i ≤ parent^[i+1] (z s)+1
    rw [Function.iterate_succ_apply']
    change 2*v s i ≤ parent (v s i)+1
    omega
  · intro p hp
    have bound : level p ≤ P.sup level := Finset.le_sup (f:=level) hp
    have e : level p = depth p hp := by simp [level,hp]
    exact ⟨label p hp,hlabel p hp,depth p hp,by dsimp [cutoff]; omega,path p hp⟩
end MergedPathEstimate
end

section
namespace FibreByteTable

private def modulus : ℕ := 3*5*7*11*13

def good (r : ℕ) : Bool := r%3==1 && Nat.gcd r modulus==1

def pathWeights : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, w => [w]
  | fuel+1, s, r, w => w :: (List.range (9-s)).flatMap fun b =>
      let parent := (2^b*r+modulus-1)%modulus
      if b%2==1 && good parent
      then pathWeights fuel (s+b) parent (w+2^(8-(s+b)))
      else []

def choices (v s : ℕ) : List ℕ :=
  let leaf := (2^s*(256^v%modulus)+modulus-1)%modulus
  if good leaf then 0 :: pathWeights 8 s leaf (2^(8-s)) else [0]

def possibleV : List ℕ := [2,5,8,11,14]

theorem period : 256^15%modulus=1 := by decide +kernel

theorem entire_table : (possibleV.all fun v =>
    ((choices v 1).all fun x => [0,128,129,132,192,194,195,200,224,228,230,240,242,243].contains x) &&
    ((choices v 3).all fun x => [0,32,33,48].contains x))=true := by decide +kernel

theorem byte_gap : (possibleV.all fun v => (choices v 1).all fun x =>
    (choices v 3).all fun y => decide (x+y≤248 ∨ 256 ≤ x+y))=true := by decide +kernel

end FibreByteTable

namespace FibreByteTable

def residueStep (r b : ℕ) := (2^b*r+modulus-1)%modulus

def valid : ℕ → List ℕ → Prop
  | r, [] => good r = true
  | r, b::bs => good r = true ∧ b%2=1 ∧ valid (residueStep r b) bs

def leafResidue (v s : ℕ) := (2^s*(256^v%modulus)+modulus-1)%modulus

def lawful (v s : ℕ) : Option (List ℕ) → Prop
  | none => True
  | some bs => valid (leafResidue v s) bs

def delta (s : ℕ) : ℚ := (1/2)^s

private theorem dpos (s : ℕ) : 0 < delta s := by unfold delta; positivity
private theorem dadd (s b : ℕ) : delta (s+b) = delta s * delta b := pow_add _ _ _
private theorem dstep {s b : ℕ} (h : 0 < b) : 2*delta (s+b) ≤ delta s := by
  have db : delta b ≤ 1/2 := by
    simpa only [delta,pow_one] using (pow_le_pow_of_le_one (a:=(1/2:ℚ)) (by norm_num) (by norm_num) (show 1 ≤ b from h))
  rw [dadd]
  nlinarith [mul_le_mul_of_nonneg_left db (dpos s).le]

def pathMass (s : ℕ) : List ℕ → ℚ
  | [] => delta s
  | b::bs => delta s + pathMass (s+b) bs

def pathByte (s : ℕ) : List ℕ → ℕ
  | [] => if s≤8 then 2^(8-s) else 0
  | b::bs => if s≤8 then 2^(8-s) + pathByte (s+b) bs else 0

private theorem valid_good {bs : List ℕ} {r} (h : valid r bs) : good r=true := by
  cases bs with
  | nil => exact h
  | cons b bs => exact h.1

private theorem mass_bound {bs : List ℕ} {s r : ℕ} (h : valid r bs) :
    pathMass s bs ≤ 2*delta s := by
  induction bs generalizing s r with
  | nil => simp only [pathMass]; linarith [dpos s]
  | cons b bs ih =>
    obtain ⟨_,odd,rest⟩ := h
    have st := dstep (s:=s) (b:=b) (by omega)
    simp only [pathMass]
    linarith [ih (s:=s+b) rest]

private theorem exact_d {s : ℕ} (h : s≤8) : 256*delta s = (2^(8-s) : ℕ) := by
  interval_cases s <;> norm_num [delta]

private theorem clip_bounds {bs : List ℕ} {s r : ℕ} (h : valid r bs) :
    (pathByte s bs : ℚ) ≤ 256*pathMass s bs ∧
    256*pathMass s bs ≤ (pathByte s bs : ℚ)+1 := by
  by_cases hs : 8 < s
  · have z : pathByte s bs=0 := by cases bs <;> simp [pathByte, Nat.not_le.mpr hs]
    have tiny : delta s ≤ (1/2 : ℚ)^9 := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    have posmass (t : ℕ) (ys : List ℕ) : 0 ≤ pathMass t ys := by
      induction ys generalizing t with
      | nil => exact (dpos t).le
      | cons b bs ih => exact add_nonneg (dpos t).le (ih _)
    rw [z]
    norm_num at tiny ⊢
    constructor <;> linarith [mass_bound (s:=s) h,posmass s bs]
  · have hs' : s≤8 := by omega
    induction bs generalizing s r with
    | nil => simp [pathByte,pathMass,hs',exact_d hs']
    | cons b bs ih =>
      obtain ⟨_,odd,rest⟩ := h
      -- The induction hypothesis inside this branch only covers small s.
      by_cases next : s+b≤8
      · obtain ⟨l,u⟩ := ih (s:=s+b) rest (by omega) next
        simp only [pathByte,if_pos hs',pathMass,Nat.cast_add]
        constructor <;> linarith [exact_d hs']
      · have zero : pathByte (s+b) bs=0 := by cases bs <;> simp [pathByte,next]
        have tiny : delta (s+b) ≤ (1/2 : ℚ)^9 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have posmass (t : ℕ) (ys : List ℕ) : 0 ≤ pathMass t ys := by
          induction ys generalizing t with
          | nil => exact (dpos t).le
          | cons b bs ih => exact add_nonneg (dpos t).le (ih _)
        simp only [pathByte,if_pos hs',zero,Nat.add_zero,pathMass]
        norm_num at tiny
        constructor <;> linarith [exact_d hs',mass_bound (s:=s+b) rest,posmass (s+b) bs]

private theorem byte_mem {bs : List ℕ} {s r : ℕ} (h : valid r bs)
    (hs : s≤8) (fuel w : ℕ) (enough : 8-s ≤ fuel) :
    w + pathByte s bs - 2^(8-s) ∈ pathWeights fuel s r w := by
  induction bs generalizing s r fuel w with
  | nil =>
    have eq : w + pathByte s [] - 2^(8-s)=w := by simp [pathByte,hs]
    rw [eq]; cases fuel <;> simp [pathWeights]
  | cons b bs ih =>
    obtain ⟨_,odd,rest⟩ := h
    by_cases next : s+b≤8
    · have bp : 0 < b := by omega
      obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel≠0)
      have mem := ih rest next f (w+2^(8-(s+b))) (by omega)
      have eq1 : w + pathByte s (b::bs) - 2^(8-s) = w+pathByte (s+b) bs := by
        simp only [pathByte,if_pos hs]; omega
      have eq2 : w+2^(8-(s+b))+pathByte (s+b) bs-2^(8-(s+b)) = w+pathByte (s+b) bs := by omega
      rw [eq2] at mem
      rw [eq1]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
      have gg := valid_good rest
      unfold residueStep at gg
      simpa [residueStep,odd,gg] using mem
    · have z : pathByte (s+b) bs=0 := by cases bs <;> simp [pathByte,next]
      have eq : w + pathByte s (b::bs) - 2^(8-s)=w := by simp [pathByte,hs,z]
      rw [eq]; cases fuel <;> simp [pathWeights]

def mass (s : ℕ) : Option (List ℕ) → ℚ
  | none => 0
  | some bs => pathMass s bs

def byte (s : ℕ) : Option (List ℕ) → ℕ
  | none => 0
  | some bs => pathByte s bs

private theorem choices_eq (v s : ℕ) : choices v s =
    (if good (leafResidue v s) then 0 :: pathWeights 8 s (leafResidue v s) (2^(8-s)) else [0]) := rfl

private theorem actual_byte {v s : ℕ} {p : Option (List ℕ)} (hs : s≤8)
    (h : lawful v s p) : byte s p ∈ choices v s := by
  cases p with
  | none => rw [choices_eq]; split <;> simp [byte]
  | some bs =>
    change valid (leafResidue v s) bs at h
    have g := valid_good h
    have mem := byte_mem h hs 8 (2^(8-s)) (by omega)
    have eq : 2^(8-s)+pathByte s bs-2^(8-s)=pathByte s bs := by omega
    rw [eq] at mem
    rw [choices_eq,if_pos g]
    exact List.mem_cons_of_mem _ mem

private theorem actual_bounds {v s : ℕ} {p : Option (List ℕ)} (h : lawful v s p) :
    (byte s p : ℚ) ≤ 256*mass s p ∧ 256*mass s p ≤ (byte s p : ℚ)+1 := by
  cases p with
  | none => norm_num [mass,byte]
  | some bs => exact clip_bounds h

private theorem actual_mass_bound {v s : ℕ} {p : Option (List ℕ)} (h : lawful v s p) :
    mass s p ≤ 2*delta s := by
  cases p with
  | none => dsimp [mass]; linarith [dpos s]
  | some bs => exact mass_bound h

def later (p : ℕ → Option (List ℕ)) (s : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => mass s (p s) + later p (s+2) n

private theorem later_bounds (v : ℕ) (p : ℕ → Option (List ℕ)) (ok : ∀s, lawful v s (p s))
    (s n : ℕ) : 0 ≤ later p s n ∧ later p s n ≤ (8/3)*delta s := by
  induction n generalizing s with
  | zero => simp only [later]; constructor <;> linarith [dpos s]
  | succ n ih =>
    obtain ⟨l,u⟩ := ih (s+2)
    rw [dadd] at u
    norm_num [delta] at u
    have ll := (actual_bounds (ok s)).1
    have nn : (0:ℚ) ≤ byte s (p s) := by positivity
    have mb := actual_mass_bound (ok s)
    unfold delta at *
    simp only [later]
    constructor <;> linarith

/-- Any finite collection of distinct odd-offset pre-merge paths with the
correct residues, odd increments and no offset-five leaf obeys a uniform
dyadic mass gap below one. A path can be absent or can stop at any depth. -/
theorem finite_premerge_gap (v : ℕ) (hv : v∈possibleV) (p : ℕ → Option (List ℕ))
    (ok : ∀s, lawful v s (p s)) (n : ℕ)
    (below : mass 1 (p 1)+mass 3 (p 3)+later p 7 n < 1) :
    mass 1 (p 1)+mass 3 (p 3)+later p 7 n ≤ 383/384 := by
  have tab := List.all_eq_true.mp byte_gap v hv
  have row := List.all_eq_true.mp tab (byte 1 (p 1)) (actual_byte (by decide) (ok 1))
  have gap := of_decide_eq_true (List.all_eq_true.mp row (byte 3 (p 3)) (actual_byte (by decide) (ok 3)))
  obtain ⟨l1,u1⟩ := actual_bounds (ok 1)
  obtain ⟨l3,u3⟩ := actual_bounds (ok 3)
  obtain ⟨ltail,utail⟩ := later_bounds v p ok 7 n
  norm_num [delta] at utail
  rcases gap with low | high
  · have low' : (byte 1 (p 1) : ℚ)+byte 3 (p 3)≤248 := by exact_mod_cast low
    linarith
  · have high' : (256:ℚ)≤(byte 1 (p 1) : ℚ)+byte 3 (p 3) := by exact_mod_cast high
    linarith

end FibreByteTable

namespace FibreByteTable

/-- Explicit integer values of the prime vertices, propagated upward along
the path from its leaf. Each increment is an actual local dyadic exponent. -/
def integerPath (q : ℕ) : List ℕ → Prop
  | [] => q.Prime ∧ modulus < q ∧ q%3=1
  | b::bs => (q.Prime ∧ modulus < q ∧ q%3=1) ∧ b%2=1 ∧ integerPath (2^b*q-1) bs

private theorem prime_good {q : ℕ} (ok : q.Prime ∧ modulus < q ∧ q%3=1) :
    good (q%modulus)=true := by
  obtain ⟨pr,large,rem⟩ := ok
  have co := pr.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd (by decide : 0 < modulus) h).not_gt large)
  have g : Nat.gcd (q%modulus) modulus = 1 := by
    rw [←Nat.gcd_rec modulus q,Nat.gcd_comm]
    exact co
  simp [good,Nat.mod_mod_of_dvd q (by decide : 3∣modulus),rem,g]

private theorem step_eq {q : ℕ} (b : ℕ) (pos : 0 < q) :
    (2^b*q-1)%modulus = residueStep (q%modulus) b := by
  have inmod : q ≡ q%modulus [MOD modulus] := by simp [Nat.ModEq]
  have mulmod := inmod.mul_left (2^b)
  have addmod : 2^b*(q%modulus) ≡ 2^b*(q%modulus)+modulus [MOD modulus] := by simp
  have pp : 0<2^b*q := Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) pos
  have h := (mulmod.trans addmod).sub_right (a:=1) (by omega) (by unfold modulus; omega)
  exact h

private theorem as_valid {bs : List ℕ} {q : ℕ} (h : integerPath q bs) : valid (q%modulus) bs := by
  induction bs generalizing q with
  | nil => exact prime_good h
  | cons b bs ih =>
    obtain ⟨ok,odd,rest⟩ := h
    exact ⟨prime_good ok,odd,step_eq b ok.1.pos ▸ ih rest⟩

private theorem reduceExponent (v : ℕ) :
    256^v%modulus = 256^(v%15)%modulus := by
  have split := Nat.mod_add_div v 15
  have pp : 256^15 ≡ 1 [MOD modulus] := period
  have h := (pp.pow (v/15)).mul_left (256^(v%15))
  change 256^v ≡ 256^(v%15) [MOD modulus]
  simpa only [←pow_mul,←pow_add,split,one_pow,mul_one] using h

def integerLeaf (v s : ℕ) : Option (List ℕ) → Prop
  | none => True
  | some bs => integerPath (2^s*256^v-1) bs

private theorem as_lawful {v s : ℕ} {p : Option (List ℕ)} (h : integerLeaf v s p) :
    lawful (v%15) s p := by
  cases p with
  | none => trivial
  | some bs =>
    have mem := as_valid h
    change valid (leafResidue (v%15) s) bs
    have eq := step_eq (q:=256^v) s (by positivity)
    rw [reduceExponent] at eq
    change valid (residueStep (256^(v%15)%modulus) s) bs
    rw [←eq]
    exact mem

private theorem no_five : (possibleV.all fun v => !(good (leafResidue v 5)))=true := by decide +kernel

private theorem class_two {v : ℕ} (rem : v%3=2) : v%15∈possibleV := by
  have small := Nat.mod_lt v (by decide : 0<15)
  have same : v%15%3=2 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3∣15),rem]
  simp [possibleV]; omega

/-- Finite paths of actual primes, of any lengths and with arbitrarily many
distinct odd-offset leaves. Their scale is X=256^v with v=2 mod 3.
The sum 'later' walks the leaves at offsets 7,9,..., and missing offsets
are encoded by none. All primes exceed 15015, as ensured by q > X≥2^40. -/
theorem integer_premerge_gap (v : ℕ) (rem : v%3=2) (p : ℕ → Option (List ℕ))
    (ok : ∀s, integerLeaf v s (p s)) (n : ℕ)
    (below : mass 1 (p 1)+mass 3 (p 3)+mass 5 (p 5)+later p 7 n < 1) :
    mass 1 (p 1)+mass 3 (p 3)+mass 5 (p 5)+later p 7 n ≤ 383/384 := by
  have hv := class_two rem
  have hh (s : ℕ) := as_lawful (ok s)
  have absent : p 5=none := by
    cases e : p 5 with
    | none => rfl
    | some bs =>
      have h := hh 5
      rw [e] at h
      have gg := valid_good h
      have ng := List.all_eq_true.mp no_five (v%15) hv
      simp [gg] at ng
  simp only [absent,mass,add_zero] at below ⊢
  exact finite_premerge_gap _ hv p hh n below

end FibreByteTable

namespace FibreByteTable

private theorem no_one : ([1,4,7,10,13].all fun v => !(good (leafResidue v 1)))=true := by decide +kernel

/-- A forest of all odd leaf offsets 1,3,...,2n+5. Extra absent leaves
may be appended to encode any finite set of distinct odd leaf offsets. -/
theorem full_integer_gap (v : ℕ) (rem : v%3≠0) (p : ℕ → Option (List ℕ))
    (ok : ∀s, integerLeaf v s (p s)) (n : ℕ) (below : later p 1 (n+3)<1) :
    later p 1 (n+3) ≤ 383/384 := by
  have hh (s : ℕ) := as_lawful (ok s)
  by_cases two : v%3=2
  · change mass 1 (p 1)+(mass 3 (p 3)+(mass 5 (p 5)+later p 7 n)) < 1 at below
    change mass 1 (p 1)+(mass 3 (p 3)+(mass 5 (p 5)+later p 7 n)) ≤ 383/384
    have bound := integer_premerge_gap v two p ok n (by linarith)
    linarith
  · have three := Nat.mod_lt v (by decide : 0<3)
    have small := Nat.mod_lt v (by decide : 0<15)
    have same : v%15%3=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3∣15)]; omega
    have hv : v%15∈[1,4,7,10,13] := by simp; omega
    have absent : p 1=none := by
      cases e : p 1 with
      | none => rfl
      | some bs =>
        have h := hh 1
        rw [e] at h
        have gg := valid_good h
        have ng := List.all_eq_true.mp no_one (v%15) hv
        simp [gg] at ng
    change mass 1 (p 1)+later p 3 (n+2) ≤ 383/384
    rw [absent]; simp only [mass,zero_add]
    have bound := (later_bounds _ p hh 3 (n+2)).2
    norm_num [delta] at bound
    linarith

theorem incompatible_near_one (v : ℕ) (vbig : 5 ≤ v) (rem : v%3≠0)
    (p : ℕ → Option (List ℕ)) (ok : ∀s, integerLeaf v s (p s)) (n : ℕ)
    (below : later p 1 (n+3)<1) : ¬ (1-12/(256:ℚ)^v ≤ later p 1 (n+3)) := by
  have upper := full_integer_gap v rem p ok n below
  have xp : (0:ℚ)<256^v := by positivity
  have xl : (256:ℚ)^5≤256^v := pow_le_pow_right₀ (by norm_num) vbig
  norm_num at xl
  have small : 12/(256:ℚ)^v < 1/384 := (div_lt_iff₀ xp).mpr (by linarith)
  linarith

end FibreByteTable
end

section
open Finset
open FibreByteTable
open scoped Classical
namespace CanonicalPremerge

/-- A leaf has no ordinary prime child. -/
def leaf (T : Finset ℕ) (q : ℕ) := q∈T ∧ ∀d∈T, ¬d∣q+1

/-- Ascend only when q is the *only* ordinary prime child of p. -/
def unary (T : Finset ℕ) (q p : ℕ) :=
  q∈T ∧ p∈T ∧ q∣p+1 ∧ ∀d∈T,d∣p+1 → d=q

/-- The local, unmarked ordinary-prime support and its actual shift-ownership facts.
The size and residue assumptions are those supplied by the small fibre Euler mass. -/
structure Data (T : Finset ℕ) (v : ℕ) : Prop where
  label : ∀q∈T, q.Prime ∧ 15015 < q ∧ 256^v < q ∧ q%3=1
  closed : ∀p∈T, ∀r, r.Prime → r≠2 → r∣p+1 → r∈T
  simple : ∀q∈T, ∀p∈T, ¬q*q∣p+1
  owner : ∀q∈T, ∀p∈T, ∀z∈T, q∣p+1 → q∣z+1 → p=z

private theorem exponent_odd {q p b : ℕ} (rq : q%3=1) (rp : p%3=1)
    (eq : p+1=2^b*q) : b%2=1 := by
  by_contra! deny
  have bz : b%2=0 := by omega
  have be : b=2*(b/2) := by omega
  have units : (2:ℕ)^b ≡ 1 [MOD 3] := by
    rw [be,pow_mul]
    have hh : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    simpa only [one_pow] using hh.pow (b/2)
  change 2^b%3=1%3 at units
  have ee := congrArg (fun n : ℕ=>n%3) eq
  change (p+1)%3=(2^b*q)%3 at ee
  rw [Nat.add_mod,Nat.mul_mod,units,rq,rp] at ee
  norm_num at ee

private theorem child_mem {T : Finset ℕ} {v p b u r : ℕ} (F : Data T v) (hp : p∈T)
    (odd : Odd u) (eq : p+1=2^b*u) (pr : r.Prime) (dv : r∣u) : r∈T := by
  have r2 : r≠2 := fun h => Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr (h ▸ dv))
  exact F.closed p hp r pr r2 (eq ▸ dvd_mul_of_dvd_right dv _)

theorem unary_form {T v q p} (F : Data T v) (h : unary T q p) :
    ∃b : ℕ, b%2=1 ∧ p+1=2^b*q := by
  obtain ⟨hq,hp,dq,only⟩ := h
  obtain ⟨b,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p+1=2^b*u at eq
  have pq := (F.label q hq).1
  have not2 : q≠2 := by have := (F.label q hq).2.1; omega
  have du : q∣u := (pq.dvd_mul.mp (eq ▸ dq)).resolve_left fun bad =>
    not2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow bad))
  obtain ⟨c,hc⟩ := du
  have one : c=1 := by
    by_contra no
    obtain ⟨r,pr,rc⟩ := Nat.exists_prime_and_dvd no
    have ru : r∣u := hc ▸ dvd_mul_of_dvd_right rc _
    have rd : r∣p+1 := eq ▸ dvd_mul_of_dvd_right ru _
    have e := only r (child_mem F hp odd eq pr ru) rd
    subst r
    have sq : q*q∣u := hc ▸ Nat.mul_dvd_mul_left q rc
    exact F.simple q hq p hp (eq ▸ dvd_mul_of_dvd_right sq _)
  have ue : u=q := by simpa [one] using hc
  rw [ue] at eq
  exact ⟨b,exponent_odd (F.label q hq).2.2.2 (F.label p hp).2.2.2 eq,eq⟩

theorem leaf_form {T v q} (F : Data T v) (h : leaf T q) :
    ∃s : ℕ, s%2=1 ∧ q+1=2^s*256^v := by
  obtain ⟨member,none⟩ := h
  obtain ⟨b,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  change q+1=2^b*u at eq
  have one : u=1 := by
    by_contra no
    obtain ⟨r,pr,ru⟩ := Nat.exists_prime_and_dvd no
    exact none r (child_mem F member odd eq pr ru) (eq ▸ dvd_mul_of_dvd_right ru _)
  rw [one] at eq
  have bo := exponent_odd (by decide : 1%3=1) (F.label q member).2.2.2 eq
  simp only [mul_one] at eq
  have base : 256^v=2^(8*v) := by rw [pow_mul]; rfl
  have size := (F.label q member).2.2.1
  have low : 8*v ≤ b := by
    by_contra! bad
    have pw := Nat.pow_le_pow_right (by decide : 0<2) bad.le
    rw [←base,←eq] at pw
    omega
  refine ⟨b-8*v,by omega,?_⟩
  rw [base,←pow_add,show b-8*v+8*v=b by omega,eq]

noncomputable def width (q p : ℕ) : ℕ := by
  classical
  exact if h : ∃b : ℕ,b%2=1 ∧ p+1=2^b*q then h.choose else 0

private theorem width_spec {T v q p} (F : Data T v) (h : unary T q p) :
    (width q p)%2=1 ∧ p+1=2^(width q p)*q := by
  unfold width
  rw [dif_pos (unary_form F h)]
  exact (unary_form F h).choose_spec

private theorem grows {T v q p} (F : Data T v) (h : unary T q p) : q < p := by
  obtain ⟨b,bo,eq⟩ := unary_form F h
  have pb : 2≤2^b := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ b by omega)
  have size := (F.label q h.1).2.1
  have le := Nat.mul_le_mul_right q pb
  omega

noncomputable def up (T : Finset ℕ) (q : ℕ) : ℕ := by
  classical
  exact if h : ∃p, unary T q p then h.choose else q

private theorem up_spec {T q} (h : ∃p, unary T q p) : unary T q (up T q) := by
  unfold up; rw [dif_pos h]; exact h.choose_spec

private theorem up_eq {T v q p} (F : Data T v) (h : unary T q p) : up T q=p := by
  have u := up_spec ⟨p,h⟩
  exact F.owner q h.1 _ u.2.1 _ h.2.1 u.2.2.1 h.2.2.1

/-- All actual prime labels in the upward path specified by a list of local exponents. -/
def labels (q : ℕ) : List ℕ → List ℕ
  | [] => [q]
  | b::bs => q :: labels (2^b*q-1) bs

/-- Stop before entering the first parent with two children. fuel only bounds search. -/
noncomputable def trail (T : Finset ℕ) (q : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if ∃p, unary T q p then width q (up T q) :: trail T (up T q) n else []

private theorem descend_eq {T v q} (F : Data T v) (h : ∃p,unary T q p) :
    2^(width q (up T q))*q-1=up T q := by
  have := (width_spec F (up_spec h)).2
  omega

theorem trail_integer {T v} (F : Data T v) (n q : ℕ) (hq : q∈T) :
    integerPath q (trail T q n) := by
  have node (w : ℕ) (hw : w∈T) : w.Prime ∧ 15015 < w ∧ w%3=1 :=
    ⟨(F.label w hw).1,(F.label w hw).2.1,(F.label w hw).2.2.2⟩
  induction n generalizing q with
  | zero => exact node _ hq
  | succ n ih =>
    by_cases ex : ∃p,unary T q p
    · rw [trail,if_pos ex]
      refine ⟨node _ hq,(width_spec F (up_spec ex)).1,?_⟩
      rw [descend_eq F ex]
      exact ih _ (up_spec ex).2.1
    · rw [trail,if_neg ex]; exact node _ hq

private theorem mem_to_reach {T v} (F : Data T v) (n q x : ℕ)
    (hx : x∈labels q (trail T q n)) : Relation.ReflTransGen (unary T) q x := by
  induction n generalizing q with
  | zero => have eq : x=q := by simpa [trail,labels] using hx
            exact eq ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    by_cases ex : ∃p,unary T q p
    · rw [trail,if_pos ex,labels,descend_eq F ex] at hx
      rcases List.mem_cons.mp hx with eq | h
      · exact eq ▸ Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (up_spec ex) (ih _ h)
    · have eq : x=q := by simpa [trail,ex,labels] using hx
      exact eq ▸ Relation.ReflTransGen.refl

private theorem reach_mem {T v} (F : Data T v) (n q x : ℕ)
    (room : T.sup id-q ≤ n) (h : Relation.ReflTransGen (unary T) q x) :
    x∈labels q (trail T q n) := by
  induction n generalizing q with
  | zero =>
    rcases h.cases_head with eq|⟨z,edge,_⟩
    · simp [eq,trail,labels]
    · have inc := grows F edge
      have bound : z ≤ T.sup id := Finset.le_sup (f:=id) edge.2.1
      omega
  | succ n ih =>
    rcases h.cases_head with eq|⟨z,edge,rest⟩
    · subst x
      by_cases ex : ∃p,unary T q p <;> simp [trail,ex,labels]
    · have ex : ∃p,unary T q p := ⟨z,edge⟩
      rw [trail,if_pos ex,labels,descend_eq F ex,up_eq F edge]
      apply List.mem_cons_of_mem
      exact ih z (by have := grows F edge; omega) rest

theorem trail_coverage {T v q x} (F : Data T v) :
    x∈labels q (trail T q (T.sup id)) ↔ Relation.ReflTransGen (unary T) q x :=
  ⟨mem_to_reach F _ _ _,reach_mem F _ _ _ (by omega)⟩

private theorem leaf_unique {T : Finset ℕ} {l k x : ℕ}
    (hl : leaf T l) (hk : leaf T k) (a : Relation.ReflTransGen (unary T) l x)
    (b : Relation.ReflTransGen (unary T) k x) : l=k := by
  induction a with
  | refl =>
    rcases b.cases_tail with eq | ⟨c,_,edge⟩
    · exact eq
    · exact (hl.2 c edge.1 edge.2.2.1).elim
  | tail before edge ih =>
    rcases b.cases_tail with eq | ⟨c,path,last⟩
    · subst k
      exact (hk.2 _ edge.1 edge.2.2.1).elim
    · have same := edge.2.2.2 c last.1 last.2.2.1
      rw [same] at path
      exact ih path

private theorem reach_le {T v l x} (F : Data T v)
    (a : Relation.ReflTransGen (unary T) l x) : l ≤ x := by
  induction a with
  | refl => rfl
  | tail before edge ih => exact ih.trans (grows F edge).le

theorem labels_nodup {T v} (F : Data T v) (n q : ℕ) : (labels q (trail T q n)).Nodup := by
  induction n generalizing q with
  | zero => simp [trail,labels]
  | succ n ih =>
    by_cases ex : ∃p,unary T q p
    · rw [trail,if_pos ex,labels,descend_eq F ex,List.nodup_cons]
      exact ⟨fun h => (grows F (up_spec ex)).not_ge (reach_le F (mem_to_reach F _ _ _ h)), ih _⟩
    · simp [trail,ex,labels]

def start (v s : ℕ) := 2^s*256^v-1

noncomputable def slot (T : Finset ℕ) (v s : ℕ) : Option (List ℕ) :=
  if leaf T (start v s) then some (trail T (start v s) (T.sup id)) else none

theorem slot_integer {T v} (F : Data T v) (s : ℕ) : integerLeaf v s (slot T v s) := by
  unfold slot
  split_ifs with h
  · exact trail_integer F _ _ h.1
  · trivial

def premerge (T : Finset ℕ) (x : ℕ) :=
  ∃l, leaf T l ∧ Relation.ReflTransGen (unary T) l x

def inSlot (T : Finset ℕ) (v s x : ℕ) :=
  ∃bs, slot T v s=some bs ∧ x∈labels (start v s) bs

theorem slot_char {T v} (F : Data T v) (s x : ℕ) :
    inSlot T v s x ↔ leaf T (start v s) ∧ Relation.ReflTransGen (unary T) (start v s) x := by
  classical
  by_cases h : leaf T (start v s)
  · simp [inSlot,slot,h,trail_coverage F]
  · simp [inSlot,slot,h]

private theorem start_injective (v : ℕ) : Function.Injective (start v) := by
  intro s t eq
  have ps : 0<2^s*256^v := by positivity
  have pt : 0<2^t*256^v := by positivity
  unfold start at eq
  have same : 2^s*256^v=2^t*256^v := by omega
  exact Nat.pow_right_injective (by decide : 2≤2) (Nat.eq_of_mul_eq_mul_right (by positivity) same)

theorem exact_partition {T v} (F : Data T v) (x : ℕ) :
    premerge T x ↔ ∃!s : ℕ, s%2=1 ∧ inSlot T v s x := by
  constructor
  · rintro ⟨l,hl,reach⟩
    obtain ⟨s,odd,eq⟩ := leaf_form F hl
    have e : start v s=l := by unfold start; omega
    refine ⟨s,⟨odd,(slot_char F _ _).mpr (by rw [e]; exact ⟨hl,reach⟩)⟩,?_⟩
    intro t ht
    obtain ⟨htl,htr⟩ := (slot_char F _ _).mp ht.2
    exact start_injective v ((leaf_unique htl hl htr reach).trans e.symm)
  · rintro ⟨s,⟨_,h⟩,_⟩
    exact ⟨_,(slot_char F _ _).mp h⟩

theorem slot_bound {T v s} (_F : Data T v) (h : leaf T (start v s)) :
    s ≤ T.sup id+1 := by
  have ple : s≤2^s := s.lt_two_pow_self.le
  have scale : 1≤256^v := Nat.pow_pos (by decide : 0<256)
  have sm := Nat.mul_le_mul_left (2^s) scale
  have bm : start v s ≤ T.sup id := Finset.le_sup (f:=id) h.1
  unfold start at bm
  simp only [Nat.mul_one] at sm
  omega

/-- Canonical weight of every pre-merge vertex, using its actual unary path. -/
noncomputable def weight (T : Finset ℕ) (v : ℕ) : ℚ :=
  later (slot T v) 1 (T.sup id+3)

theorem canonical_gap {T v} (F : Data T v) (rem : v%3≠0) (below : weight T v<1) :
    weight T v ≤ 383/384 :=
  full_integer_gap v rem (slot T v) (slot_integer F) (T.sup id) below

theorem canonical_exclusion {T v} (F : Data T v) (big : 5 ≤ v) (rem : v%3≠0)
    (below : weight T v<1) : ¬(1-12/(256:ℚ)^v ≤ weight T v) :=
  incompatible_near_one v big rem (slot T v) (slot_integer F) (T.sup id) below

end CanonicalPremerge

namespace CanonicalPremerge

def edge (T : Finset ℕ) (c p : ℕ) := c∈T ∧ p∈T ∧ c∣p+1

/-- Exact first merge above a selected leaf, followed by any number of ordinary
ancestors. Its child c is reached from that leaf exclusively via singleton shifts. -/
def afterMerge (T : Finset ℕ) (x : ℕ) :=
  ∃l c d z, leaf T l ∧ Relation.ReflTransGen (unary T) l c ∧ c≠d ∧
    edge T c z ∧ edge T d z ∧ Relation.ReflTransGen (edge T) z x

private theorem edge_grows {T v c p} (F : Data T v) (h : edge T c p) : c < p := by
  obtain ⟨hc,hp,k,eq⟩ := h
  have pp := (F.label p hp).2.2.2
  have cp := (F.label c hc).2.2.2
  have large := (F.label c hc).2.1
  have kk : 2 ≤ k := by
    by_contra! no
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · simp at eq
    · simp only [Nat.mul_one] at eq; omega
  have le := Nat.mul_le_mul_left c kk
  omega

theorem cover {T v} (F : Data T v) (x : ℕ) (hx : x∈T) : premerge T x ∨ afterMerge T x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases any : ∃c∈T,c∣x+1
    · obtain ⟨c,hc,cd⟩ := any
      have e : edge T c x := ⟨hc,hx,cd⟩
      rcases ih c (edge_grows F e) hc with ⟨l,hl,walk⟩ | ⟨l,j,d,z,hl,walk,diff,one,two,path⟩
      · by_cases only : ∀d∈T,d∣x+1 → d=c
        · exact Or.inl ⟨l,hl,walk.tail ⟨hc,hx,cd,only⟩⟩
        · push Not at only
          obtain ⟨d,hd,dd,diff⟩ := only
          exact Or.inr ⟨l,c,d,x,hl,walk,diff.symm,e,⟨hd,hx,dd⟩,Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨l,j,d,z,hl,walk,diff,one,two,path.tail e⟩
    · exact Or.inl ⟨x,⟨hx,fun c hc h => any ⟨c,hc,h⟩⟩,Relation.ReflTransGen.refl⟩

private theorem excludes_merge {T : Finset ℕ} {l x c d z : ℕ} (hl : leaf T l)
    (diff : c≠d) (one : edge T c z) (two : edge T d z)
    (walk : Relation.ReflTransGen (unary T) l x) (above : Relation.ReflTransGen (edge T) z x) :
    False := by
  induction walk with
  | refl =>
    rcases above.cases_tail with eq | ⟨k,_,last⟩
    · subst z; exact hl.2 c one.1 one.2.2
    · exact hl.2 k last.1 last.2.2
  | tail prev oneStep ih =>
    rcases above.cases_tail with eq | ⟨k,path,last⟩
    · subst z
      exact diff ((oneStep.2.2.2 c one.1 one.2.2).trans (oneStep.2.2.2 d two.1 two.2.2).symm)
    · have same := oneStep.2.2.2 k last.1 last.2.2
      rw [same] at path
      exact ih path

theorem partition_first_merge {T v} (F : Data T v) {x : ℕ} (hx : x∈T) :
    ¬premerge T x ↔ afterMerge T x := by
  constructor
  · exact fun no => (cover F x hx).resolve_left no
  · rintro ⟨_,c,d,z,_,_,diff,one,two,above⟩ ⟨l,hl,walk⟩
    exact excludes_merge hl diff one two walk above

end CanonicalPremerge

/- Supply facts from the published original-balance reduction. -/
namespace PremergeSupplyCopy
open Finset
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


end PremergeSupplyCopy
open Finset
open PremergeSupplyCopy (facts S_sq)

namespace PremergeFibreCopy

/-- Root a fibre at the ordinary primes dividing F and close downwards along
all ordinary prime divisors of each shift. -/
noncomputable def descendants (P : Finset ℕ) (F : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ r∈P, r∣F ∧
    Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) r p)


end PremergeFibreCopy

namespace CanonicalPremerge
open PremergeFibreCopy

/-- The original balance supplies all forest hypotheses. The only analytic input
here is that every ordinary fibre prime is larger than X. Zero actual 257 charge
rules out the distinguished prime in every local shift. -/
theorem data_of_unmarked_balance {a e G v : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (big : 5 ≤ v) (size : ∀q∈descendants P G,256^v < q)
    (uncharged : (∑q∈descendants P G,(q+1).factorization 257)=0) :
    Data (descendants P G) v := by
  classical
  let T := descendants P G
  have sub : T⊆P := Finset.filter_subset _ _
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have excl {p : ℕ} (hp : p∈P) : p∉({257}:Finset ℕ) := by simpa using (hP p hp).2.2
  obtain ⟨shift,_,own,_,_,sq,_,_⟩ := PremergeSupplyCopy.facts primeP core bal
  have no257 (q : ℕ) (hq : q∈T) : ¬257∣q+1 := by
    intro dvd
    have one := (hz.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp dvd
    change 1≤(q+1).factorization 257 at one
    have bound := Finset.single_le_sum (s:=T) (f:=fun q : ℕ => (q+1).factorization 257)
      (fun _ _ => Nat.zero_le _) hq
    change (∑q∈T,(q+1).factorization 257)=0 at uncharged
    omega
  have closure (p : ℕ) (hp : p∈T) (r : ℕ) (hr : r.Prime) (r2 : r≠2)
      (dv : r∣p+1) : r∈T := by
    have r257 : r≠257 := fun eq => no257 p hp (eq ▸ dv)
    have rP := shift r hr r2 (by simpa using r257) p (sub hp) dv
    obtain ⟨pP,b,hb,bG,walk⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨rP,b,hb,bG,walk.tail ⟨pP,rP,dv⟩⟩
  have xbig : 15015<256^v := by
    have pow := Nat.pow_le_pow_right (by decide : 0<256) big
    norm_num at pow
    omega
  refine ⟨?_,closure,?_,?_⟩
  · intro p hp
    have prime := (hP p (sub hp)).1
    have above := size p hp
    refine ⟨prime,by omega,above,?_⟩
    have no0 : p%3≠0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    by_contra! h
    have dz : 3∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have inside := closure p hp 3 (by decide) (by decide) dz
    have small := size 3 inside
    omega
  · intro q hq p hp
    exact sq q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (excl (sub hq)) p (sub hp)
  · intro q hq p hp z hz' d1 d2
    exact own q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (excl (sub hq)) p (sub hp) z (sub hz') d1 d2

end CanonicalPremerge

namespace CanonicalPremerge

theorem slot_is_indexed {T v s x} (F : Data T v) (h : inSlot T v s x) :
    ∃i : ℕ, i < T.sup id+3 ∧ s=1+2*i := by
  have le := (slot_char F _ _).mp h
  obtain ⟨t,odd,eq⟩ := leaf_form F le.1
  have same : start v t=start v s := by unfold start at *; omega
  have equal := start_injective v same
  have bound := slot_bound F le.1
  exact ⟨s/2,by omega,by omega⟩

end CanonicalPremerge

namespace CanonicalPremerge

theorem inSlot_mem {T v s x} (F : Data T v) (h : inSlot T v s x) : x∈T := by
  obtain ⟨hl,walk⟩ := (slot_char F _ _).mp h
  rcases walk.cases_tail with eq|⟨c,_,last⟩
  · exact eq ▸ hl.1
  · exact last.2.1

def firstMerge (T : Finset ℕ) (l c z : ℕ) :=
  leaf T l ∧ Relation.ReflTransGen (unary T) l c ∧ edge T c z ∧
    ∃d, c≠d ∧ edge T d z

private theorem stop {T v l c z} (F : Data T v) (h : firstMerge T l c z) :
    ¬∃y,unary T c y := by
  obtain ⟨_,_,ce,d,diff,de⟩ := h
  rintro ⟨y,branch⟩
  have same := F.owner c ce.1 y branch.2.1 z ce.2.1 branch.2.2.1 ce.2.2
  subst y
  exact diff (branch.2.2.2 d de.1 de.2.2).symm

private theorem singleton_end_unique {T v l c d} (F : Data T v)
    (p : Relation.ReflTransGen (unary T) l c) (q : Relation.ReflTransGen (unary T) l d)
    (ec : ¬∃w,unary T c w) (ed : ¬∃w,unary T d w) : c=d := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases q.cases_head with eq|⟨w,h,_⟩
    · exact eq
    · exact (ec ⟨w,h⟩).elim
  | head e rest ih =>
    rcases q.cases_head with eq|⟨w,other,tailPath⟩
    · subst d; exact (ed ⟨_,e⟩).elim
    · have same := (up_eq F e).symm.trans (up_eq F other)
      rw [←same] at tailPath
      exact ih tailPath

/-- A leaf has at most one first merge and one unary child adjacent to that merge. -/
theorem firstMerge_unique {T v l c z d w} (F : Data T v)
    (h : firstMerge T l c z) (k : firstMerge T l d w) : c=d ∧ z=w := by
  have same := singleton_end_unique F h.2.1 k.2.1 (stop F h) (stop F k)
  subst d
  exact ⟨rfl,F.owner c h.2.2.1.1 z h.2.2.1.2.1 w k.2.2.1.2.1 h.2.2.1.2.2 k.2.2.1.2.2⟩

/-- Single upward map valid past arbitrary later mergers. Values beyond the
forest continue growing and contribute no new membership claims. -/
noncomputable def parent (T : Finset ℕ) (q : ℕ) :=
  if h : ∃p,edge T q p then h.choose else 2*q

theorem parent_eq {T v c p} (F : Data T v) (e : edge T c p) : parent T c=p := by
  have h : ∃p,edge T c p := ⟨p,e⟩
  have u := h.choose_spec
  simpa only [parent,dif_pos h] using F.owner c e.1 _ u.2.1 _ e.2.1 u.2.2 e.2.2

theorem parent_doubles {T v} (F : Data T v) (c : ℕ) : 2*(c-1) ≤ parent T c-1 := by
  by_cases ex : ∃p,edge T c p
  · obtain ⟨p,e⟩ := ex
    rw [parent_eq F e]
    have grow := edge_grows F e
    obtain ⟨k,eq⟩ := e.2.2
    have two : 2 ≤ k := by
      by_contra! no
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · simp at eq
      · simp only [Nat.mul_one] at eq; omega
    have := Nat.mul_le_mul_left c two
    omega
  · simp only [parent,dif_neg ex]
    omega

theorem full_ancestry {T v l x} (F : Data T v) (h : Relation.ReflTransGen (edge T) l x) :
    ∃n : ℕ,(parent T)^[n] l=x := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail path step ih =>
    obtain ⟨n,eq⟩ := ih
    exact ⟨n+1,by rw [Function.iterate_succ_apply',eq,parent_eq F step]⟩

end CanonicalPremerge

namespace CanonicalPremerge

theorem firstMerge_size {T v l c z} (F : Data T v) (h : firstMerge T l c z) :
    2*256^v*l ≤ z-1 := by
  obtain ⟨hl,walk,one,d,diff,two⟩ := h
  have cpr := F.label c one.1
  have dpr := F.label d two.1
  have zpr := F.label z one.2.1
  have cd := ((Nat.coprime_primes cpr.1 dpr.1).mpr diff).mul_dvd_of_dvd_of_dvd one.2.2 two.2.2
  have c2 : (2:ℕ)≠c := by have := cpr.2.1; omega
  have d2 : (2:ℕ)≠d := by have := dpr.2.1; omega
  have z2 : z≠2 := by have := zpr.2.1; omega
  have cop : Nat.Coprime 2 (c*d) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes Nat.prime_two cpr.1).mpr c2,(Nat.coprime_primes Nat.prime_two dpr.1).mpr d2⟩
  have ev : 2∣z+1 := by
    obtain ⟨k,hk⟩ := zpr.1.odd_of_ne_two z2
    exact ⟨k+1,by omega⟩
  have low := Nat.le_of_dvd (Nat.succ_pos z) (cop.mul_dvd_of_dvd_of_dvd ev cd)
  have lc := reach_le F walk
  have big := dpr.2.2.1
  have lpos := (F.label l hl.1).2.1
  have lower := Nat.mul_le_mul lc (show 256^v+1 ≤ d by omega)
  nlinarith [Nat.sub_add_cancel (show 1 ≤ z by have := zpr.1.pos; omega)]

end CanonicalPremerge

namespace CanonicalPremerge

noncomputable def slotSet (T : Finset ℕ) (v s : ℕ) : Finset ℕ :=
  match slot T v s with
  | none => ∅
  | some bs => (labels (start v s) bs).toFinset

private theorem slotSet_iff {T v s x} : x∈slotSet T v s ↔ inSlot T v s x := by
  cases e : slot T v s <;> simp [slotSet,inSlot,e]

theorem sum_premerge {T v} (F : Data T v) (f : ℕ → ℚ) :
    ∑x∈T.filter (premerge T),f x =
      ∑i∈Finset.range (T.sup id+3),∑x∈slotSet T v (1+2*i),f x := by
  classical
  let group (i : ℕ) := slotSet T v (1+2*i)
  have eq : T.filter (premerge T) = (Finset.range (T.sup id+3)).biUnion group := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,⟨_,slotMem⟩,_⟩ := (exact_partition F x).mp (Finset.mem_filter.mp hx).2
      obtain ⟨i,il,ei⟩ := slot_is_indexed F slotMem
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr il,slotSet_iff.mpr (ei ▸ slotMem)⟩
    · intro hx
      obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp hx
      have m : inSlot T v (1+2*i) x := slotSet_iff.mp mem
      exact Finset.mem_filter.mpr ⟨inSlot_mem F m,_,(slot_char F _ _).mp m⟩
  rw [eq]
  apply Finset.sum_biUnion
  intro i hi j hj diff
  apply Finset.disjoint_left.mpr
  intro x xi xj
  obtain ⟨li,ri⟩ := (slot_char F _ _).mp (slotSet_iff.mp xi)
  obtain ⟨lj,rj⟩ := (slot_char F _ _).mp (slotSet_iff.mp xj)
  have eq := start_injective v (leaf_unique li lj ri rj)
  exact diff (by omega)

theorem later_sum (p : ℕ → Option (List ℕ)) (s n : ℕ) :
    later p s n=∑i∈Finset.range n,mass (s+2*i) (p (s+2*i)) := by
  induction n generalizing s with
  | zero => simp [later]
  | succ n ih =>
    rw [later,ih,Finset.sum_range_succ']
    simp only [Nat.mul_zero,Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show s+2+2*i=s+2*(i+1) by omega]

end CanonicalPremerge

namespace PremergeNumeric
open Finset

/-- A product of factors 1+t and their reciprocals lies between 1-s and
1/(1-s), where s is the sum of the nonnegative perturbations. -/
theorem signed_product {ι : Type*} (S : Finset ι) (t f : ι → ℚ)
    (nonneg : ∀i∈S,0 ≤ t i)
    (forms : ∀i∈S,f i=1+t i ∨ f i=(1+t i)⁻¹)
    (small : (∑i∈S,t i)<1) :
    1-(∑i∈S,t i) ≤ ∏i∈S,f i ∧ (∏i∈S,f i)≤1/(1-∑i∈S,t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi] at small ⊢
    rw [prod_insert hi]
    have x := nonneg i (mem_insert_self ..)
    have z := sum_nonneg (s:=S) (f:=t) (fun j hj => nonneg j (mem_insert_of_mem hj))
    have h := ih (fun j hj => nonneg j (mem_insert_of_mem hj))
      (fun j hj => forms j (mem_insert_of_mem hj)) (by linarith)
    have unit : 0<1+t i := by linarith
    have lo : 1-t i ≤ f i := by
      rcases forms i (mem_insert_self ..) with eq|eq
      · rw [eq]; linarith
      · rw [eq,←one_div,le_div_iff₀ unit]; nlinarith [sq_nonneg (t i)]
    have upper : f i ≤ 1+t i := by
      rcases forms i (mem_insert_self ..) with eq|eq
      · exact eq.le
      · rw [eq,←one_div,div_le_iff₀ unit]; nlinarith [sq_nonneg (t i)]
    have posprod : 0≤∏j∈S,f j := by linarith [h.1]
    constructor
    · have cmp := mul_le_mul lo h.1 (by linarith) (by linarith : 0 ≤ f i)
      nlinarith [mul_nonneg x z]
    · apply (le_div_iff₀ (by linarith)).mpr
      have cmp := mul_le_mul_of_nonneg_right upper posprod
      have top := (le_div_iff₀ (by linarith)).mp h.2
      calc (f i*(∏j∈S,f j))*(1-(t i+∑j∈S,t j)) ≤
              ((1+t i)*(∏j∈S,f j))*(1-(t i+∑j∈S,t j)) :=
                mul_le_mul_of_nonneg_right cmp (by linarith)
           _ ≤ (∏j∈S,f j)*(1-∑j∈S,t j) := by
              have loss : (1+t i)*(1-(t i+∑j∈S,t j))≤1-∑j∈S,t j := by
                nlinarith [sq_nonneg (t i),mul_nonneg x z]
              nlinarith [mul_le_mul_of_nonneg_left loss posprod]
           _ ≤ 1 := top


private theorem euler_linear {ι : Type*} (P : Finset ι) (r : ι → ℚ)
    (pos : ∀ q ∈ P, 0 ≤ r q) : 1+(∑ q ∈ P, r q) ≤ ∏ q ∈ P, (1+r q) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P h ih =>
    rw [sum_insert h,prod_insert h]
    have r0 := pos q (mem_insert_self ..)
    have old := fun t ht => pos t (mem_insert_of_mem ht)
    have lin := ih old
    have s0 := sum_nonneg old
    nlinarith [mul_nonneg r0 s0, mul_le_mul_of_nonneg_left lin (show 0 ≤ 1+r q by linarith)]

/-- The two geometric path estimates suffice to put the dyadic weight
within 4/X of one, uniformly in the number of branches. -/
theorem path_weight_window {ι : Type*} (P : Finset ι) (r : ι → ℚ)
    (pos : ∀ q ∈ P, 0 ≤ r q) {u W : ℚ} (up : 0 < u) (small : u ≤ 1/256)
    (lo : 1+u-3*u^5 ≤ ∏ q ∈ P,(1+r q)) (hi : (∏ q ∈ P,(1+r q)) < 1+u)
    (pre : W*u ≤ ∑ q ∈ P, r q)
    (cover : (∑ q ∈ P,r q)*(1-u) ≤ W*u+u^2) :
    1-4*u ≤ W ∧ W < 1 := by
  let A := ∑ q ∈ P, r q
  let M := ∏ q ∈ P,(1+r q)
  have linear : 1+A ≤ M := euler_linear P r pos
  have au : A < u := by linarith
  have a0 : 0 ≤ A := sum_nonneg pos
  have product := (signed_product P r (fun q => 1+r q) pos (fun _ _ => Or.inl rfl)
    (show A < 1 by linarith)).2
  have mulBound : M*(1-A) ≤ 1 := (le_div_iff₀ (show 0 < 1-A by linarith)).mp product
  have ma : M*A ≤ (1+u)*A := mul_le_mul_of_nonneg_right hi.le a0
  have ua : u*A ≤ u*u := mul_le_mul_of_nonneg_left au.le up.le
  have p3 : u^3 ≤ (1/256:ℚ)^3 := pow_le_pow_left₀ up.le small 3
  have err : 3*u^5 ≤ u^2 := by
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-3*u^3 by norm_num at p3; linarith)]
  change 1+u-3*u^5 ≤ M at lo
  change A*(1-u) ≤ W*u+u^2 at cover
  change W*u ≤ A at pre
  constructor
  · apply (mul_le_mul_iff_left₀ up).mp
    nlinarith [mulBound,ma,ua]
  · apply (mul_lt_mul_iff_left₀ up).mp
    nlinarith


/-- A pre-merge prefix estimate and a first-merge cover rule out a
nonsquarefree uncharged odd-support fibre once the finite table is supplied. -/
theorem forest_window_contradiction {ι : Type*} (P : Finset ι) (r : ι → ℚ)
    (pos : ∀ q ∈ P, 0 ≤ r q) {X W L H : ℚ} (large : 1536 < X)
    (massLo : 1+1/X-3*(1/X)^5 ≤ ∏q∈P,(1+r q))
    (massHi : (∏q∈P,(1+r q)) < 1+1/X)
    (partition : (∑q∈P,r q)=L+H) (mergedNonneg : 0 ≤ H)
    (preLo : W/X ≤ L) (preHi : L*(X-1) ≤ W)
    (merged : H ≤ 1/(X*(X-1))) (table : W<1 → W≤383/384) : False := by
  have xp : 0 < X := by linarith
  have xm : 0 < X-1 := by linarith
  have small : 1/X ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have low : W*(1/X) ≤ ∑q∈P,r q := by rw [partition]; simpa [div_eq_mul_inv] using (by linarith : W/X ≤ L+H)
  have high : (∑q∈P,r q)*(1-1/X) ≤ W*(1/X)+(1/X)^2 := by
    have budget := (le_div_iff₀ (mul_pos xp xm)).mp merged
    rw [partition]
    field_simp [xp.ne']
    nlinarith [mul_le_mul_of_nonneg_right preHi xp.le]
  obtain ⟨l,h⟩ := path_weight_window P r pos (one_div_pos.mpr xp) small massLo massHi low high
  have t := table h
  have eps : 4*(1/X) < 1/384 := by
    field_simp [xp.ne']
    linarith
  linarith
end PremergeNumeric
namespace CanonicalPremerge
open FibreByteTable Finset
private theorem row_bounds {X : ℕ} (big : 1 < X) (bs : List ℕ) (q s : ℕ)
    (ip : integerPath q bs) (nd : (labels q bs).Nodup)
    (lo : 2^s*(X-1)+1 ≤ q) (hi : q ≤ 2^s*X) :
    pathMass s bs/(X:ℚ) ≤ ∑p∈(labels q bs).toFinset, 1/(p:ℚ) ∧
    (∑p∈(labels q bs).toFinset, 1/(p:ℚ))*((X:ℚ)-1) ≤ pathMass s bs := by
  have pt {p t : ℕ} (l : 2^t*(X-1)+1 ≤ p) (h : p≤2^t*X) :
      delta t/(X:ℚ) ≤ 1/(p:ℚ) ∧ (1/(p:ℚ))*((X:ℚ)-1) ≤ delta t := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (show 0 < p by omega)
    have up : (p:ℚ)≤(2:ℚ)^t*X := by exact_mod_cast h
    have dn : (2:ℚ)^t*((X-1:ℕ):ℚ) ≤ p := by exact_mod_cast (show 2^t*(X-1) ≤ p by omega)
    rw [Nat.cast_sub (show 1 ≤ X by omega),Nat.cast_one] at dn
    simp only [delta,div_pow,one_pow,div_div]
    constructor
    · exact one_div_le_one_div_of_le pos up
    · rw [one_div_mul_eq_div]
      apply (div_le_div_iff₀ pos (by positivity)).mpr
      simpa only [one_mul,mul_one,mul_comm] using dn
  induction bs generalizing q s with
  | nil => simpa [labels,pathMass] using pt lo hi
  | cons b bs ih =>
    obtain ⟨_,odd,tail⟩ := ip
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have ne : q ∉ (labels (2^b*q-1) bs).toFinset := by simpa using fresh
    have bp : 2 ≤ 2^b := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (by omega)
    have a := Nat.mul_le_mul_left (2^b) lo
    have h := Nat.mul_le_mul_left (2^b) hi
    rw [Nat.mul_add,Nat.mul_one] at a
    have lower : 2^(s+b)*(X-1)+1 ≤ 2^b*q-1 := by
      rw [Nat.add_comm s b,pow_add,Nat.mul_assoc]
      omega
    have upper : 2^b*q-1 ≤ 2^(s+b)*X := by
      rw [Nat.add_comm s b,pow_add,Nat.mul_assoc]
      omega
    have tailBound := ih _ _ tail nd' lower upper
    obtain ⟨a1,a2⟩ := pt lo hi
    simp only [labels,List.toFinset_cons,sum_insert ne,pathMass,add_div,add_mul]
    exact ⟨add_le_add a1 tailBound.1,add_le_add a2 tailBound.2⟩

theorem actual_row_bounds {T v} (F : Data T v) (big : 1<256^v) (s : ℕ) (sp : 0 < s) :
    mass s (slot T v s)/(256^v:ℕ) ≤ ∑p∈slotSet T v s,1/(p:ℚ) ∧
    (∑p∈slotSet T v s,1/(p:ℚ))*(((256^v:ℕ):ℚ)-1) ≤ mass s (slot T v s) := by
  classical
  by_cases yes : leaf T (start v s)
  · have eq : slot T v s=some (trail T (start v s) (T.sup id)) := by simp [slot,yes]
    have pow : 2 ≤ 2^s := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) sp
    have scale : 2^s*(256^v-1)+2^s=2^s*256^v := by
      rw [← Nat.mul_succ]; congr 1; omega
    have lo : 2^s*(256^v-1)+1 ≤ start v s := by unfold start; omega
    simpa only [slotSet,eq,mass] using row_bounds big _ _ s (trail_integer F _ _ yes.1)
      (labels_nodup F _ _) lo (by unfold start; omega)
  · simp [slotSet,slot,yes,mass]
end CanonicalPremerge

namespace CanonicalPremerge
open FibreByteTable Finset
/-- Sum over the actual partition into distinct pre-merge paths. -/
theorem unary_reciprocals {T v} (F : Data T v) (big : 1<256^v) :
    weight T v/((256^v:ℕ):ℚ) ≤ ∑p∈T.filter (premerge T),1/(p:ℚ) ∧
    (∑p∈T.filter (premerge T),1/(p:ℚ))*(((256^v:ℕ):ℚ)-1) ≤ weight T v := by
  classical
  rw [sum_premerge F]
  unfold weight
  rw [later_sum,Finset.sum_div,Finset.sum_mul]
  exact ⟨sum_le_sum (fun i _ => (actual_row_bounds F big (1+2*i) (by omega)).1),
    sum_le_sum (fun i _ => (actual_row_bounds F big (1+2*i) (by omega)).2)⟩
end CanonicalPremerge
namespace CanonicalPremerge
open Finset
/-- Total reciprocal contribution of all non-unary vertices, allowing
arbitrary branching, obtained from the exact first-merge partition. -/
theorem merged_reciprocals {T v} (F : Data T v) (big : 1 < 256^v) :
    ∑ p ∈ T.filter (fun x => ¬premerge T x), 1/(p:ℚ) ≤
      2/((2*(256^v)*(256^v-1):ℕ):ℚ) := by
  classical
  let X : ℕ := 256^v
  let B := 2*X*(X-1)
  let E (s : ℕ) := ∃ z c, firstMerge T (start v s) c z
  let L := (range (T.sup id+2)).filter (fun s => 0 < s ∧ E s)
  let z (s : ℕ) := if h : E s then h.choose else 0
  have witness (s) (hs : E s) : ∃c, firstMerge T (start v s) c (z s) := by
    simpa [z,hs] using hs.choose_spec
  have bp : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) (by omega : 0 < X)) (by omega : 0 < X-1)
  apply MergedPathEstimate.iterate_sum (L:=L) z (parent T) bp
    (fun s hs => (mem_filter.mp hs).2.1)
  · intro s hs
    obtain ⟨_,sp,live⟩ := mem_filter.mp hs
    obtain ⟨c,first⟩ := witness s live
    have sz := firstMerge_size F first
    have pos : 0<2^s*X := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have leafEq : start v s+1=2^s*X := by unfold start; change 2^s*X-1+1=_; omega
    have rem : X-1+1=X := by omega
    have scale : 2^s*(X-1)+2^s=2^s*X := by rw [← Nat.mul_succ]; exact congrArg _ rem
    have ple : 2≤2^s := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) sp
    have low : 2^s*(X-1) ≤ start v s := by omega
    have ge := Nat.mul_le_mul_left (2*X) low
    change 2*X*start v s ≤ z s-1 at sz
    have strict : 0<2*X*start v s := Nat.mul_pos (by positivity) (by omega)
    dsimp [B]
    nlinarith [ge,sz,show z s-1+1=z s by omega]
  · exact parent_doubles F
  · intro p hp
    obtain ⟨mem,no⟩ := mem_filter.mp hp
    obtain ⟨l,c,d,w,hl,u,cd,ce,de,up⟩ := (partition_first_merge F mem).mp no
    obtain ⟨s,sp,eq⟩ := leaf_form F hl
    have leafE : start v s=l := by unfold start; omega
    have f : firstMerge T (start v s) c w := by rw [leafE]; exact ⟨hl,u,ce,d,cd,de⟩
    have ex : E s := ⟨w,c,f⟩
    have bd := slot_bound F (show leaf T (start v s) by rwa [leafE])
    have sl : s∈L := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ex⟩
    obtain ⟨c',fl⟩ := witness s ex
    have same := (firstMerge_unique F fl f).2
    exact ⟨s,sl,by rw [same]; exact full_ancestry F up⟩
end CanonicalPremerge
namespace CanonicalPremerge
open Finset
/-- An ordinary forest satisfying the uncharged balance conditions cannot
lie in the cyclotomic mass window of an odd-sign nonsquarefree index. -/
theorem nonsquarefree_impossible {T v} (F : Data T v) (big : 5 ≤ v) (rem : v%3≠0)
    (massLo : 1+1/(256:ℚ)^v-3*(1/(256:ℚ)^v)^5 ≤ ∏q∈T,(1+1/(q:ℚ)))
    (massHi : (∏q∈T,(1+1/(q:ℚ))) < 1+1/(256:ℚ)^v) : False := by
  classical
  let X : ℕ := 256^v
  have size : 1536 < X := by
    have h := Nat.pow_le_pow_right (n:=256) (by decide) big
    dsimp [X]
    omega
  have xpos : 1 < X := by omega
  let L := ∑q∈T.filter (premerge T),1/(q:ℚ)
  let H := ∑q∈T.filter (fun x => ¬premerge T x),1/(q:ℚ)
  have pre := unary_reciprocals F xpos
  have merge := merged_reciprocals F xpos
  have cast : ((X:ℕ):ℚ)=(256:ℚ)^v := by simp [X]
  apply PremergeNumeric.forest_window_contradiction T (fun q => 1/(q:ℚ))
    (fun _ _ => by positivity) (W:=weight T v) (L:=L) (H:=H) (X:=(X:ℚ))
  · exact_mod_cast size
  · simpa only [cast] using massLo
  · simpa only [cast] using massHi
  · exact (sum_filter_add_sum_filter_not T (premerge T) (fun q => 1/(q:ℚ))).symm
  · exact sum_nonneg (fun _ _ => by positivity)
  · exact pre.1
  · exact pre.2
  · have xx : (0:ℚ) < X := by exact_mod_cast (show 0 < X by omega)
    have xm : (0:ℚ)<(X:ℚ)-1 := sub_pos.mpr (by exact_mod_cast xpos)
    change H ≤ 2/((2*X*(X-1):ℕ):ℚ) at merge
    apply merge.trans_eq
    push_cast [Nat.cast_sub (show 1 ≤ X by omega)]
    field_simp
  · exact canonical_gap F rem
end CanonicalPremerge
end

section
namespace Fixed257ActualDivisorCount
open Finset ArithmeticFunction UniqueFactorizationMonoid BinaryFibreFactorization
open Fixed257CanonicalFibre

private theorem mass_product {P : Finset ℕ} {d : ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) :
    mass P d = ∏p∈vertices P d,(1+1/(p:ℚ)) := by
  classical
  have sub : vertices P d ⊆ P := Finset.filter_subset _ _
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p (sub hp)).1.ne_zero
  rw [add_div, div_self nz]

/-- A zero-charge fibre of sufficiently small mass is a closed ordinary forest.
The Euler bound forces every vertex above X; closure excludes residue 2 modulo 3. -/
private theorem local_forest {m e d X : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (zero : charge P d=0) (x3 : 3 ≤ X)
    (high : (∏p∈vertices P d,(1+1/(p:ℚ))) < 1+1/(X:ℚ)) :
    let T := vertices P d
    (∀p∈T,p.Prime ∧ X < p ∧ p%3=1) ∧
    (∀p∈T,∀r,r.Prime → r≠2 → r∣p+1 → r∈T) ∧
    (∀q∈T,∀p∈T,¬q*q∣p+1) ∧
    (∀q∈T,∀p∈T,∀z∈T,q∣p+1 → q∣z+1 → p=z) := by
  classical
  let T := vertices P d
  have sub : T⊆P := Finset.filter_subset _ _
  have size (p : ℕ) (hp : p∈T) : X < p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (hP p (sub hp)).1.pos
    have lower : 1+1/(p:ℚ) ≤ ∏q∈T,(1+1/(q:ℚ)) := by
      rw [← Finset.mul_prod_erase T (fun q : ℕ => 1+1/(q:ℚ)) hp]
      exact le_mul_of_one_le_right (by positivity)
        (Finset.one_le_prod (fun q _ => le_add_of_nonneg_right (by positivity)))
    by_contra! notBig
    have rev := one_div_le_one_div_of_le pos (by exact_mod_cast notBig : (p:ℚ) ≤ X)
    exact (lt_of_le_of_lt lower high).not_ge (by linarith)
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (dvd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow dvd))
  have primes (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have outside {p : ℕ} (hp : p∈P) : p∉({257}:Finset ℕ) := by simpa using (hP p hp).2.2
  obtain ⟨shift,_,own,_,_,simple,_,_⟩ := OriginalSupply.facts primes core bal
  have no257 (p : ℕ) (hp : p∈T) : ¬257∣p+1 := by
    intro dv
    have one : 1≤(p+1).factorization 257 :=
      (hz.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp dv
    have bound := Finset.single_le_sum (s:=T) (f:=fun q : ℕ => (q+1).factorization 257)
      (fun _ _ => Nat.zero_le _) hp
    have impossible : 1≤0 := (one.trans bound).trans_eq zero
    exact (by decide : ¬1≤0) impossible
  have closed (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q.Prime) (q2 : q≠2) (dvd : q∣p+1) : q∈T := by
    have q257 : q≠257 := fun eq => no257 p hp (eq ▸ dvd)
    have qP := shift q hq q2 (by simpa using q257) p (sub hp) dvd
    obtain ⟨pP,b,bP,bd,walk⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨qP,b,bP,bd,walk.tail ⟨pP,qP,dvd⟩⟩
  refine ⟨?_,closed,?_,?_⟩
  · intro p hp
    have pp := (hP p (sub hp)).1
    have px := size p hp
    refine ⟨pp,px,?_⟩
    have nonzero : p%3≠0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    by_contra! no
    have dvd : 3∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have small := size 3 (closed p hp 3 (by decide) (by decide) dvd)
    omega
  · intro q hq p hp
    exact simple q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (outside (sub hq)) p (sub hp)
  · intro q hq p hp r hr
    exact own q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (outside (sub hq)) p (sub hp) r (sub hr)

/-- Every nontrivial negative-Möbius divisor label spends a copy of 257 in its actual shifts. -/
theorem odd_pays {m e : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) :
    ∀d∈m.divisors.erase 1, ArithmeticFunction.moebius (radical d) = -1 → 0 < charge P d := by
  intro d hd sign
  by_contra! notPos
  have zero : charge P d=0 := by omega
  let v := d/radical d
  let X : ℕ := 256^v
  let T := vertices P d
  have dm := Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)
  have dp := Nat.pos_of_mem_divisors (mem_of_mem_erase hd)
  have fact : v*radical d=d := Nat.div_mul_cancel radical_dvd_self
  have vd : v∣d := ⟨radical d,fact.symm⟩
  have vp : 0 < v := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,zero_mul] at fact
    omega
  have xp : 256 ≤ X := Nat.le_self_pow vp.ne' 256
  have rem : v%3≠0 := fun h => no_three odd hP bal ((Nat.dvd_of_mod_eq_zero h).trans (vd.trans dm))
  obtain ⟨lo,hi⟩ := uncharged_odd_window odd hP bal seed hd sign zero
  change 1+1/(X:ℚ)-3*(1/(X:ℚ))^5 ≤ mass P d at lo
  change mass P d < 1+1/(X:ℚ) at hi
  rw [mass_product hP] at lo hi
  obtain ⟨label,closed,simple,own⟩ := local_forest hP bal zero (by omega : 3 ≤ X) hi
  by_cases one : v=1
  · have base : X=256 := by simp [X,one]
    apply SquarefreeOddMobiusFibre.impossible_of_closed (T:=T)
      (fun p hp => by simpa only [base] using label p hp) closed own
    rw [show (1+1/256-3/256^5:ℚ) = 1+1/256-3*(1/256)^5 by norm_num]
    simpa only [base,Nat.cast_ofNat] using lo
  · obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd one
    have lower := (label_minFac odd hP bal hd).trans
      (Nat.minFac_le_of_dvd hp.two_le (pv.trans vd))
    have big : 5 ≤ v := lower.trans (Nat.le_of_dvd vp pv)
    have huge : 15015 < X := by
      have bound := Nat.pow_le_pow_right (n:=256) (by decide) big
      dsimp [X]
      omega
    have data : CanonicalPremerge.Data T v := by
      refine ⟨?_,closed,simple,own⟩
      intro p hp
      obtain ⟨pPrime,px,res⟩ := label p hp
      exact ⟨pPrime,huge.trans px,px,res⟩
    apply CanonicalPremerge.nonsquarefree_impossible data big rem
    · simpa only [X,Nat.cast_pow,Nat.cast_ofNat] using lo
    · simpa only [X,Nat.cast_pow,Nat.cast_ofNat] using hi

/-- The binary exponent has at most `e` divisor labels in the original 257 balance. -/
theorem divisor_count_from_balance {m e : ℕ} {P : Finset ℕ} (odd : Odd m) (he : 0 < e)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) : m.divisors.card ≤ e :=
  tau_of_odd_obstruction odd he hP bal seed (odd_pays odd hP bal seed)

end Fixed257ActualDivisorCount
end

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3 (exclude_seed_multiple seed_valuation)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2.H1 := by
  intro n hn sole ha _even
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' sole
  obtain ⟨hP,balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  change (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) at balance
  obtain ⟨_,root,unique,_⟩ := facts hP (prime_dvd_prime_pow hz) balance
  have notDvd := exclude_seed_multiple (P:=P) ha
    (fun p pp p2 p257 => root p pp p2 (by simpa only [Finset.mem_singleton] using p257))
    (unique 3 (by decide) (by decide) (by decide))
  have seed : (2^a+1).factorization 257=1 := seed_valuation ha notDvd
  have he : 0 < e := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have ordinary (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(hP p hp).1,(hP p hp).2,fun h => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr h)⟩
  let m := a/8
  have residue : a%16=8 := ha
  have odd : Odd m := ⟨a/16,by dsimp [m]; omega⟩
  have split : a=8*m := by dsimp [m]; omega
  rw [split] at balance seed
  exact Fixed257ActualDivisorCount.divisor_count_from_balance odd he ordinary balance seed
