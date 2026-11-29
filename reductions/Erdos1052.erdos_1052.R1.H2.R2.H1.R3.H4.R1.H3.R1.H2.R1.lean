import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R1
import Mathlib

-- Credit: @rodolfoquint

/-!
# Three remaining profiles for the odd dyadic exponent

The Euler product and the exact 3-adic charge restrict the prime powers
of a hypothetical unitary perfect number. When the exponent of 3 is 2,
the prime 5 is forced. If 5 occurs simply, at least fifteen other-than-2,3
primes are simple. If 5 repeats, at least seventeen are simple. At larger
even ternary exponents, at least nine are simple, increasing to fourteen
when 5 has exponent different from one.

The proof uses the fixed Euler factors from @scott-cmd11's #63393 and
the unitary product from its ancestors. The numerical comparisons bound
all repeated odd components by their square Euler factors, then maximize
the correction from simple primes over their allowed congruence classes.
The tail beyond 100 is bounded by telescoping. Each remaining subproblem
retains the full hypotheses and seeks a uniform upper bound on v₂(n).
-/
section
/- A finite square-reciprocal product bound. The tail estimate applies to
arbitrary distinct natural numbers, so it needs no prime-distribution result.
Its induction is the telescoping comparison with g(m) = 1 + 1/(m-1).
The application separates the complete prime head below 101. -/

namespace PrimeSquareTail
open Finset

private theorem telescoping_step {x : ℚ} (hx : 1 < x) :
    (1 + 1 / x^2) * (1 + 1 / x) ≤ 1 + 1 / (x-1) := by
  have x0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have xm0 : x-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
  have identity : (1 + 1 / (x-1)) - (1 + 1 / x^2) * (1 + 1 / x) =
      1 / (x^3 * (x-1)) := by
    field_simp
    ring
  have non : (0:ℚ) ≤ 1 / (x^3 * (x-1)) := by positivity
  linarith only [identity, non]

/-- A finite tail of the square-reciprocal product, with no primality premise. -/
theorem tail_bound (P : Finset ℕ) {k : ℕ} (hk : 2 ≤ k)
    (hfloor : ∀ p ∈ P, k ≤ p) :
    (∏ p ∈ P, (1 + (1:ℚ)/(p:ℚ)^2)) ≤ 1 + 1/((k:ℚ)-1) := by
  induction P using Finset.induction_on_min generalizing k with
  | empty =>
      simp only [prod_empty]
      have kq : (2:ℚ) ≤ k := by exact_mod_cast hk
      have non : (0:ℚ) ≤ 1/((k:ℚ)-1) := div_nonneg zero_le_one (by linarith)
      linarith
  | insert a P hmin ih =>
      have ha : k ≤ a := hfloor a (mem_insert_self _ _)
      have haq : (2:ℚ) ≤ a := by exact_mod_cast hk.trans ha
      have htail := ih (k:=a+1) (by omega)
        (fun p hp => Nat.succ_le_of_lt (hmin p hp))
      have hnot : a ∉ P := fun h => (hmin a h).false
      rw [prod_insert hnot]
      have cast : ((a+1:ℕ):ℚ)-1 = a := by push_cast;ring
      rw [cast] at htail
      have step := telescoping_step (x:=(a:ℚ)) (by linarith)
      have kq : (2:ℚ) ≤ k := by exact_mod_cast hk
      have kaq : (k:ℚ) ≤ a := by exact_mod_cast ha
      calc
        _ ≤ (1 + (1:ℚ)/(a:ℚ)^2) * (1 + 1/(a:ℚ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
        _ ≤ 1 + 1/((a:ℚ)-1) := step
        _ ≤ 1 + 1/((k:ℚ)-1) := by
          exact add_le_add le_rfl
            (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))

/-- The exact finite prime head and a uniform rational tail. -/
theorem head_tail_bound {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) :
    (∏ p ∈ P, (1 + (1:ℚ)/(p:ℚ)^2)) ≤
      (∏ p ∈ ({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97} : Finset ℕ),
        (1 + (1:ℚ)/(p:ℚ)^2)) * (101/100) := by
  let H : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}
  have table : ∀ p : Fin 101, 5 ≤ p.val → p.val.Prime → p.val ∈ H := by decide +kernel
  have incl : P.filter (fun p => p<101) ⊆ H := by
    intro p pm
    obtain ⟨pP,plt⟩ := mem_filter.mp pm
    exact table ⟨p,plt⟩ (h5 p pP) (hp p pP)
  have head := Finset.prod_le_prod_of_subset_of_one_le
    (f:=fun p : ℕ => 1 + (1:ℚ)/(p:ℚ)^2) incl
    (fun _ _ => by positivity)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  have tail := tail_bound (P.filter (fun p => ¬p<101)) (k:=101) (by decide)
    (fun p pm => Nat.le_of_not_gt (mem_filter.mp pm).2)
  norm_num only at tail
  rw [←prod_filter_mul_prod_filter_not P (fun p => p<101)]
  exact mul_le_mul head tail (by positivity) (by positivity)

end PrimeSquareTail
end

section
/-
Rational interfaces for the odd binary exponent / even three-exponent branch
of Erdős 1052, exact child H2 of PR #63393. The lower bound is the elementary
Euler-factor estimate at a=5,e=2. The product comparison adapts the team's
previous SparseAbundance.large_ratio_bound, separating every simple prime's
exact gain from the square ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)). These statements are Mathlib-only and do
not assert a uniform bound on the dyadic exponent.
-/

namespace Erdos1052EvenThree

theorem inverse_power_antitone {p e f : ℕ} (hp : 1 ≤ p) (hef : e ≤ f) :
    1 + ((p : ℚ)^f)⁻¹ ≤ 1 + ((p : ℚ)^e)⁻¹ := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hz : (0 : ℚ) < p := lt_of_lt_of_le zero_lt_one hp'
  exact add_le_add_right (inv_anti₀ (pow_pos hz _) (pow_le_pow_right₀ hp' hef)) 1

/-- The tail after the 2- and 3-components must contribute at least 96/55. -/
theorem tail_ratio_lower {a e : ℕ} {T : ℚ} (ha : 5 ≤ a) (he : 2 ≤ e)
    (hT : 0 ≤ T)
    (hbalance : (1 + ((2 : ℚ)^a)⁻¹) * (1 + ((3 : ℚ)^e)⁻¹) * T = 2) :
    (96 : ℚ)/55 ≤ T := by
  have htwo := inverse_power_antitone (p:=2) (by decide) ha
  have hthree := inverse_power_antitone (p:=3) (by decide) he
  norm_num at htwo hthree
  have hprod : (1 + ((2 : ℚ)^a)⁻¹) * (1 + ((3 : ℚ)^e)⁻¹) ≤ 55/48 := by
    have h := mul_le_mul htwo hthree (by positivity) (by norm_num)
    norm_num at h
    exact h
  have h := mul_le_mul_of_nonneg_right hprod hT
  rw [hbalance] at h
  linarith

/-- A repeated exponent is bounded by its square factor; a simple exponent
contributes its exact ratio relative to that ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)). -/
theorem ratio_square_simple_bound (P : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ P, 1 ≤ p) (hf : ∀ p ∈ P, 1 ≤ f p) :
    (∏ p ∈ P, (1 + ((p : ℚ)^(f p))⁻¹)) ≤
      (∏ p ∈ P, (1 + ((p : ℚ)^2)⁻¹)) *
      ∏ p ∈ P.filter (fun p => f p=1),
        (1 + (p : ℚ)⁻¹) / (1 + ((p : ℚ)^2)⁻¹) := by
  have point (p : ℕ) (hpm : p ∈ P) :
      1 + ((p : ℚ)^(f p))⁻¹ ≤
      (1 + ((p : ℚ)^2)⁻¹) *
        (if f p=1 then (1 + (p : ℚ)⁻¹)/(1 + ((p : ℚ)^2)⁻¹) else 1) := by
    by_cases he : f p=1
    · rw [if_pos he, he, pow_one]
      have hpos : (0 : ℚ) < 1 + ((p : ℚ)^2)⁻¹ := by positivity
      rw [mul_div_cancel₀ _ hpos.ne']
    · rw [if_neg he, mul_one]
      exact inverse_power_antitone (hp p hpm) (by have := hf p hpm; omega)
  have h := Finset.prod_le_prod (fun p (_ : p ∈ P) =>
    show (0 : ℚ) ≤ 1 + ((p : ℚ)^(f p))⁻¹ by positivity) point
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter] at h
  exact h

/-- The exact tail set in #63393.H2 satisfies the generic comparison. -/
theorem physical_ratio_square_simple_bound (n : ℕ) :
    (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ)^n.factorization p)⁻¹)) ≤
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ)^2)⁻¹)) *
      ∏ p ∈ ((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1),
        (1 + (p : ℚ)⁻¹)/(1 + ((p : ℚ)^2)⁻¹) := by
  apply ratio_square_simple_bound
  · intro p hp
    have hm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    exact (Nat.prime_of_mem_primeFactors hm).one_lt.le
  · intro p hp
    have hm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)


/-- Lower bound in the literal tail-set notation of the registered target. -/
theorem physical_tail_ratio_lower {n : ℕ}
    (ha : 5 ≤ padicValNat 2 n) (he : 2 ≤ n.factorization 3)
    (hbalance : (1 + ((2 : ℚ)^padicValNat 2 n)⁻¹) *
      (1 + ((3 : ℚ)^n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3,
        (1 + ((p : ℚ)^n.factorization p)⁻¹)) = 2) :
    (96 : ℚ)/55 ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3,
      (1 + ((p : ℚ)^n.factorization p)⁻¹) := by
  exact tail_ratio_lower ha he (Finset.prod_nonneg (fun _ _ => by positivity)) hbalance

/-- Every prime in this tail is at least five and has a positive actual exponent. -/
theorem tail_prime_members (n : ℕ) :
    ∀ p ∈ (n.primeFactors.erase 2).erase 3,
      p.Prime ∧ 5 ≤ p ∧ 0 < n.factorization p := by
  intro p hp
  obtain ⟨hp3, hp'⟩ := Finset.mem_erase.mp hp
  obtain ⟨hp2, hm⟩ := Finset.mem_erase.mp hp'
  have hprime := Nat.prime_of_mem_primeFactors hm
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hprime
  have hge := hprime.two_le
  exact ⟨hprime, by omega, hpos⟩

end Erdos1052EvenThree
end

section
/-
# Exhausting the ternary component when its exponent is two

This uses the registered unitary product identity and the odd-binary-seed
congruence from the ancestry of @scott-cmd11's reduction #63393.
The argument counts three distinct unitary components, without assuming that
three is the only repeated odd prime. No uniform exponent bound is asserted.
-/

namespace Erdos1052EvenThreeCharge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2

/-- Once the binary seed and simple five occupy the two ternary charges,
any further odd component divisible by three is impossible. -/
theorem component_not_dvd_three {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (he : n.factorization 3 = 2)
    (hfive : 5 ∣ n) (hefive : n.factorization 5 = 1)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    ¬ 3 ∣ 1 + q ^ n.factorization q := by
  intro hthree
  have hn0 : n ≠ 0 := hn.2.ne'
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by
        simpa [Nat.factorization_def n Nat.prime_two] using
          two_dvd_of_isUnitaryPerfect hn), hn0⟩
  have hfive' : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, hfive, hn0⟩
  let T : Finset ℕ := {2, 5, q}
  have hT : T ⊆ n.primeFactors := by
    intro p hp
    simp only [T,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact htwo
    · exact hfive'
    · exact hq
  have hd : ∀ p ∈ T, 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    simp only [T,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [Nat.factorization_def n Nat.prime_two,add_comm] using
        three_dvd_two_pow_odd_add_one ha
    · norm_num [hefive]
    · exact hthree
  have h27 : 3 ^ T.card ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ hd).trans
      (prod_dvd_prod_of_subset _ _ _ hT)
  have hcard : T.card = 3 := by
    simp [T,hq2.symm,hq5.symm]
  rw [hcard] at h27
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization
    (by positivity : 2 * n ≠ 0)).mp h27
  rw [Nat.factorization_mul (by decide) hn0] at hval
  norm_num [Finsupp.add_apply,he] at hval

/-- In particular, five is the unique simple odd prime congruent to two
modulo three in the actual support. -/
theorem simple_residue_two_eq_five {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (he : n.factorization 3 = 2)
    (hfive : 5 ∣ n) (hefive : n.factorization 5 = 1)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2)
    (heq : n.factorization q = 1) (hq3 : q % 3 = 2) : q = 5 := by
  by_contra hq5
  apply component_not_dvd_three hn ha he hfive hefive hq hq2 hq5
  rw [heq, pow_one]
  exact Nat.dvd_of_mod_eq_zero (by omega)

end Erdos1052EvenThreeCharge
end

section
/- At most five simple odd primes outside 3 contribute at most the
multiplicative correction from the five smallest eligible primes. -/
namespace FiveSimple
open Finset


private theorem formula {p : ℕ} (h : 5≤p) :
    (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p = ((p:ℚ)^2+p)/((p:ℚ)^2+1) := by
  have hp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  dsimp only
  field_simp

private theorem tail {p : ℕ} (hp : 17≤p) : (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p ≤ (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) 17 := by
  rw [formula (by omega : 5≤p)]
  norm_num
  have hq : (17:ℚ)≤p := by exact_mod_cast hp
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg ((p:ℚ)-17)]

theorem cap {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime ∧ 5≤p) (hc : T.card≤5) :
    (∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) ≤ ∏p∈({5,7,11,13,17}:Finset ℕ),(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p := by
  let Q : Finset ℕ := {5,7,11,13}
  let c := (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) 17
  let f := fun p : ℕ => (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p/c
  have cp : 1≤c := by norm_num [c]
  have cp0 : 0<c := zero_lt_one.trans_le cp
  have pos {p : ℕ} (hp : p∈T) : 0≤f p := by
    have b := (pr p hp).2
    dsimp [f]
    positivity
  have small {p : ℕ} (hm : p∈Q) : 1≤f p := by
    simp only [Q,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> norm_num [c,f]
  have outside {p : ℕ} (hp : p∈T) (hn : p∉Q) : f p≤1 := by
    have lo : 17≤p := by
      by_contra! lt
      have ⟨a,b⟩ := pr p hp
      interval_cases p <;> norm_num [Q] at *
    apply (div_le_one cp0).mpr (tail lo)
  have ia : T∩Q ⊆ T := inter_subset_left
  have lhs : (∏p∈T,f p) ≤ ∏p∈Q, f p := by
    rw [← prod_sdiff ia]
    have lp : 0≤∏p∈T∩Q,f p := prod_nonneg (fun _ h => pos (mem_inter.mp h).1)
    have rem : (∏p∈T\(T∩Q), f p) ≤ 1 :=
      prod_le_one (fun _ h => pos (mem_sdiff.mp h).1) (fun p h => by
        have ht := (mem_sdiff.mp h).1
        exact outside ht (fun hq => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨ht,hq⟩)))
    calc _ ≤ 1*(∏p∈T∩Q,f p) := mul_le_mul_of_nonneg_right rem lp
         _ ≤ _ := by
           rw [one_mul]
           exact prod_le_prod_of_subset_of_one_le inter_subset_right
             (fun _ h => pos (mem_inter.mp h).1) (fun _ h _ => small h)
  have fact : (∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)=(∏p∈T,f p)*c^T.card := by
    rw [show (∏p∈T,f p)=(∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)/c^T.card by
      simp only [f,prod_div_distrib,prod_const]]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ cp0.ne')).symm
  rw [fact]
  calc _ ≤ (∏p∈Q,f p)*c^5 :=
          mul_le_mul lhs (pow_le_pow_right₀ cp hc) (by positivity)
            (prod_nonneg (fun p hp => zero_le_one.trans (small hp)))
       _ = _ := by norm_num [Q,f,c]

end FiveSimple
end

section
/- Bounds for at most seven simple odd prime divisors, with and without a residue restriction. -/
namespace FiveSimple
open Finset

private theorem boost_antitone {p r : ℕ} (hr : 5≤r) (hp : r≤p) : (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p≤(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r := by
  have hr' : (5:ℚ)≤r := by exact_mod_cast hr
  have hp' : (r:ℚ)≤p := by exact_mod_cast hp
  have hrp : (0:ℚ)<r := by linarith
  have hpp : (0:ℚ)<p := by linarith
  have eq (t : ℕ) (ht : (0:ℚ)<t) : (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) t = ((t:ℚ)^2+t)/((t:ℚ)^2+1) := by
    dsimp only
    field_simp
  rw [eq _ hpp,eq _ hrp,div_le_div_iff₀ (by positivity) (by positivity)]
  have term : (0:ℚ)≤((r:ℚ)-1)*p-(r+1) := by
    nlinarith [mul_nonneg (show (0:ℚ)≤r-1 by linarith) (show (0:ℚ)≤p-5 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp') term]

private theorem capped {T : Finset ℕ} (Q : Finset ℕ) (r : ℕ) (hr : 5≤r)
    (ic : 1≤(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r) (hc : T.card≤7)
    (allp : ∀p∈T, 0<p) (cover : ∀p∈T,p∈Q ∨ r≤p)
    (dom : ∀p∈Q,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r≤(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) :
    (∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) ≤ (∏p∈Q,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p/(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r)*((fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r)^7 := by
  let c := (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r
  let f := fun p : ℕ => (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p/c
  have posc : 0<c := zero_lt_one.trans_le ic
  have pos {p : ℕ} (hp : p∈T) : 0≤f p := by
    have h:=allp p hp
    dsimp [f]
    positivity
  have big {p : ℕ} (hp : p∈Q) : 1≤f p := (one_le_div posc).mpr (dom p hp)
  have ia : T∩Q⊆T := inter_subset_left
  have whole : (∏p∈T,f p)≤∏p∈Q,f p := by
    rw [←prod_sdiff ia]
    have l : 0≤∏p∈T∩Q,f p := prod_nonneg fun _ h => pos (mem_inter.mp h).1
    have tail : (∏p∈T\(T∩Q),f p)≤1 := by
      apply prod_le_one (fun p h => pos (mem_sdiff.mp h).1)
      intro p h
      have hp := (mem_sdiff.mp h).1
      have hq : p∉Q := fun mq => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hp,mq⟩)
      exact (div_le_one posc).mpr (boost_antitone hr ((cover p hp).resolve_left hq))
    calc _ ≤ 1*(∏p∈T∩Q,f p) := mul_le_mul_of_nonneg_right tail l
         _ ≤ _ := by
           rw [one_mul]
           exact prod_le_prod_of_subset_of_one_le inter_subset_right
             (fun _ h => pos (mem_inter.mp h).1) (fun _ h _ => big h)
  have eq : (∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)=(∏p∈T,f p)*c^T.card := by
    rw [show (∏p∈T,f p)=(∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)/c^T.card by simp only [f,prod_div_distrib,prod_const]]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ posc.ne')).symm
  rw [eq]
  exact mul_le_mul whole (pow_le_pow_right₀ ic hc) (by positivity)
    (prod_nonneg (fun _ hp => zero_le_one.trans (big hp)))



theorem seven_all {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 5≤p)
    (hc : T.card≤7)  : ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100))*(∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)<(2:ℚ)*32/33*81/82 := by
  let Q : Finset ℕ := {5,7,11,13,17,19}
  have b := capped Q 23 (by decide) (by norm_num) hc
    (fun p hp => (by have t := (pr p hp).2; omega)) (by
      intro p hp
      by_cases h : 23≤p
      · exact Or.inr h
      · left
        have ⟨prime,lo⟩ := pr p hp
        interval_cases p <;> norm_num [Q] at *
    ) (by
      intro p hp
      simp only [Q,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  have pos : 0≤((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) := by norm_num
  exact (mul_le_mul_of_nonneg_left b pos).trans_lt (by norm_num [Q])

theorem seven_without_five {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 5≤p)
    (hc : T.card≤7) (h5 : 5∉T) : ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100))*(∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)<96/55 := by
  let Q : Finset ℕ := {7,11,13,17,19,23}
  have b := capped Q 29 (by decide) (by norm_num) hc
    (fun p hp => (by have t := (pr p hp).2; omega)) (by
      intro p hp
      by_cases h : 29≤p
      · exact Or.inr h
      · left
        have ⟨prime,lo⟩ := pr p hp
        interval_cases p <;> norm_num [Q] at *
        contradiction
    ) (by
      intro p hp
      simp only [Q,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  have pos : 0≤((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) := by norm_num
  exact (mul_le_mul_of_nonneg_left b pos).trans_lt (by norm_num [Q])

theorem seven_residue {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 5≤p)
    (hc : T.card≤7) (res : ∀p∈T,p=5 ∨ p%3=1) : ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100))*(∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)<96/55 := by
  let Q : Finset ℕ := {5,7,13,19,31,37}
  have b := capped Q 43 (by decide) (by norm_num) hc
    (fun p hp => (by have t := (pr p hp).2; omega)) (by
      intro p hp
      by_cases h : 43≤p
      · exact Or.inr h
      · left
        have ⟨prime,lo⟩ := pr p hp
        have z := res p hp
        interval_cases p <;> norm_num [Q] at *
    ) (by
      intro p hp
      simp only [Q,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  have pos : 0≤((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) := by norm_num
  exact (mul_le_mul_of_nonneg_left b pos).trans_lt (by norm_num [Q])

end FiveSimple
end

section
/- At least eight odd primes other than 3 must have exponent one. -/
namespace EightSimple
open Finset FiveSimple Erdos1052EvenThree


theorem upper (n : ℕ) : (∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹)) ≤ ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100))*∏p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)),(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p := by
  have pr := tail_prime_members n
  have b := PrimeSquareTail.head_tail_bound (P:=((n.primeFactors.erase 2).erase 3))
    (fun p h => (pr p h).1) (fun p h => (pr p h).2.1)
  have sq : (∏p∈((n.primeFactors.erase 2).erase 3),(1+((p:ℚ)^2)⁻¹))≤((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) := by
    simpa only [one_div] using b
  calc (∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹)) ≤ (∏p∈((n.primeFactors.erase 2).erase 3),(1+((p:ℚ)^2)⁻¹))*∏p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)),(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p := by
         simpa only [one_div] using physical_ratio_square_simple_bound n
       _ ≤ _ := mul_le_mul_of_nonneg_right sq <| prod_nonneg fun _ _ => by dsimp only; positivity

theorem at_least_eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) (ha : 5≤padicValNat 2 n)
    (even : Even (n.factorization 3)) (he : 2≤n.factorization 3)
    (eqn : (1+((2:ℚ)^padicValNat 2 n)⁻¹)*(1+((3:ℚ)^n.factorization 3)⁻¹)*(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹))=2) :
    8≤((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card := by
  by_contra! low
  have hc : ((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card≤7 := by omega
  have pr (p : ℕ) (h : p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))) : p.Prime ∧ 5≤p := by
    have z := tail_prime_members n p (mem_filter.mp h).1
    exact ⟨z.1,z.2.1⟩
  have high := physical_tail_ratio_lower ha he eqn
  change (96:ℚ)/55≤(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹)) at high
  have up := upper n
  have m5 : 5∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)) := by
    by_contra absent
    exact (not_lt_of_ge high) (up.trans_lt (seven_without_five pr hc absent))
  have e2 : n.factorization 3=2 := by
    by_contra neq
    obtain ⟨k,hk⟩:=even
    have h4 : 4≤n.factorization 3 := by omega
    have b2 := inverse_power_antitone (p:=2) (by decide) ha
    have b3 := inverse_power_antitone (p:=3) (by decide) h4
    norm_num at b2 b3
    have prod := mul_le_mul b2 b3 (by positivity) (by positivity)
    have rat : 0≤(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹)) := by positivity
    have eq := mul_le_mul_of_nonneg_right prod rat
    rw [eqn] at eq
    norm_num at eq
    have q := up.trans_lt (seven_all pr hc)
    linarith only [eq,q]
  have pm5 := mem_filter.mp m5
  have base5 := mem_of_mem_erase (mem_of_mem_erase pm5.1)
  have r (p : ℕ) (h : p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))) : p=5 ∨ p%3=1 := by
    have hm := mem_filter.mp h
    obtain ⟨ne3,hp'⟩:=mem_erase.mp hm.1
    obtain ⟨ne2,pm⟩:=mem_erase.mp hp'
    have v : p%3≠0 := by
      intro hz
      exact ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p h).1).mp (Nat.dvd_of_mod_eq_zero hz)).symm
    by_cases v2 : p%3=2
    · exact Or.inl (Erdos1052EvenThreeCharge.simple_residue_two_eq_five hn odd e2
        (Nat.dvd_of_mem_primeFactors base5) pm5.2 pm ne2 hm.2 v2)
    · right; omega
  exact (not_lt_of_ge high) (up.trans_lt (seven_residue pr hc r))

end EightSimple
end

section
/- Extremal prime products for an arbitrary bound on support size. -/
namespace FiveSimple
open Finset

theorem boost_antitone_general {p r : ℕ} (hr : 5≤r) (hp : r≤p) : (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p≤(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r := by
  have hr' : (5:ℚ)≤r := by exact_mod_cast hr
  have hp' : (r:ℚ)≤p := by exact_mod_cast hp
  have hrp : (0:ℚ)<r := by linarith
  have hpp : (0:ℚ)<p := by linarith
  have eq (t : ℕ) (ht : (0:ℚ)<t) : (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) t = ((t:ℚ)^2+t)/((t:ℚ)^2+1) := by
    dsimp only
    field_simp
  rw [eq _ hpp,eq _ hrp,div_le_div_iff₀ (by positivity) (by positivity)]
  have term : (0:ℚ)≤((r:ℚ)-1)*p-(r+1) := by
    nlinarith [mul_nonneg (show (0:ℚ)≤r-1 by linarith) (show (0:ℚ)≤p-5 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp') term]

theorem capped_general {T : Finset ℕ} {k : ℕ} (Q : Finset ℕ) (r : ℕ) (hr : 5≤r)
    (ic : 1≤(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r) (hc : T.card≤k)
    (allp : ∀p∈T, 0<p) (cover : ∀p∈T,p∈Q ∨ r≤p)
    (dom : ∀p∈Q,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r≤(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) :
    (∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) ≤ (∏p∈Q,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p/(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r)*((fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r)^k := by
  let c := (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) r
  let f := fun p : ℕ => (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p/c
  have posc : 0<c := zero_lt_one.trans_le ic
  have pos {p : ℕ} (hp : p∈T) : 0≤f p := by
    have h:=allp p hp
    dsimp [f]
    positivity
  have big {p : ℕ} (hp : p∈Q) : 1≤f p := (one_le_div posc).mpr (dom p hp)
  have ia : T∩Q⊆T := inter_subset_left
  have whole : (∏p∈T,f p)≤∏p∈Q,f p := by
    rw [←prod_sdiff ia]
    have l : 0≤∏p∈T∩Q,f p := prod_nonneg fun _ h => pos (mem_inter.mp h).1
    have tail : (∏p∈T\(T∩Q),f p)≤1 := by
      apply prod_le_one (fun p h => pos (mem_sdiff.mp h).1)
      intro p h
      have hp := (mem_sdiff.mp h).1
      have hq : p∉Q := fun mq => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hp,mq⟩)
      exact (div_le_one posc).mpr (boost_antitone_general hr ((cover p hp).resolve_left hq))
    calc _ ≤ 1*(∏p∈T∩Q,f p) := mul_le_mul_of_nonneg_right tail l
         _ ≤ _ := by
           rw [one_mul]
           exact prod_le_prod_of_subset_of_one_le inter_subset_right
             (fun _ h => pos (mem_inter.mp h).1) (fun _ h _ => big h)
  have eq : (∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)=(∏p∈T,f p)*c^T.card := by
    rw [show (∏p∈T,f p)=(∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)/c^T.card by simp only [f,prod_div_distrib,prod_const]]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ posc.ne')).symm
  rw [eq]
  exact mul_le_mul whole (pow_le_pow_right₀ ic hc) (by positivity)
    (prod_nonneg (fun _ hp => zero_le_one.trans (big hp)))




end FiveSimple
end

section
/- The dyadic budget improves the Euler lower bound once eight simple primes are known. -/
namespace EightSimple
open Finset FiveSimple Erdos1052EvenThree

theorem card_le_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 5≤padicValNat 2 n) (he : 2≤n.factorization 3)
    (cap : n.primeFactors.card≤padicValNat 2 n+2) :
    ((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card≤padicValNat 2 n := by
  have m2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,dvd_of_one_le_padicValNat (by omega),hn.2.ne'⟩
  have m3 : 3∈n.primeFactors := Finsupp.mem_support_iff.mpr (show n.factorization 3≠0 by omega)
  have m3' : 3∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,m3⟩
  have h := card_le_card (filter_subset (fun p => n.factorization p=1) (((n.primeFactors.erase 2).erase 3)))
  change ((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card≤((n.primeFactors.erase 2).erase 3).card at h
  have x := card_erase_add_one m2
  have y := card_erase_add_one m3'
  omega

theorem ratio_lower {n a e : ℕ} (ha : a≤padicValNat 2 n) (he : e≤n.factorization 3)
    (eqn : (1+((2:ℚ)^padicValNat 2 n)⁻¹)*(1+((3:ℚ)^n.factorization 3)⁻¹)*(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹))=2) :
    2/((1+((2:ℚ)^a)⁻¹)*(1+((3:ℚ)^e)⁻¹))≤(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹)) := by
  apply (div_le_iff₀ (by positivity)).mpr
  have t2 := inverse_power_antitone (p:=2) (by decide) ha
  have t3 := inverse_power_antitone (p:=3) (by decide) he
  norm_num only [Nat.cast_ofNat] at t2 t3
  rw [mul_comm ((∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹)))]
  apply eqn.ge.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul t2 t3 (by positivity) (by positivity))
    (by positivity)

theorem simple_primes (n : ℕ) : ∀p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)),p.Prime ∧ 5≤p := by
  intro p hp
  have h:=tail_prime_members n p (mem_filter.mp hp).1
  exact ⟨h.1,h.2.1⟩


theorem eight_general {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 5≤p)
    (hc : T.card≤8)  : ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100))*(∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)<2/((1+((2:ℚ)^9)⁻¹)*(1+((3:ℚ)^4)⁻¹)) := by
  let Q : Finset ℕ := {5,7,11,13,17,19,23}
  have table : ∀ i : Fin 29, (5 ≤ i.val) → i.val.Prime → i.val ∈ Q := by decide +kernel
  have b := capped_general Q 29 (by decide) (by norm_num) hc
    (fun p hp => by have z := (pr p hp).2; omega) (by
      intro p hp
      by_cases h : 29≤p
      · exact Or.inr h
      · exact Or.inl (table ⟨p,by omega⟩ (pr p hp).2 (pr p hp).1))
    (by
      intro p hp
      have small : 5≤p ∧ p≤29 := by
        simp only [Q,mem_insert,mem_singleton] at hp
        omega
      exact boost_antitone_general small.1 small.2)
  exact (mul_le_mul_of_nonneg_left b (by norm_num)).trans_lt (by norm_num [Q])

theorem thirteen_no_five {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 5≤p)
    (hc : T.card≤13) (h5 : 5∉T) : ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100))*(∏p∈T,(fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p)<2/((1+((2:ℚ)^9)⁻¹)*(1+((3:ℚ)^4)⁻¹)) := by
  let Q : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47}
  have table : ∀ i : Fin 53, (5 ≤ i.val) → i.val.Prime → i.val ≠ 5 → i.val ∈ Q := by decide +kernel
  have b := capped_general Q 53 (by decide) (by norm_num) hc
    (fun p hp => by have z := (pr p hp).2; omega) (by
      intro p hp
      by_cases h : 53≤p
      · exact Or.inr h
      · exact Or.inl (table ⟨p,by omega⟩ (pr p hp).2 (pr p hp).1 (fun eq => h5 (eq ▸ hp))))
    (by
      intro p hp
      have small : 5≤p ∧ p≤53 := by
        simp only [Q,mem_insert,mem_singleton] at hp
        omega
      exact boost_antitone_general small.1 small.2)
  exact (mul_le_mul_of_nonneg_left b (by norm_num)).trans_lt (by norm_num [Q])

end EightSimple
end

section
/- A larger ternary exponent requires nine simple primes, or fourteen when 5 is not simple. -/
namespace EightSimple
open FiveSimple

theorem large_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) (ha : 5≤padicValNat 2 n)
    (even : Even (n.factorization 3)) (he : 4≤n.factorization 3)
    (eqn : (1+((2:ℚ)^padicValNat 2 n)⁻¹)*(1+((3:ℚ)^n.factorization 3)⁻¹)*(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹))=2)
    (cap : n.primeFactors.card≤padicValNat 2 n+2) :
    9≤((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card ∧ (5∉(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)) → 14≤((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card) := by
  have e2 : 2≤n.factorization 3 := by omega
  have first := at_least_eight hn odd ha even e2 eqn
  have lim := card_le_exponent hn ha e2 cap
  have a9 : 9≤padicValNat 2 n := by obtain ⟨k,hk⟩:=odd; omega
  have lo := ratio_lower a9 he eqn
  have hi := upper n
  constructor
  · by_contra! small
    exact (not_lt_of_ge lo) (hi.trans_lt (eight_general (simple_primes n) (by omega)))
  · intro nh
    by_contra! small
    exact (not_lt_of_ge lo) (hi.trans_lt (thirteen_no_five (simple_primes n) (by omega) nh))

end EightSimple
end

section
/- Two exact support-size gates for the even ternary-exponent branch.
The normalization and missing-slot comparison use the team's GeneralBoost.
The complete eligible prime heads and final rational comparisons are checked here.
These statements concern arbitrary finite prime sets, not existence of unitary
perfect numbers. The physical residue restrictions must be supplied separately. -/

namespace FiveSimple
open Finset

/-- The largest eligible 10-slot product, including sets with missing slots. -/
theorem ten_residue_cap {T : Finset ℕ}
    (pr : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hc : T.card ≤ 10)
    (res3 : ∀ p ∈ T, p = 5 ∨ p % 3 = 1)
    (res5 : ∀ p ∈ T, p % 5 ≠ 4) :
    (∏ p ∈ T, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) ≤ ∏ p ∈ ({5,7,13,31,37,43,61,67,73,97} : Finset ℕ), (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p := by
  let Q : Finset ℕ := {5,7,13,31,37,43,61,67,73}
  have table : ∀ p : Fin 97, 5 ≤ p.val → p.val.Prime →
      (p.val = 5 ∨ p.val % 3 = 1) → p.val % 5 ≠ 4 → p.val ∈ Q := by
    decide +kernel
  have cover : ∀ p ∈ T, p ∈ Q ∨ 97 ≤ p := by
    intro p hp
    by_cases h : 97 ≤ p
    · exact Or.inr h
    · exact Or.inl (table ⟨p, by omega⟩ (pr p hp).2 (pr p hp).1
        (res3 p hp) (res5 p hp))
  have dom : ∀ p ∈ Q, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) 97 ≤ (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p := by
    intro p hp
    simp only [Q,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have capped := capped_general Q 97 (by decide) (by norm_num) hc
    (fun p hp => (pr p hp).1.pos) cover dom
  exact capped.trans_eq (by norm_num [Q])

/-- Exact rational contradiction threshold for at most 10 eligible simples. -/
theorem ten_residue_gate {T : Finset ℕ}
    (pr : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hc : T.card ≤ 10)
    (res3 : ∀ p ∈ T, p = 5 ∨ p % 3 = 1)
    (res5 : ∀ p ∈ T, p % 5 ≠ 4) :
    ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) * (∏ p ∈ T, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) < 96 / 55 := by
  have bound := ten_residue_cap pr hc res3 res5
  have pos : 0 ≤ ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) := by norm_num
  exact (mul_le_mul_of_nonneg_left bound pos).trans_lt
    (by norm_num)

/-- The largest eligible 14-slot product, including sets with missing slots. -/
theorem fourteen_residue_cap {T : Finset ℕ}
    (pr : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hc : T.card ≤ 14)
    (res3 : ∀ p ∈ T, p = 5 ∨ p % 3 = 1)
    (res5 : ∀ p ∈ T, p % 5 ≠ 4) :
    (∏ p ∈ T, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) ≤ ∏ p ∈ ({5,7,13,31,37,43,61,67,73,97,103,127,151,157} : Finset ℕ), (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p := by
  let Q : Finset ℕ := {5,7,13,31,37,43,61,67,73,97,103,127,151}
  have table : ∀ p : Fin 157, 5 ≤ p.val → p.val.Prime →
      (p.val = 5 ∨ p.val % 3 = 1) → p.val % 5 ≠ 4 → p.val ∈ Q := by
    decide +kernel
  have cover : ∀ p ∈ T, p ∈ Q ∨ 157 ≤ p := by
    intro p hp
    by_cases h : 157 ≤ p
    · exact Or.inr h
    · exact Or.inl (table ⟨p, by omega⟩ (pr p hp).2 (pr p hp).1
        (res3 p hp) (res5 p hp))
  have dom : ∀ p ∈ Q, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) 157 ≤ (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p := by
    intro p hp
    simp only [Q,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have capped := capped_general Q 157 (by decide) (by norm_num) hc
    (fun p hp => (pr p hp).1.pos) cover dom
  exact capped.trans_eq (by norm_num [Q])

/-- Exact rational contradiction threshold for at most 14 eligible simples. -/
theorem fourteen_residue_gate {T : Finset ℕ}
    (pr : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hc : T.card ≤ 14)
    (res3 : ∀ p ∈ T, p = 5 ∨ p % 3 = 1)
    (res5 : ∀ p ∈ T, p % 5 ≠ 4) :
    ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) * (∏ p ∈ T, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) < (2 * 2048 / 2049 * 9 / 10 : ℚ) := by
  have bound := fourteen_residue_cap pr hc res3 res5
  have pos : 0 ≤ ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) := by norm_num
  exact (mul_le_mul_of_nonneg_left bound pos).trans_lt
    (by norm_num)

end FiveSimple
end

section
/- Finite product gates for a support with at most one prime outside residue
one modulo three. The exceptional prime, if present, is at least eleven and
can be replaced by eleven. The replacement is injective on the support.
The monotone (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) and finite-head product estimate are the checked
FiveSimple.GeneralBoost interfaces; the square ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) is PrimeSquareTail's
head through97 with its101/100 tail. No physical UPN claim is made here. -/

namespace OneDonorRates
open Finset FiveSimple

/-- Replace the optional exceptional donor by eleven, preserving distinctness. -/
theorem regularized_support {T : Finset ℕ}
    (pr : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (h5 : 5 ∉ T)
    (donor : (T.filter (fun p => p%3≠1)).card ≤ 1) :
    ∃ U : Finset ℕ, U.card ≤ T.card ∧
      (∀ p ∈ U, p.Prime ∧ 5 ≤ p ∧ (p=11 ∨ p%3=1)) ∧
      (∏ p ∈ T, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) ≤ ∏ p ∈ U, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p := by
  let f : ℕ → ℕ := fun p => if p%3=1 then p else 11
  have unique : ∀ a ∈ T.filter (fun p => p%3≠1),
      ∀ b ∈ T.filter (fun p => p%3≠1), a=b := card_le_one.mp donor
  have inj : Set.InjOn f (↑T : Set ℕ) := by
    intro a ha b hb eq
    change a ∈ T at ha
    change b ∈ T at hb
    dsimp only [f] at eq
    split_ifs at eq with ar br br
    · exact eq
    · subst a
      norm_num at ar
    · subst b
      norm_num at br
    · exact unique a (mem_filter.mpr ⟨ha,ar⟩) b (mem_filter.mpr ⟨hb,br⟩)
  refine ⟨T.image f, card_image_le, ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    dsimp only [f]
    split_ifs with res
    · exact ⟨(pr q hq).1,(pr q hq).2,Or.inr res⟩
    · norm_num
  · rw [prod_image inj]
    apply prod_le_prod (fun p hp => by have pos := (pr p hp).2; positivity)
    intro p hp
    dsimp only [f]
    split_ifs with res
    · exact le_rfl
    · have lo : 11 ≤ p := by
        by_contra! small
        have prime := (pr p hp).1
        have low := (pr p hp).2
        have ne : p≠5 := fun eq => h5 (eq ▸ hp)
        interval_cases p <;> norm_num at *
      exact boost_antitone_general (by decide) lo

/-- Twelve slots, with at most one exceptional donor, do not reach96/55. -/
theorem twelve {T : Finset ℕ}
    (pr : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (h5 : 5 ∉ T)
    (donor : (T.filter (fun p => p%3≠1)).card ≤ 1) (hc : T.card ≤ 12) :
    ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) * (∏ p ∈ T, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) < (96:ℚ)/55 := by
  obtain ⟨U,card,regular,dominate⟩ := regularized_support pr h5 donor
  let Q : Finset ℕ := {7,11,13,19,31,37,43,61,67,73,79}
  have table : ∀ p : Fin 97, p.val.Prime → 5≤p.val →
      (p.val=11 ∨ p.val%3=1) → p.val∈Q := by decide +kernel
  have bound := capped_general Q 97 (by decide) (by norm_num) (card.trans hc)
    (fun p hp => (by have low := (regular p hp).2.1; omega)) (by
      intro p hp
      by_cases lo : 97≤p
      · exact Or.inr lo
      · exact Or.inl (table ⟨p,by omega⟩ (regular p hp).1
          (regular p hp).2.1 (regular p hp).2.2)) (by
      intro p hp
      have l : p≤97 := (by decide +kernel : ∀p∈Q,p≤97) p hp
      have h : 5≤p := (by decide +kernel : ∀p∈Q,5≤p) p hp
      exact boost_antitone_general h l)
  have positive : (0:ℚ)≤((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) := by norm_num
  exact (mul_le_mul_of_nonneg_left (dominate.trans bound) positive).trans_lt
    (by norm_num [Q])

/-- Sixteen slots stay below the later dyadic cutoff with the same donor rule. -/
theorem sixteen {T : Finset ℕ}
    (pr : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (h5 : 5 ∉ T)
    (donor : (T.filter (fun p => p%3≠1)).card ≤ 1) (hc : T.card ≤ 16) :
    ((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) * (∏ p ∈ T, (fun p : ℕ => (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)) p) < (2*2048/2049*9/10 : ℚ) := by
  obtain ⟨U,card,regular,dominate⟩ := regularized_support pr h5 donor
  let Q : Finset ℕ := {7,11,13,19,31,37,43,61,67,73,79,97,103,109,127}
  have table : ∀ p : Fin 139, p.val.Prime → 5≤p.val →
      (p.val=11 ∨ p.val%3=1) → p.val∈Q := by decide +kernel
  have bound := capped_general Q 139 (by decide) (by norm_num) (card.trans hc)
    (fun p hp => (by have low := (regular p hp).2.1; omega)) (by
      intro p hp
      by_cases lo : 139≤p
      · exact Or.inr lo
      · exact Or.inl (table ⟨p,by omega⟩ (regular p hp).1
          (regular p hp).2.1 (regular p hp).2.2)) (by
      intro p hp
      have l : p≤139 := (by decide +kernel : ∀p∈Q,p≤139) p hp
      have h : 5≤p := (by decide +kernel : ∀p∈Q,5≤p) p hp
      exact boost_antitone_general h l)
  have positive : (0:ℚ)≤((∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ), (1+(1:ℚ)/(p:ℚ)^2))*(101/100)) := by norm_num
  exact (mul_le_mul_of_nonneg_left (dominate.trans bound) positive).trans_lt
    (by norm_num [Q])

end OneDonorRates
end

section
/-
# Further actual component budgets for ternary exponent two

Companion to SimpleThreeCharge. The only physical input is the registered
unitary product from the ancestry of @scott-cmd11's #63393. Distinct actual
components are counted before applying prime valuations. The optional binary
index consequences use Mathlib's standard odd-exponent LTE, as in the team's
previous ThreeBudget.seed_factorization_three. No sole-repeated-prime premise
or uniform exponent bound is used.
-/

namespace Erdos1052EvenThreeCharge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2

private theorem two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by
      simpa [Nat.factorization_def n Nat.prime_two] using
        two_dvd_of_isUnitaryPerfect hn), hn.2.ne'⟩

private theorem three_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 3 = 2) : 3 ∈ n.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (Nat.prime_three.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega), hn.2.ne'⟩

/-- Any family of actual unitary components divisible by an odd prime consumes
at least one valuation unit per distinct component. -/
theorem odd_component_count_le {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) (hd : ∀ p ∈ T, r ∣ 1+p^n.factorization p) :
    T.card ≤ n.factorization r := by
  have hdvd : r^T.card ∣ 2*n := by
    rw [← prod_eq_two_mul hn, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ hd).trans
      (prod_dvd_prod_of_subset _ _ _ hT)
  have h := (hr.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : 2≠0) hn.2.ne')).mp hdvd
  have hz : Nat.factorization 2 r = 0 := by
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => hr2
      ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  simpa [Nat.factorization_mul (by decide : 2≠0) hn.2.ne',hz] using h

/-- Without assuming five is simple, there is at most one odd component
other than the binary component that supplies three. -/
theorem ternary_donor_unique {n q r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (he : n.factorization 3 = 2)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hdq : 3 ∣ 1+q^n.factorization q)
    (hdr : 3 ∣ 1+r^n.factorization r) : q = r := by
  by_contra hqr
  have hT : ({2,q,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact two_mem hn
    · exact hq
    · exact hr
  have hd : ∀ p ∈ ({2,q,r} : Finset ℕ), 3 ∣ 1+p^n.factorization p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [Nat.factorization_def n Nat.prime_two,add_comm] using
        three_dvd_two_pow_odd_add_one ha
    · exact hdq
    · exact hdr
  have h := odd_component_count_le hn Nat.prime_three (by decide) hT hd
  simp [hq2.symm,hr2.symm,hqr,he] at h

/-- Two actual simple odd primes congruent to two modulo three coincide. -/
theorem simple_ternary_donor_unique {n q r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (he : n.factorization 3 = 2)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (heq : n.factorization q = 1) (her : n.factorization r = 1)
    (hq3 : q%3 = 2) (hr3 : r%3 = 2) : q = r := by
  apply ternary_donor_unique hn ha he hq hr hq2 hr2
  · rw [heq, pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · rw [her, pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)

/-- The ternary component10 forces five into the actual support. -/
theorem five_dvd_of_three_exponent_two {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (he : n.factorization 3 = 2) : 5 ∣ n := by
  have hT : ({3} : Finset ℕ) ⊆ n.primeFactors := singleton_subset_iff.mpr (three_mem hn he)
  have hd : ∀ p ∈ ({3} : Finset ℕ), 5 ∣ 1+p^n.factorization p := by
    intro p hp
    have : p=3 := mem_singleton.mp hp
    subst p
    norm_num [he]
  have h := odd_component_count_le hn (by decide : Nat.Prime 5) (by decide) hT hd
  exact ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization hn.2.ne').mpr (by simpa using h)

/-- If five is simple, the ternary component10 is its unique supplier. -/
theorem component_not_dvd_five {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 3 = 2) (hefive : n.factorization 5 = 1)
    (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) :
    ¬5 ∣ 1+p^n.factorization p := by
  intro hd
  have hT : ({3,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact three_mem hn he
    · exact hp
  have hD : ∀ q ∈ ({3,p} : Finset ℕ), 5 ∣ 1+q^n.factorization q := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    · norm_num [he]
    · exact hd
  have h := odd_component_count_le hn (by decide : Nat.Prime 5) (by decide) hT hD
  simp [hp3.symm,hefive] at h

/-- Every simple actual prime other than three avoids residue four modulo five. -/
theorem simple_not_four_mod_five {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 3 = 2) (hefive : n.factorization 5 = 1)
    (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3)
    (hep : n.factorization p = 1) : p%5 ≠ 4 := by
  intro hm
  apply component_not_dvd_five hn he hefive hp hp3
  rw [hep, pow_one]
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem seed_three_valuation {a : ℕ} (ha : Odd a) :
    (2^a+1).factorization 3 = 1+a.factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide : Odd 3) (by decide) (by decide) ha
  simpa [Nat.factorization_def _ Nat.prime_three] using h

/-- The binary seed's entire ternary valuation is bounded by the actual exponent. -/
theorem seed_three_charge_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (2^(padicValNat 2 n)+1).factorization 3 ≤ n.factorization 3 := by
  have h := (Nat.factorization_le_iff_dvd (by positivity : 2^(padicValNat 2 n)+1≠0)
    (mul_ne_zero (by decide : 2≠0) hn.2.ne')).mpr
    (two_pow_add_one_dvd_two_mul hn)
  have hh := h 3
  norm_num [Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply] at hh
  exact hh

/-- Ternary exponent two rules out a binary exponent divisible by nine. -/
theorem nine_not_dvd_binary_exponent {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (he : n.factorization 3 = 2) :
    ¬9 ∣ padicValNat 2 n := by
  have h := seed_three_charge_le hn
  rw [seed_three_valuation ha, he] at h
  intro h9
  have hv : 2 ≤ (padicValNat 2 n).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').mp
      (by norm_num; exact h9)
  omega

/-- Simple five consumes one ternary valuation in addition to the entire binary seed. -/
theorem simple_five_seed_three_charge_le {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hefive : n.factorization 5 = 1) :
    (2^(padicValNat 2 n)+1).factorization 3 + 1 ≤ n.factorization 3 := by
  have hfive : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
    ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization hn.2.ne').mpr (by omega), hn.2.ne'⟩
  have hT : ({2,5} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact two_mem hn
    · exact hfive
  have hd : (1+2^n.factorization 2)*(1+5^n.factorization 5) ∣ 2*n := by
    have h := prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) hT
    simpa [prod_eq_two_mul hn] using h
  have hh := (Nat.factorization_le_iff_dvd (by positivity :
    (1+2^n.factorization 2)*(1+5^n.factorization 5)≠0)
    (mul_ne_zero (by decide : 2≠0) hn.2.ne')).mpr hd 3
  rw [hefive] at hh
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by decide : 2≠0) hn.2.ne'] at hh
  norm_num [Finsupp.add_apply,Nat.factorization_def n Nat.prime_two] at hh
  have hsix : (6 : ℕ).factorization 3 = 1 := by decide +kernel
  simpa [hsix,add_comm] using hh

/-- With simple five, even divisibility of the binary exponent by three is impossible. -/
theorem three_not_dvd_binary_exponent {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (he : n.factorization 3 = 2)
    (hefive : n.factorization 5 = 1) : ¬3 ∣ padicValNat 2 n := by
  have h := simple_five_seed_three_charge_le hn hefive
  rw [seed_three_valuation ha, he] at h
  intro h3
  have hv := (Nat.prime_three.dvd_iff_one_le_factorization ha.pos.ne').mp h3
  omega

end Erdos1052EvenThreeCharge
end

section
/- Cardinality bounds for the two residual donor patterns when the exponent of 3 equals two. -/
namespace EightSimple
open Finset FiveSimple Erdos1052EvenThree

theorem simple_five_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 5≤padicValNat 2 n) (he : n.factorization 3=2)
    (eqn : (1+((2:ℚ)^padicValNat 2 n)⁻¹)*(1+((3:ℚ)^n.factorization 3)⁻¹)*(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹))=2)
    (cap : n.primeFactors.card≤padicValNat 2 n+2)
    (res3 : ∀p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)), p=5 ∨ p%3=1)
    (res5 : ∀p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)), p%5≠4) :
    15≤((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card := by
  have pr := simple_primes n
  have up := upper n
  have low := physical_tail_ratio_lower ha he.ge eqn
  change (96:ℚ)/55≤(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹)) at low
  have first : 11≤((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card := by
    by_contra! small
    exact (not_lt_of_ge low) (up.trans_lt (ten_residue_gate pr (by omega) res3 res5))
  have a11 := first.trans (card_le_exponent hn ha he.ge cap)
  have bound := ratio_lower a11 he.ge eqn
  norm_num at bound
  by_contra! small
  have t := up.trans_lt (fourteen_residue_gate pr (by omega) res3 res5)
  linarith only [t,bound]

theorem other_five_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 5≤padicValNat 2 n) (he : n.factorization 3=2)
    (eqn : (1+((2:ℚ)^padicValNat 2 n)⁻¹)*(1+((3:ℚ)^n.factorization 3)⁻¹)*(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹))=2)
    (cap : n.primeFactors.card≤padicValNat 2 n+2)
    (absent : 5∉(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)))
    (donor : (((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).filter (fun p => p%3≠1)).card≤1) :
    17≤((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card := by
  have pr := simple_primes n
  have up := upper n
  have low := physical_tail_ratio_lower ha he.ge eqn
  change (96:ℚ)/55≤(∏p∈((n.primeFactors.erase 2).erase 3), (1+((p:ℚ)^n.factorization p)⁻¹)) at low
  have first : 13≤((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card := by
    by_contra! small
    exact (not_lt_of_ge low) (up.trans_lt (OneDonorRates.twelve pr absent donor (by omega)))
  have a13 := first.trans (card_le_exponent hn ha he.ge cap)
  have bound := ratio_lower ((by decide : 11≤13).trans a13) he.ge eqn
  norm_num at bound
  by_contra! small
  have t := up.trans_lt (OneDonorRates.sixteen pr absent donor (by omega))
  linarith only [t,bound]

end EightSimple
end

section
/- Actual congruence restrictions for both possible exponents of five. -/
namespace EightSimple
open Finset Erdos1052EvenThreeCharge

private theorem simple_data {n p : ℕ} (h : p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))) :
    p∈n.primeFactors ∧ p≠2 ∧ p≠3 ∧ n.factorization p=1 := by
  obtain ⟨ht,he⟩:=mem_filter.mp h
  obtain ⟨ne3,hh⟩:=mem_erase.mp ht
  obtain ⟨ne2,hp⟩:=mem_erase.mp hh
  exact ⟨hp,ne2,ne3,he⟩

private theorem mod_three_nonzero {n p : ℕ} (h : p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))) : p%3≠0 := by
  intro hz
  exact (simple_data h).2.2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
    (simple_primes n p h).1).mp (Nat.dvd_of_mod_eq_zero hz)).symm

theorem one_ternary_donor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) (he : n.factorization 3=2) :
    (((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).filter (fun p => p%3≠1)).card≤1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨pm,pnot⟩:=mem_filter.mp hp
  obtain ⟨qm,qnot⟩:=mem_filter.mp hq
  obtain ⟨mp,np,_,ep⟩:=simple_data pm
  obtain ⟨mq,nq,_,eq⟩:=simple_data qm
  apply simple_ternary_donor_unique hn odd he mp mq np nq ep eq
  · have zz:=mod_three_nonzero pm; omega
  · have zz:=mod_three_nonzero qm; omega

theorem five_residues {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) (he : n.factorization 3=2) (e5 : n.factorization 5=1) :
    (∀p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)),p=5 ∨ p%3=1) ∧ (∀p∈(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)),p%5≠4) := by
  have div5:=five_dvd_of_three_exponent_two hn he
  constructor
  · intro p hp
    obtain ⟨pm,np,_,ep⟩:=simple_data hp
    by_cases m : p%3=2
    · exact Or.inl (simple_residue_two_eq_five hn odd he div5 e5 pm np ep m)
    · right; have z:=mod_three_nonzero hp; omega
  · intro p hp
    obtain ⟨pm,_,np,ep⟩:=simple_data hp
    exact simple_not_four_mod_five hn he e5 pm np ep

end EightSimple
end

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let T := (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))
    n.factorization 3=2 → n.factorization 5=1 → 5∣n → ¬3∣padicValNat 2 n →
    15≤T.card → (∀p∈T,p=5 ∨ p%3=1) → (∀p∈T,p%5≠4) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let T := (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))
    n.factorization 3=2 → 2≤n.factorization 5 → 5∣n → ¬9∣padicValNat 2 n →
    17≤T.card → (T.filter (fun p => p%3≠1)).card≤1 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let T := (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))
    4≤n.factorization 3 → 9≤T.card → (n.factorization 5≠1 → 14≤T.card) →
    2/((1+((2:ℚ)^9)⁻¹)*(1+((3:ℚ)^4)⁻¹))≤
      ∏p∈(n.primeFactors.erase 2).erase 3,(1+((p:ℚ)^n.factorization p)⁻¹) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn nonsq odd ha d3 h9 even he residue euler incl card initial seed
  have ub := EightSimple.card_le_exponent hn ha he card
  by_cases e2 : n.factorization 3=2
  · have d5:=Erdos1052EvenThreeCharge.five_dvd_of_three_exponent_two hn e2
    by_cases e5 : n.factorization 5=1
    · obtain ⟨r3,r5⟩:=EightSimple.five_residues hn odd e2 e5
      have count:=EightSimple.simple_five_count hn ha e2 euler card r3 r5
      have n3:=Erdos1052EvenThreeCharge.three_not_dvd_binary_exponent hn odd e2 e5
      exact (hA n hn nonsq odd ha d3 h9 even he residue euler incl card initial seed
        e2 e5 d5 n3 count r3 r5).trans (le_max_left ..)
    · have epos := (show Nat.Prime 5 by decide).dvd_iff_one_le_factorization hn.2.ne' |>.mp d5
      have ege : 2≤n.factorization 5 := by omega
      have absent : 5∉(((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)) := fun h => e5 (Finset.mem_filter.mp h).2
      have pres:=EightSimple.one_ternary_donor hn odd e2
      have count:=EightSimple.other_five_count hn ha e2 euler card absent pres
      have n9:=Erdos1052EvenThreeCharge.nine_not_dvd_binary_exponent hn odd e2
      exact (hB n hn nonsq odd ha d3 h9 even he residue euler incl card initial seed
        e2 ege d5 n9 count pres).trans ((le_max_left B C).trans (le_max_right ..))
  · have e4 : 4≤n.factorization 3 := by obtain ⟨j,hj⟩:=even; omega
    obtain ⟨nine,more⟩:=EightSimple.large_three hn odd ha even e4 euler card
    have bound := EightSimple.ratio_lower (nine.trans ub) e4 euler
    have extra (h5 : n.factorization 5≠1) : 14≤((((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1))).card :=
      more (fun h => h5 (Finset.mem_filter.mp h).2)
    exact (hC n hn nonsq odd ha d3 h9 even he residue euler incl card initial seed
      e4 nine extra bound).trans ((le_max_right B C).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R1_H2_R1
