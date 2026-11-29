import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3
import Mathlib

/-! This reduction bounds the binary valuation of a shifted internal prime
on the single repeated-prime branch of Erdős 1052. The three-adic ledger of
@sitrucp (note 291373) forces every core other than 3 to be a prime congruent
to 5 modulo 12 and both exponents to be even. The first supplier then has
multiplier 4 modulo 6. If that multiplier is 4, both square seeds miss the
supplier and it needs a second, still larger supplier. The first growth
alternative is 10p−1 and the second is 8p−3. The three-core case retains its
own bound. The packet identity and the square obstruction are due to the
author of the registered parent (#52727). -/

open Finset
namespace UnitaryInternal23

/-- The multiplier between the distinguished prime and its first supplier is four modulo six. -/
theorem first_multiplier {p r m : ℕ} (special : p % 24 = 23) (rp : r.Prime)
    (larger : p < r) (unique : r % 3 ≠ 2) (edge : r + 1 = m * p) : m % 6 = 4 := by
  have p6 : p % 6 = 5 := by omega
  have r2 := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have r3 : r % 3 ≠ 0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  have r6 : r % 6 = 1 := by omega
  have step : (m % 6 * 5) % 6 = 2 := calc
    _ = (m*p) % 6 := by rw [Nat.mul_mod m p 6, p6]
    _ = (r+1) % 6 := congrArg (· % 6) edge.symm
    _ = 2 := by omega
  omega

/-- A prime congruent to three modulo four cannot divide one plus an even power. -/
theorem avoids_even_seed {r x a : ℕ} (rp : r.Prime) (r4 : r % 4 = 3)
    (ae : Even a) : ¬ r ∣ 1 + x ^ a := by
  let : Fact r.Prime := ⟨rp⟩
  intro d
  have zero := (ZMod.natCast_eq_zero_iff (1 + x^a) r).mpr d
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_comm] at zero
  have neg : (x : ZMod r)^a = -1 := eq_neg_of_add_eq_zero_left zero
  have square : IsSquare ((x : ZMod r)^a) := by
    obtain ⟨k,hk⟩ := ae
    exact ⟨(x : ZMod r)^k, by rw [hk,pow_add]⟩
  rw [neg] at square
  exact (ZMod.exists_sq_eq_neg_one_iff.mp square) r4

theorem twice_le_shift {r t : ℕ} (ro : r % 2 = 1) (to_odd : t % 2 = 1)
    (d : r ∣ 1+t) : 2*r ≤ 1+t := by
  obtain ⟨k,hk⟩ := d
  have enough : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> simp at hk <;> omega
  rw [hk,Nat.mul_comm 2 r]
  exact Nat.mul_le_mul_left r enough

/-- Either a first supplier is already at least ten times p minus one, or its
multiplier is four and a second supplier is at least eight times p minus three. -/
theorem supplier_growth {p q a e : ℕ} {S : Finset ℕ}
    (special : p % 24 = 23) (ae : Even a) (ee : Even e)
    (primes : ∀ t ∈ S, t.Prime ∧ t ≠ 2)
    (unique : ∀ t ∈ S, t % 3 = 2 → t = p)
    (balance : ((1+2^a)*(1+q^e)) * (∏ t ∈ S,(1+t)) = (2*(2^a*q^e)) * ∏ t ∈ S,t)
    (supply : ∃ r ∈ S, p < r ∧ p ∣ 1+r) :
    (∃ r ∈ S, p ∣ 1+r ∧ 10*p ≤ 1+r) ∨
    (∃ r ∈ S, ∃ t ∈ S, 1+r = 4*p ∧ r ∣ 1+t ∧ 8*p ≤ 3+t) := by
  obtain ⟨r,hr,larger,div⟩ := supply
  obtain ⟨m,hm⟩ := div
  have rp := (primes r hr).1
  have unique_r : r % 3 ≠ 2 := fun h => (Nat.ne_of_lt larger) (unique r hr h).symm
  have edge : r+1 = m*p := by simpa only [Nat.add_comm,Nat.mul_comm] using hm
  have residue := first_multiplier special rp larger unique_r edge
  by_cases big : 10 ≤ m
  · left
    refine ⟨r,hr,⟨m,hm⟩,?_⟩
    have lower := Nat.mul_le_mul_right p big
    omega
  · have m4 : m=4 := by omega
    rw [m4] at edge
    have r4 : r%4=3 := by omega
    have divides : r ∣ ((1+2^a)*(1+q^e)) * (∏ t ∈ S,(1+t)) := by
      rw [balance]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t : ℕ => t) hr) _
    have core : ¬ r ∣ (1+2^a)*(1+q^e) := fun d => (rp.dvd_mul.mp d).elim
      (avoids_even_seed rp r4 ae) (avoids_even_seed rp r4 ee)
    obtain ⟨t,ht,d⟩ := (rp.prime.dvd_finsetProd_iff (fun t : ℕ => 1+t)).mp
      ((rp.dvd_mul.mp divides).resolve_left core)
    have ro := Nat.odd_iff.mp (rp.odd_of_ne_two (primes r hr).2)
    have to_odd := Nat.odd_iff.mp ((primes t ht).1.odd_of_ne_two (primes t ht).2)
    have lower := twice_le_shift ro to_odd d
    exact Or.inr ⟨r,hr,t,ht,by omega,d,by omega⟩

end UnitaryInternal23

open Finset
namespace UnitaryInternal23

theorem even_of_no_shift_three {x a : ℕ} (xm : x % 3 = 2) (h : ¬3 ∣ 1+x^a) : Even a := by
  by_contra bad
  have am : a%2≠0 := fun z => bad (Nat.even_iff.mpr z)
  have av : a=2*(a/2)+1 := by omega
  have base : x ≡ 2 [MOD 3] := xm
  have sq : x^2 ≡ 1 [MOD 3] := (base.pow 2).trans (by decide)
  have step : x^a ≡ 2 [MOD 3] := by
    conv_lhs => rw [av,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using (sq.pow (a/2)).mul base
  exact h (Nat.modEq_zero_iff_dvd.mp ((step.add_left 1).trans (by decide)))

theorem three_ledger {p q a e : ℕ} {S : Finset ℕ}
    (qp : q.Prime) (not_three : q ≠ 3) (special : p % 24 = 23) (mem : p ∈ S)
    (primes : ∀ t ∈ S, t.Prime ∧ t ≠ 2)
    (balance : ((1+2^a)*(1+q^e)) * (∏ t ∈ S,(1+t)) = (2*(2^a*q^e)) * ∏ t ∈ S,t) :
    (¬3 ∣ 1+2^a) ∧ (¬3 ∣ 1+q^e) ∧ (∀ t ∈ S, t%3=2 → t=p) := by
  have c2 : Nat.Coprime 3 2 := by decide
  have cq : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three qp).mpr (Ne.symm not_three)
  have cc : Nat.Coprime 3 (2*(2^a*q^e)) := c2.mul_right ((c2.pow_right a).mul_right (cq.pow_right e))
  have sf : Squarefree (∏ t ∈ S,t) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (f:=fun t : ℕ => t)
    · intro x hx y hy ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes x hx).1 (primes y hy).1).mpr ne)
    · exact fun t ht => (primes t ht).1.squarefree
  have no9 : ¬ 3*3 ∣ (2*(2^a*q^e)) * ∏ t ∈ S,t := by
    intro div
    have cc9 : Nat.Coprime (3*3) (2*(2^a*q^e)) := by simpa only [pow_two] using cc.pow_left 2
    exact Nat.squarefree_iff_prime_squarefree.mp sf 3 Nat.prime_three (cc9.dvd_mul_left.mp div)
  let tail := ∏ t ∈ S.erase p,(1+t)
  let rem := ((1+2^a)*(1+q^e))*tail
  have split : (1+p)*rem = (2*(2^a*q^e)) * ∏ t ∈ S,t := by
    rw [← balance,← Finset.mul_prod_erase S (fun t : ℕ => 1+t) mem]
    dsimp only [tail,rem]
    ring
  have used : 3 ∣ 1+p := by omega
  have spare : ¬3 ∣ rem := fun d => no9 (split ▸ mul_dvd_mul used d)
  have bseed : ¬3 ∣ 1+2^a := fun d => spare (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _)
  have cseed : ¬3 ∣ 1+q^e := fun d => spare (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
  have unique : ∀ t ∈ S, t%3=2 → t=p := by
    intro t ht h3
    by_contra ne
    have du : 3 ∣ 1+t := by omega
    have dtail : 3 ∣ tail := du.trans (Finset.dvd_prod_of_mem (fun u : ℕ => 1+u) (Finset.mem_erase.mpr ⟨ne,ht⟩))
    exact spare (dvd_mul_of_dvd_right dtail _)
  exact ⟨bseed,cseed,unique⟩

end UnitaryInternal23

open Finset
namespace UnitaryInternal23

theorem prime_factor_two_mod_three {B : ℕ} (B2 : B%3=2) :
    ∃ r ∈ B.primeFactors, r%3=2 := by
  by_contra! bad
  have class_one : ∀ r ∈ B.primeFactors, r^(B.factorization r) ≡ 1 [MOD 3] := by
    intro r hr
    have h0 : r%3≠0 := by
      intro h
      have dvd : 3 ∣ B := (Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hr)
      omega
    have not2 := bad r hr
    have one : r ≡ 1 [MOD 3] := by change r%3 = 1%3; omega
    simpa only [one_pow] using one.pow (B.factorization r)
  have h := Nat.ModEq.prod_one class_one
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : B ≠ 0)] at h
  change B%3 = 1%3 at h
  omega

/-- Any non-three core in this packet must be two modulo three. -/
theorem core_mod_three {q a e p : ℕ} {S : Finset ℕ} (qp : q.Prime)
    (positive : 1 ≤ a) (ae : Even a)
    (avoid : ¬p ∣ 1+2^a) (unique : ∀ t ∈ S, t%3=2 → t=p)
    (primes : ∀ t ∈ S,t.Prime)
    (balance : ((1+2^a)*(1+q^e)) * (∏ t ∈ S,(1+t)) = (2*(2^a*q^e)) * ∏ t ∈ S,t) :
    q%3=2 ∧ q ∣ 1+2^a := by
  obtain ⟨j,hj⟩ := ae
  have eq : a=2*j := by omega
  have one : 2^a ≡ 1 [MOD 3] := by
    rw [eq,pow_mul]
    simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
  have B2 : (1+2^a)%3=2 := one.add_left 1
  obtain ⟨r,hr,rm⟩ := prime_factor_two_mod_three B2
  have rd := Nat.dvd_of_mem_primeFactors hr
  have rp := Nat.prime_of_mem_primeFactors hr
  have r2 : r≠2 := by
    rintro rfl
    have dv : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    omega
  have d : r ∣ (2*(2^a*q^e)) * ∏ t ∈ S,t := balance ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left rd _) _
  rcases rp.dvd_mul.mp d with site | inside
  · rcases rp.dvd_mul.mp site with two | core
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp two)).elim
    rcases rp.dvd_mul.mp core with two | inq
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow two))).elim
    have rq := (Nat.prime_dvd_prime_iff_eq rp qp).mp (rp.dvd_of_dvd_pow inq)
    exact ⟨by simpa only [← rq] using rm, by simpa only [← rq] using rd⟩
  · obtain ⟨t,ht,hd⟩ := (rp.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp inside
    have rt := (Nat.prime_dvd_prime_iff_eq rp (primes t ht)).mp hd
    subst t
    have eqp := unique r ht rm
    exact (avoid (eqp ▸ rd)).elim

/-- The surviving non-three packet has a core prime five modulo twelve, both
exponents even, and a supplier at one of two explicit scales. -/
theorem residual_packet {q a e p : ℕ} {S : Finset ℕ} (qp : q.Prime) (not_two : q ≠ 2)
    (not_three : q ≠ 3) (positive : 1 ≤ a) (special : p%24=23) (mem : p ∈ S)
    (seed : ¬p ∣ 1+2^a) (primes : ∀ t ∈ S, t.Prime ∧ t ≠ 2)
    (balance : ((1+2^a)*(1+q^e)) * (∏ t ∈ S,(1+t)) = (2*(2^a*q^e)) * ∏ t ∈ S,t)
    (supply : ∃ r ∈ S,p < r ∧ p ∣ 1+r) :
    q%12=5 ∧ q ∣ 1+2^a ∧ Even a ∧ Even e ∧
    ((∃ r ∈ S, p ∣ 1+r ∧ 10*p ≤ 1+r) ∨
     (∃ r ∈ S, ∃ t ∈ S, 1+r=4*p ∧ r ∣ 1+t ∧ 8*p ≤ 3+t)) := by
  obtain ⟨bseed,cseed,unique⟩ := three_ledger qp not_three special mem primes balance
  have ae := even_of_no_shift_three (by decide) bseed
  obtain ⟨qm,qdiv⟩ := core_mod_three qp positive ae seed unique (fun t ht => (primes t ht).1) balance
  have ee := even_of_no_shift_three qm cseed
  have no4 : q%4≠3 := fun mod4 => avoids_even_seed qp mod4 ae qdiv
  have odd := Nat.odd_iff.mp (qp.odd_of_ne_two not_two)
  exact ⟨by omega,qdiv,ae,ee,supplier_growth special ae ee primes unique balance supply⟩

end UnitaryInternal23

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R1

theorem packet_at_row {p q a e : ℕ} {S : Finset ℕ} (qp : q.Prime)
    (qtwo : q ≠ 2) (qthree : q ≠ 3) (e2 : 2 ≤ e) (a5 : 5 ≤ a)
    (pr : ∀ t ∈ S,t.Prime ∧ ¬t ∣ 2^a*q^e)
    (balance : (∏ t ∈ (2^a*q^e).primeFactors,(1+t^(2^a*q^e).factorization t)) *
      (∏ t ∈ S,(1+t)) = (2*(2^a*q^e)) * ∏ t ∈ S,t)
    (mem : p ∈ S) (residue : p%24=23) (away : ¬p ∣ 2^a+1)
    (supply : ∃ r ∈ S,p ∣ 1+r ∧ 2*p-1 ≤ r) :
    q%12=5 ∧ q ∣ 1+2^a ∧ Even a ∧ Even e ∧
    ((∃ r ∈ S, p ∣ 1+r ∧ 10*p ≤ 1+r) ∨
     (∃ r ∈ S, ∃ t ∈ S, 1+r=4*p ∧ r ∣ 1+t ∧ 8*p ≤ 3+t)) := by
  have two : 2 ∣ 2^a*q^e := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) _
  have primes : ∀ t ∈ S,t.Prime ∧ t≠2 := by
    intro t ht
    refine ⟨(pr t ht).1,?_⟩
    rintro rfl
    exact (pr 2 ht).2 two
  have expand := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3.u_eq_mul_of_prime_pow (a:=a) (e:=e) (by omega) qp qtwo (by omega)
  dsimp only at expand
  rw [expand] at balance
  obtain ⟨r,hr,dvd,large⟩ := supply
  exact UnitaryInternal23.residual_packet qp qtwo qthree (by omega) residue mem
    (by simpa only [Nat.add_comm] using away) primes
    (by simpa only [Nat.add_comm (2^a) 1] using balance) ⟨r,hr,by omega,dvd⟩

/-- The fixed core prime is three. -/
def H1 : Prop :=
  ∀ e : ℕ, 2 ≤ e → 3 ^ e ≠ 9 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ 1 + 3 ^ e →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

/-- Every other feasible core and supplier satisfy these stricter conditions. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q % 12 = 5 → 2 ≤ e → Even e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ 1 + q ^ e →
        Even a → q ∣ 1 + 2 ^ a →
        ((∃ r ∈ S, p ∣ 1+r ∧ 10*p ≤ 1+r) ∨
         (∃ r ∈ S, ∃ t ∈ S, 1+r=4*p ∧ r ∣ 1+t ∧ 8*p ≤ 3+t)) →
        (1 + p).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3.H2 := by
  intro three other q e qp qtwo e2 ne9 nosq
  by_cases qthree : q=3
  · subst q
    exact three e e2 ne9 nosq
  by_cases fixed : q%12=5 ∧ Even e
  · obtain ⟨V,uniform⟩ := other q e qp fixed.1 e2 fixed.2 nosq
    refine ⟨V,?_⟩
    intro a S b u a5 card range primes balance p mem v2 residue bin core supply
    obtain ⟨_,qdiv,ae,_,gap⟩ := packet_at_row qp qtwo qthree e2 a5 primes balance mem residue bin supply
    exact uniform a S a5 card range primes balance p mem v2 residue bin core ae qdiv gap
  · refine ⟨0,?_⟩
    intro a S b u a5 card range primes balance p mem v2 residue bin core supply
    obtain ⟨qm,_,_,ee,_⟩ := packet_at_row qp qtwo qthree e2 a5 primes balance mem residue bin supply
    exact (fixed ⟨qm,ee⟩).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R1
