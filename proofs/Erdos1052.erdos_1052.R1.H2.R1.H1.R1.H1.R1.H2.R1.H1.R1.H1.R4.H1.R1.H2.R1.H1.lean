import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-!
This is the a = 3 mod 8 child. The same common obstruction covers the
disjoint a = 7 mod 8 child in PR #72938.
The order-802 prime 18885983617 forces the chain
18885983617 → 304612639 → 40507 → 19. Since 5 divides both
304612639+1 and 19+1, the squarefree product of simple odd primes
cannot supply the two copies of 5. Thus this branch admits bound zero.

The sister reduction R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1,
theorem kn_d401, excludes the same odd multiples at the balance-equation
level through a second primitive factor and a collision at 31. We use
the parent's kernel_balance_one and facts and certify a single-root path.
The Lucas factor-list interface follows OMA.Core3E764.SmallCollisionPrimes.
-/

namespace OMA.Direct401

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private theorem numeric_cast_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) :
    (c : ZMod p) ≠ 1 := by
  intro he
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using he))

private theorem numeric_power_ne_one {p b e c : ℕ} (hc : c % p ≠ 1 % p)
    (he : (b : ZMod p)^e = (c : ZMod p)) : (b : ZMod p)^e ≠ 1 := by
  rw [he]
  exact numeric_cast_ne_one hc

private theorem numeric_lucas (n b : ℕ) (fs : List (ℕ × ℕ))
    (hfac : n - 1 = (fs.map (fun pe => pe.1 ^ pe.2)).prod)
    (hp : ∀ pe ∈ fs, Nat.Prime pe.1)
    (hfull : (b : ZMod n)^(n-1) = 1)
    (htests : ∀ pe ∈ fs, (b : ZMod n)^((n-1)/pe.1) ≠ 1) : n.Prime := by
  refine lucas_primality n (b : ZMod n) hfull ?_
  intro q hq hd
  rw [hfac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
  have heq : q = pe.1 :=
    (Nat.prime_dvd_prime_iff_eq hq (hp pe hpe)).mp (hq.dvd_of_dvd_pow hqx)
  subst q
  exact htests pe hpe


private theorem prime_18885983617 : Nat.Prime 18885983617 := by
  refine numeric_lucas 18885983617 15 [(2, 7), (3, 2), (401, 1), (40883, 1)] (by decide) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl <;> norm_num
  · change (15 : ZMod 18885983617) ^ 18885983616 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact numeric_power_ne_one (p := 18885983617) (b := 15) (e := 9442991808)
        (c := 18885983616) (by decide) (by reduce_mod_char)
    · exact numeric_power_ne_one (p := 18885983617) (b := 15) (e := 6295327872)
        (c := 55734618) (by decide) (by reduce_mod_char)
    · exact numeric_power_ne_one (p := 18885983617) (b := 15) (e := 47097216)
        (c := 4096) (by decide) (by reduce_mod_char)
    · exact numeric_power_ne_one (p := 18885983617) (b := 15) (e := 461952)
        (c := 16030710709) (by decide) (by reduce_mod_char)

private theorem prime_304612639 : Nat.Prime 304612639 := by
  refine numeric_lucas 304612639 7 [(2, 1), (3, 1), (11, 1), (37, 1), (124739, 1)] (by decide) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · change (7 : ZMod 304612639) ^ 304612638 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact numeric_power_ne_one (p := 304612639) (b := 7) (e := 152306319)
        (c := 304612638) (by decide) (by reduce_mod_char)
    · exact numeric_power_ne_one (p := 304612639) (b := 7) (e := 101537546)
        (c := 238655598) (by decide) (by reduce_mod_char)
    · exact numeric_power_ne_one (p := 304612639) (b := 7) (e := 27692058)
        (c := 207065366) (by decide) (by reduce_mod_char)
    · exact numeric_power_ne_one (p := 304612639) (b := 7) (e := 8232774)
        (c := 217112755) (by decide) (by reduce_mod_char)
    · exact numeric_power_ne_one (p := 304612639) (b := 7) (e := 2442)
        (c := 241874646) (by decide) (by reduce_mod_char)

private theorem impossible {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m + 1) * (1 + 3^11) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^11 * ∏ p ∈ P, p)
    (h401 : m % 802 = 401) : False := by
  have onlyThree : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨shift, seed, unique, _⟩ := facts hP onlyThree E
  have hd : 2^401 + 1 ∣ 2^m + 1 := two_pow_add_one_dvd_of_odd_mul (d := 401) h401
  have hroot : (18885983617 : ℕ) ∣ 2^401 + 1 := by decide +kernel
  have h0 := seed 18885983617 prime_18885983617 (by decide) (by decide) (hroot.trans hd)
  have h1 := shift 304612639 prime_304612639 (by decide) (by decide) 18885983617 h0 (by decide)
  have h2 := shift 40507 (by norm_num) (by decide) (by decide) 304612639 h1 (by decide)
  have h3 := shift 19 (by norm_num) (by decide) (by decide) 40507 h2 (by decide)
  exact (by decide : 304612639 ≠ 19) (unique 5 (by norm_num) (by decide) (by decide)
    304612639 h1 19 h3 (by decide) (by decide))

end OMA.Direct401

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ h401
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun large =>
      hp3 ((hiff p).mp ⟨prime, hp2, (prime.pow_dvd_iff_le_factorization hn0).mpr large⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨primes, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  exact OMA.Direct401.impossible primes balance h401
