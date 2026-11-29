import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1 (5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the parent's conditions, and no prime 7..13000 divides a) by extending the prime sieve on a
-- from 13000 to 15000: of the 207 primes q in (13000, 15000], 171 are shown not to divide a.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p.
--
-- PROVED BELOW, no hypothesis needed:
--   kill lemmas, one for each of the 171 primes q: the chain starts at a prime r of 2^(2q) + 1 (a = 2 mod 4, an odd multiple of 2q),
--     taken from the known factorizations (factordb) and re-checked by divisibility in Lean (kernel arithmetic),
--     or at the forced primes of the kernel; odd primes other than the repeated one of p + 1 for a simple p are
--     simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (96), a prime with two
--     sources (73), or the 5-adic budget (2).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (lucas_cert, from Mathlib lucas_primality).
--   gb_v<i>, gb_cov: kernel computations that every prime in (13000, 15000] is killed or in R (trial division by
--     2..113 rules out composite numbers).
--
-- R = the 36 primes in (13000, 15000] left open: 13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831.
-- H1 (OPEN): the parent conditions with the sieve extended to 15000 (no prime 7..15000 outside R divides a), and some prime 7..15000 (necessarily in R) divides a.
-- H2 (OPEN): the parent conditions with the bound raised: no prime 7..15000 divides a.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd budget_kernel5 bud5_cons)

-- H1: a prime of R divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 15000 → q ∉ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 15000 ∧ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the sieve bound raised to 15000.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 15000 → ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A


theorem lucas_cert (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : p - 1 = (fs.map fun x => x.1 ^ x.2).prod)
    (hprime : ∀ x ∈ fs, x.1.Prime)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (hne : ∀ x ∈ fs, (a : ZMod p) ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hpow ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).mp (hq.dvd_of_dvd_pow hqy)
  subst hqx
  exact hne x hx


set_option maxRecDepth 100000 in
theorem pr_2970850829 : Nat.Prime 2970850829 :=
  lucas_cert 2970850829 3 [(2, 2), (11, 1), (29, 1), (179, 1), (13007, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_479750189 : Nat.Prime 479750189 :=
  lucas_cert 479750189 3 [(2, 2), (9221, 1), (13007, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_226981552361 : Nat.Prime 226981552361 :=
  lucas_cert 226981552361 3 [(2, 3), (5, 1), (31, 1), (13009, 1), (14071, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_303581630081 : Nat.Prime 303581630081 :=
  lucas_cert 303581630081 3 [(2, 7), (5, 1), (13093, 1), (36229, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7476171569 : Nat.Prime 7476171569 :=
  lucas_cert 7476171569 3 [(2, 4), (41, 1), (11396603, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_120210581333726119553 : Nat.Prime 120210581333726119553 :=
  lucas_cert 120210581333726119553 3 [(2, 7), (9587, 1), (13103, 1), (7476171569, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_7476171569)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1413907119288979705141 : Nat.Prime 1413907119288979705141 :=
  lucas_cert 1413907119288979705141 6 [(2, 2), (3, 1), (5, 1), (37, 1), (41, 1), (229, 1), (6271, 1), (13121, 1), (824413, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_299438491049 : Nat.Prime 299438491049 :=
  lucas_cert 299438491049 3 [(2, 3), (103, 1), (131, 1), (211, 1), (13147, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_79482886529 : Nat.Prime 79482886529 :=
  lucas_cert 79482886529 3 [(2, 7), (13159, 1), (47189, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_201484109724641 : Nat.Prime 201484109724641 :=
  lucas_cert 201484109724641 3 [(2, 5), (5, 1), (23, 1), (13163, 1), (4159471, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_29261215157 : Nat.Prime 29261215157 :=
  lucas_cert 29261215157 3 [(2, 2), (173, 1), (3209, 1), (13177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_143449131874613 : Nat.Prime 143449131874613 :=
  lucas_cert 143449131874613 3 [(2, 2), (13183, 1), (33503, 1), (81197, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_181294877 : Nat.Prime 181294877 :=
  lucas_cert 181294877 3 [(2, 2), (7, 1), (491, 1), (13187, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4814913625074661 : Nat.Prime 4814913625074661 :=
  lucas_cert 4814913625074661 6 [(2, 2), (3, 1), (5, 1), (23, 1), (59, 1), (83, 1), (13219, 1), (53899, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2985901873949 : Nat.Prime 2985901873949 :=
  lucas_cert 2985901873949 3 [(2, 2), (7, 1), (229, 1), (13229, 1), (35201, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_15366947873 : Nat.Prime 15366947873 :=
  lucas_cert 15366947873 3 [(2, 5), (13291, 1), (36131, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_635469293 : Nat.Prime 635469293 :=
  lucas_cert 635469293 3 [(2, 2), (11953, 1), (13291, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_281325481 : Nat.Prime 281325481 :=
  lucas_cert 281325481 7 [(2, 3), (3, 1), (5, 1), (2344379, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_153337808357961724909 : Nat.Prime 153337808357961724909 :=
  lucas_cert 153337808357961724909 6 [(2, 2), (3, 2), (31, 1), (13309, 1), (36697, 1), (281325481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_281325481)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3422399537 : Nat.Prime 3422399537 :=
  lucas_cert 3422399537 3 [(2, 4), (13313, 1), (16067, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_29973009389 : Nat.Prime 29973009389 :=
  lucas_cert 29973009389 3 [(2, 2), (7, 1), (47, 1), (1709, 1), (13327, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_144881309 : Nat.Prime 144881309 :=
  lucas_cert 144881309 3 [(2, 2), (11, 1), (13, 1), (19, 1), (13331, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_454737213798333929 : Nat.Prime 454737213798333929 :=
  lucas_cert 454737213798333929 3 [(2, 3), (7, 1), (11, 2), (59, 1), (67, 1), (311, 1), (4093, 1), (13337, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_15710608313 : Nat.Prime 15710608313 :=
  lucas_cert 15710608313 3 [(2, 3), (7, 1), (43, 1), (487, 1), (13397, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_181263077 : Nat.Prime 181263077 :=
  lucas_cert 181263077 3 [(2, 2), (31, 1), (109, 1), (13411, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5065217149 : Nat.Prime 5065217149 :=
  lucas_cert 5065217149 2 [(2, 2), (3, 1), (251, 1), (1681679, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_271840073952533 : Nat.Prime 271840073952533 :=
  lucas_cert 271840073952533 3 [(2, 2), (13417, 1), (5065217149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_5065217149)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_19607354453 : Nat.Prime 19607354453 :=
  lucas_cert 19607354453 3 [(2, 2), (7, 1), (53, 1), (983, 1), (13441, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_74304709481 : Nat.Prime 74304709481 :=
  lucas_cert 74304709481 15 [(2, 3), (5, 1), (13457, 1), (138041, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_334367069 : Nat.Prime 334367069 :=
  lucas_cert 334367069 3 [(2, 2), (7, 1), (887, 1), (13463, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_122138273 : Nat.Prime 122138273 :=
  lucas_cert 122138273 3 [(2, 5), (283, 1), (13487, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5767790813 : Nat.Prime 5767790813 :=
  lucas_cert 5767790813 3 [(2, 2), (7, 1), (13537, 1), (15217, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8761183793 : Nat.Prime 8761183793 :=
  lucas_cert 8761183793 3 [(2, 4), (31, 1), (1301, 1), (13577, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_24691825673 : Nat.Prime 24691825673 :=
  lucas_cert 24691825673 3 [(2, 3), (43, 1), (5279, 1), (13597, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1449176597873 : Nat.Prime 1449176597873 :=
  lucas_cert 1449176597873 3 [(2, 4), (79, 1), (13613, 1), (84221, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_190559969 : Nat.Prime 190559969 :=
  lucas_cert 190559969 7 [(2, 5), (19, 1), (23, 1), (13627, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_16998918241 : Nat.Prime 16998918241 :=
  lucas_cert 16998918241 11 [(2, 5), (3, 1), (5, 1), (43, 1), (823591, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_22678940657801098949 : Nat.Prime 22678940657801098949 :=
  lucas_cert 22678940657801098949 3 [(2, 2), (37, 1), (659, 1), (13679, 1), (16998918241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_16998918241)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_46772985869 : Nat.Prime 46772985869 :=
  lucas_cert 46772985869 3 [(2, 2), (7, 2), (13681, 1), (17443, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_48018389537 : Nat.Prime 48018389537 :=
  lucas_cert 48018389537 3 [(2, 5), (13, 1), (8431, 1), (13691, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_395624149 : Nat.Prime 395624149 :=
  lucas_cert 395624149 11 [(2, 2), (3, 1), (29, 1), (83, 1), (13697, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2213962884281 : Nat.Prime 2213962884281 :=
  lucas_cert 2213962884281 13 [(2, 3), (5, 1), (7, 1), (17, 1), (13711, 1), (33923, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8347856401 : Nat.Prime 8347856401 :=
  lucas_cert 8347856401 7 [(2, 4), (3, 2), (5, 2), (13, 2), (13721, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_119083661 : Nat.Prime 119083661 :=
  lucas_cert 119083661 3 [(2, 2), (5, 1), (433, 1), (13751, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_528958961177 : Nat.Prime 528958961177 :=
  lucas_cert 528958961177 3 [(2, 3), (31, 1), (227, 1), (683, 1), (13757, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_29524965641 : Nat.Prime 29524965641 :=
  lucas_cert 29524965641 3 [(2, 3), (5, 1), (19, 1), (2819, 1), (13781, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_264207613 : Nat.Prime 264207613 :=
  lucas_cert 264207613 5 [(2, 2), (3, 1), (131, 1), (168071, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_18594682390953329 : Nat.Prime 18594682390953329 :=
  lucas_cert 18594682390953329 3 [(2, 4), (11, 1), (29, 1), (13789, 1), (264207613, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_264207613)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_142184897 : Nat.Prime 142184897 :=
  lucas_cert 142184897 5 [(2, 6), (7, 1), (23, 1), (13799, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1697653493 : Nat.Prime 1697653493 :=
  lucas_cert 1697653493 3 [(2, 2), (59, 1), (521, 1), (13807, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4910038355538817337 : Nat.Prime 4910038355538817337 :=
  lucas_cert 4910038355538817337 3 [(2, 3), (11, 1), (53, 1), (503, 1), (3847, 1), (13829, 1), (39341, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_386697616517 : Nat.Prime 386697616517 :=
  lucas_cert 386697616517 3 [(2, 2), (13829, 1), (6990701, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_509850815542301 : Nat.Prime 509850815542301 :=
  lucas_cert 509850815542301 3 [(2, 2), (5, 2), (8951, 1), (13831, 1), (41183, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_107776442146918037 : Nat.Prime 107776442146918037 :=
  lucas_cert 107776442146918037 3 [(2, 2), (73, 1), (137, 1), (3677, 1), (13841, 1), (52937, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_22402750167353 : Nat.Prime 22402750167353 :=
  lucas_cert 22402750167353 3 [(2, 3), (53, 1), (1783, 1), (2141, 1), (13841, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_267544618933 : Nat.Prime 267544618933 :=
  lucas_cert 267544618933 6 [(2, 2), (3, 1), (13877, 1), (1606643, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1814048311 : Nat.Prime 1814048311 :=
  lucas_cert 1814048311 3 [(2, 1), (3, 1), (5, 1), (29, 1), (43, 1), (48491, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_32580474558004613 : Nat.Prime 32580474558004613 :=
  lucas_cert 32580474558004613 3 [(2, 2), (17, 1), (19, 1), (13901, 1), (1814048311, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1814048311)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_21278893586729 : Nat.Prime 21278893586729 :=
  lucas_cert 21278893586729 3 [(2, 3), (137, 1), (653, 1), (2137, 1), (13913, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_29326433573 : Nat.Prime 29326433573 :=
  lucas_cert 29326433573 3 [(2, 2), (433, 1), (1217, 1), (13913, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_101082084137 : Nat.Prime 101082084137 :=
  lucas_cert 101082084137 3 [(2, 3), (11, 1), (13967, 1), (82241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1042679565041 : Nat.Prime 1042679565041 :=
  lucas_cert 1042679565041 3 [(2, 4), (5, 1), (29, 1), (14011, 1), (32077, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2018556583 : Nat.Prime 2018556583 :=
  lucas_cert 2018556583 14 [(2, 1), (3, 1), (7, 1), (593, 1), (81047, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3620461893861890787097 : Nat.Prime 3620461893861890787097 :=
  lucas_cert 3620461893861890787097 5 [(2, 3), (3, 1), (14033, 1), (5325511, 1), (2018556583, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2018556583)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5211476098793 : Nat.Prime 5211476098793 :=
  lucas_cert 5211476098793 3 [(2, 3), (17, 1), (593, 1), (4597, 1), (14057, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5466892255056293 : Nat.Prime 5466892255056293 :=
  lucas_cert 5466892255056293 3 [(2, 2), (31, 1), (911, 1), (14071, 1), (3439343, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_22090723393 : Nat.Prime 22090723393 :=
  lucas_cert 22090723393 5 [(2, 6), (3, 1), (8171, 1), (14081, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_314019367169 : Nat.Prime 314019367169 :=
  lucas_cert 314019367169 3 [(2, 8), (13, 1), (6701, 1), (14081, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_251612453 : Nat.Prime 251612453 :=
  lucas_cert 251612453 3 [(2, 2), (7, 3), (13, 1), (14107, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_35069774809 : Nat.Prime 35069774809 :=
  lucas_cert 35069774809 19 [(2, 3), (3, 1), (14143, 1), (103319, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_275304157 : Nat.Prime 275304157 :=
  lucas_cert 275304157 6 [(2, 2), (3, 1), (1621, 1), (14153, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_542769209 : Nat.Prime 542769209 :=
  lucas_cert 542769209 3 [(2, 3), (4787, 1), (14173, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_74268570029 : Nat.Prime 74268570029 :=
  lucas_cert 74268570029 3 [(2, 2), (14207, 1), (1306901, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_321137158705004717 : Nat.Prime 321137158705004717 :=
  lucas_cert 321137158705004717 3 [(2, 2), (211, 1), (223, 1), (9431, 1), (12697, 1), (14249, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3966450749 : Nat.Prime 3966450749 :=
  lucas_cert 3966450749 3 [(2, 2), (13, 1), (5333, 1), (14303, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_427279755771461 : Nat.Prime 427279755771461 :=
  lucas_cert 427279755771461 3 [(2, 2), (5, 1), (179, 1), (14321, 1), (8334047, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_518263433 : Nat.Prime 518263433 :=
  lucas_cert 518263433 3 [(2, 3), (4523, 1), (14323, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1639692577 : Nat.Prime 1639692577 :=
  lucas_cert 1639692577 5 [(2, 5), (3, 2), (397, 1), (14341, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2591190509 : Nat.Prime 2591190509 :=
  lucas_cert 2591190509 3 [(2, 2), (14369, 1), (45083, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_384847615940024849 : Nat.Prime 384847615940024849 :=
  lucas_cert 384847615940024849 3 [(2, 4), (13, 1), (14407, 1), (216091, 1), (594313, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_807208579481 : Nat.Prime 807208579481 :=
  lucas_cert 807208579481 3 [(2, 3), (5, 1), (79, 1), (89, 1), (199, 1), (14423, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_617122837 : Nat.Prime 617122837 :=
  lucas_cert 617122837 5 [(2, 2), (3, 2), (11, 1), (149, 1), (10459, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_35622798642989 : Nat.Prime 35622798642989 :=
  lucas_cert 35622798642989 3 [(2, 2), (14431, 1), (617122837, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_617122837)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_52568812346381 : Nat.Prime 52568812346381 :=
  lucas_cert 52568812346381 3 [(2, 2), (5, 1), (11, 1), (14447, 1), (16539707, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1095866661629 : Nat.Prime 1095866661629 :=
  lucas_cert 1095866661629 3 [(2, 2), (14449, 1), (18960943, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_48561969917 : Nat.Prime 48561969917 :=
  lucas_cert 48561969917 3 [(2, 2), (229, 1), (3659, 1), (14489, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8100626033 : Nat.Prime 8100626033 :=
  lucas_cert 8100626033 3 [(2, 4), (83, 1), (421, 1), (14489, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_397663793 : Nat.Prime 397663793 :=
  lucas_cert 397663793 3 [(2, 4), (1709, 1), (14543, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_992080637526221 : Nat.Prime 992080637526221 :=
  lucas_cert 992080637526221 10 [(2, 2), (5, 1), (11, 1), (181, 1), (571, 1), (2999, 1), (14549, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_13473176813 : Nat.Prime 13473176813 :=
  lucas_cert 13473176813 3 [(2, 2), (14561, 1), (231323, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_27576041869 : Nat.Prime 27576041869 :=
  lucas_cert 27576041869 6 [(2, 2), (3, 3), (14593, 1), (17497, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_16838361908129 : Nat.Prime 16838361908129 :=
  lucas_cert 16838361908129 3 [(2, 5), (19, 1), (14621, 1), (1894171, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_649235021 : Nat.Prime 649235021 :=
  lucas_cert 649235021 3 [(2, 2), (5, 1), (7, 1), (317, 1), (14629, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_28308709141 : Nat.Prime 28308709141 :=
  lucas_cert 28308709141 7 [(2, 2), (3, 1), (5, 1), (19, 1), (1697, 1), (14633, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_52831272661 : Nat.Prime 52831272661 :=
  lucas_cert 52831272661 7 [(2, 2), (3, 1), (5, 1), (14639, 1), (60149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4248077324963 : Nat.Prime 4248077324963 :=
  lucas_cert 4248077324963 2 [(2, 1), (443, 1), (7027, 1), (682321, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2987859698048776273 : Nat.Prime 2987859698048776273 :=
  lucas_cert 2987859698048776273 5 [(2, 4), (3, 1), (14653, 1), (4248077324963, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_4248077324963)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_45933890578333136801 : Nat.Prime 45933890578333136801 :=
  lucas_cert 45933890578333136801 13 [(2, 5), (5, 2), (14699, 1), (667559, 1), (5851481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_56691484229 : Nat.Prime 56691484229 :=
  lucas_cert 56691484229 3 [(2, 2), (269, 1), (3581, 1), (14713, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_720249161 : Nat.Prime 720249161 :=
  lucas_cert 720249161 13 [(2, 3), (5, 1), (1223, 1), (14723, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1773052627 : Nat.Prime 1773052627 :=
  lucas_cert 1773052627 2 [(2, 1), (3, 1), (31, 1), (41, 1), (43, 1), (5407, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8462503592461189 : Nat.Prime 8462503592461189 :=
  lucas_cert 8462503592461189 6 [(2, 2), (3, 4), (14731, 1), (1773052627, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1773052627)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2650537873 : Nat.Prime 2650537873 :=
  lucas_cert 2650537873 5 [(2, 4), (3, 2), (1249, 1), (14737, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_123635499489769 : Nat.Prime 123635499489769 :=
  lucas_cert 123635499489769 13 [(2, 3), (3, 1), (7, 1), (673, 1), (14737, 1), (74201, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_21837154553 : Nat.Prime 21837154553 :=
  lucas_cert 21837154553 3 [(2, 3), (53, 1), (3491, 1), (14753, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_157336661 : Nat.Prime 157336661 :=
  lucas_cert 157336661 2 [(2, 2), (5, 1), (13, 1), (463, 1), (1307, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1762105802522800541 : Nat.Prime 1762105802522800541 :=
  lucas_cert 1762105802522800541 3 [(2, 2), (5, 1), (13, 1), (2917, 1), (14767, 1), (157336661, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_157336661)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_286722599 : Nat.Prime 286722599 :=
  lucas_cert 286722599 7 [(2, 1), (11527, 1), (12437, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_69135070318448597 : Nat.Prime 69135070318448597 :=
  lucas_cert 69135070318448597 3 [(2, 2), (7, 1), (11, 1), (53, 1), (14771, 1), (286722599, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_286722599)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_519609630313480328813 : Nat.Prime 519609630313480328813 :=
  lucas_cert 519609630313480328813 3 [(2, 2), (167, 1), (821, 1), (4513, 1), (14783, 1), (14201351, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8832994831799 : Nat.Prime 8832994831799 :=
  lucas_cert 8832994831799 13 [(2, 1), (79, 1), (12347, 1), (4527823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5499216269 : Nat.Prime 5499216269 :=
  lucas_cert 5499216269 3 [(2, 2), (7, 1), (13, 1), (1021, 1), (14797, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_8800284797 : Nat.Prime 8800284797 :=
  lucas_cert 8800284797 3 [(2, 2), (19, 1), (7817, 1), (14813, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4965928824869 : Nat.Prime 4965928824869 :=
  lucas_cert 4965928824869 3 [(2, 2), (11, 1), (37, 1), (277, 1), (743, 1), (14821, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_195775709 : Nat.Prime 195775709 :=
  lucas_cert 195775709 3 [(2, 2), (3301, 1), (14827, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_106863997 : Nat.Prime 106863997 :=
  lucas_cert 106863997 5 [(2, 2), (3, 1), (599, 1), (14867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_11989420468244190689 : Nat.Prime 11989420468244190689 :=
  lucas_cert 11989420468244190689 3 [(2, 5), (109, 1), (14869, 1), (104233, 1), (2217863, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_392957933 : Nat.Prime 392957933 :=
  lucas_cert 392957933 3 [(2, 2), (6607, 1), (14869, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4263726241 : Nat.Prime 4263726241 :=
  lucas_cert 4263726241 21 [(2, 5), (3, 2), (5, 1), (199, 1), (14879, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_10726137941 : Nat.Prime 10726137941 :=
  lucas_cert 10726137941 14 [(2, 2), (5, 1), (7, 1), (37, 1), (139, 1), (14897, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_15297167494373 : Nat.Prime 15297167494373 :=
  lucas_cert 15297167494373 3 [(2, 2), (193, 1), (929, 1), (1427, 1), (14947, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_617544617 : Nat.Prime 617544617 :=
  lucas_cert 617544617 3 [(2, 3), (13, 1), (397, 1), (14957, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_226269497 : Nat.Prime 226269497 :=
  lucas_cert 226269497 3 [(2, 3), (31, 1), (61, 1), (14957, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_54043059709 : Nat.Prime 54043059709 :=
  lucas_cert 54043059709 6 [(2, 2), (3, 4), (11, 1), (1013, 1), (14969, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_141019997 : Nat.Prime 141019997 :=
  lucas_cert 141019997 3 [(2, 2), (13, 1), (181, 1), (14983, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13001 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13001) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13001) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37598893 : 37598893 ∈ P := S2 37598893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37598893 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g967 : 967 ∈ P := S1 967 (by norm_num) (by norm_num) (hnz (by norm_num)) 37598893 g37598893 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 967 g967 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13007 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13007) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13007) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2970850829 : 2970850829 ∈ P := S2 2970850829 pr_2970850829 (by norm_num) (hnz (by norm_num)) (R 2970850829 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g479750189 : 479750189 ∈ P := S2 479750189 pr_479750189 (by norm_num) (hnz (by norm_num)) (R 479750189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 479750189 g479750189 2970850829 g2970850829 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13009 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13009) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13009) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g226981552361 : 226981552361 ∈ P := S2 226981552361 pr_226981552361 (by norm_num) (hnz (by norm_num)) (R 226981552361 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g997 : 997 ∈ P := S1 997 (by norm_num) (by norm_num) (hnz (by norm_num)) 226981552361 g226981552361 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 997 g997 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g10957 : 10957 ∈ P := S1 10957 (by norm_num) (by norm_num) (hnz (by norm_num)) 226981552361 g226981552361 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g5479 : 5479 ∈ P := S1 5479 (by norm_num) (by norm_num) (hnz (by norm_num)) 10957 g10957 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g499 (by simp) (show 5 ^ 3 ∣ 499 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g5479 (by simp) (show 5 ^ 1 ∣ 5479 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b2.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13037 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13037) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13037) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g625777 : 625777 ∈ P := S2 625777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 625777 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g2251 : 2251 ∈ P := S1 2251 (by norm_num) (by norm_num) (hnz (by norm_num)) 625777 g625777 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g563 : 563 ∈ P := S1 563 (by norm_num) (by norm_num) (hnz (by norm_num)) 2251 g2251 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 563 g563 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 563 g563 47 g47 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13063 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13063) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13063) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52253 : 52253 ∈ P := S2 52253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52253 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52253 g52253 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13093 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13093) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13093) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g314233 : 314233 ∈ P := S2 314233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 314233 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 314233 g314233 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g303581630081 : 303581630081 ∈ P := S2 303581630081 pr_303581630081 (by norm_num) (hnz (by norm_num)) (R 303581630081 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 303581630081 g303581630081 59 g59 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13099 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13099) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13099) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g157189 : 157189 ∈ P := S2 157189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1429 : 1429 ∈ P := S1 1429 (by norm_num) (by norm_num) (hnz (by norm_num)) 157189 g157189 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 157189 g157189 1429 g1429 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13103 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13103) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13103) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g120210581333726119553 : 120210581333726119553 ∈ P := S2 120210581333726119553 pr_120210581333726119553 (by norm_num) (hnz (by norm_num)) (R 120210581333726119553 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g4664669 : 4664669 ∈ P := S2 4664669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4664669 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4664669 g4664669 120210581333726119553 g120210581333726119553 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13121 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13121) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13121) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1413907119288979705141 : 1413907119288979705141 ∈ P := S2 1413907119288979705141 pr_1413907119288979705141 (by norm_num) (hnz (by norm_num)) (R 1413907119288979705141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (hnz (by norm_num)) 1413907119288979705141 g1413907119288979705141 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 467 g467 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13147 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13147) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13147) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g299438491049 : 299438491049 ∈ P := S2 299438491049 pr_299438491049 (by norm_num) (hnz (by norm_num)) (R 299438491049 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 299438491049 g299438491049 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13151 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13151) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13151) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3945301 : 3945301 ∈ P := S2 3945301 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3945301 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1972651 : 1972651 ∈ P := S1 1972651 (by norm_num) (by norm_num) (hnz (by norm_num)) 3945301 g3945301 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g39295189 : 39295189 ∈ P := S2 39295189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39295189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 39295189 g39295189 1972651 g1972651 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13159 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13159) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13159) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g79482886529 : 79482886529 ∈ P := S2 79482886529 pr_79482886529 (by norm_num) (hnz (by norm_num)) (R 79482886529 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 79482886529 g79482886529 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 79482886529 g79482886529 1019 g1019 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13163) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13163) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g201484109724641 : 201484109724641 ∈ P := S2 201484109724641 pr_201484109724641 (by norm_num) (hnz (by norm_num)) (R 201484109724641 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 201484109724641 g201484109724641 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13171 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13171) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13171) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1580521 : 1580521 ∈ P := S2 1580521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1580521 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g790261 : 790261 ∈ P := S1 790261 (by norm_num) (by norm_num) (hnz (by norm_num)) 1580521 g1580521 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 790261 g790261 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13177 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13177) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13177) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g29261215157 : 29261215157 ∈ P := S2 29261215157 pr_29261215157 (by norm_num) (hnz (by norm_num)) (R 29261215157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g52709 : 52709 ∈ P := S2 52709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52709 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52709 g52709 29261215157 g29261215157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13183 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13183) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13183) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g143449131874613 : 143449131874613 ∈ P := S2 143449131874613 pr_143449131874613 (by norm_num) (hnz (by norm_num)) (R 143449131874613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g52733 : 52733 ∈ P := S2 52733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52733 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52733 g52733 143449131874613 g143449131874613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13187 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13187) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13187) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g181294877 : 181294877 ∈ P := S2 181294877 pr_181294877 (by norm_num) (hnz (by norm_num)) (R 181294877 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 181294877 g181294877 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 181294877 g181294877 23 g23 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13217 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13217) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13217) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g317209 : 317209 ∈ P := S2 317209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 317209 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g31721 : 31721 ∈ P := S1 31721 (by norm_num) (by norm_num) (hnz (by norm_num)) 317209 g317209 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 31721 g31721 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13219 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13219) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13219) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4814913625074661 : 4814913625074661 ∈ P := S2 4814913625074661 pr_4814913625074661 (by norm_num) (hnz (by norm_num)) (R 4814913625074661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4814913625074661 g4814913625074661 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13229 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13229) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13229) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2985901873949 : 2985901873949 ∈ P := S2 2985901873949 pr_2985901873949 (by norm_num) (hnz (by norm_num)) (R 2985901873949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g2047733 : 2047733 ∈ P := S1 2047733 (by norm_num) (by norm_num) (hnz (by norm_num)) 2985901873949 g2985901873949 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2047733 g2047733 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13249 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13249) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13249) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g953929 : 953929 ∈ P := S2 953929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 953929 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g95393 : 95393 ∈ P := S1 95393 (by norm_num) (by norm_num) (hnz (by norm_num)) 953929 g953929 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g529961 : 529961 ∈ P := S2 529961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 529961 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 529961 g529961 95393 g95393 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13267 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13267) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13267) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g53069 : 53069 ∈ P := S2 53069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 53069 g53069 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53069 g53069 29 g29 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13291 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13291) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13291) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15366947873 : 15366947873 ∈ P := S2 15366947873 pr_15366947873 (by norm_num) (hnz (by norm_num)) (R 15366947873 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g635469293 : 635469293 ∈ P := S2 635469293 pr_635469293 (by norm_num) (hnz (by norm_num)) (R 635469293 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 635469293 g635469293 15366947873 g15366947873 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13297 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13297) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13297) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g53189 : 53189 ∈ P := S2 53189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53189 g53189 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13309 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13309) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13309) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g153337808357961724909 : 153337808357961724909 ∈ P := S2 153337808357961724909 pr_153337808357961724909 (by norm_num) (hnz (by norm_num)) (R 153337808357961724909 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 153337808357961724909 g153337808357961724909 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13313 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13313) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13313) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3422399537 : 3422399537 ∈ P := S2 3422399537 pr_3422399537 (by norm_num) (hnz (by norm_num)) (R 3422399537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g266261 : 266261 ∈ P := S2 266261 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 266261 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 266261 g266261 3422399537 g3422399537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13327 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13327) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13327) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g29973009389 : 29973009389 ∈ P := S2 29973009389 pr_29973009389 (by norm_num) (hnz (by norm_num)) (R 29973009389 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g53309 : 53309 ∈ P := S2 53309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53309 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53309 g53309 29973009389 g29973009389 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13331 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13331) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13331) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g144881309 : 144881309 ∈ P := S2 144881309 pr_144881309 (by norm_num) (hnz (by norm_num)) (R 144881309 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 144881309 g144881309 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13337 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13337) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13337) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g454737213798333929 : 454737213798333929 ∈ P := S2 454737213798333929 pr_454737213798333929 (by norm_num) (hnz (by norm_num)) (R 454737213798333929 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 454737213798333929 g454737213798333929 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13367 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13367) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13367) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g97151357 : 97151357 ∈ P := S2 97151357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97151357 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g267341 : 267341 ∈ P := S2 267341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 267341 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 267341 g267341 97151357 g97151357 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13381 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13381) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13381) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g374669 : 374669 ∈ P := S2 374669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 374669 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 374669 g374669 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13397 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13397) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13397) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15710608313 : 15710608313 ∈ P := S2 15710608313 pr_15710608313 (by norm_num) (hnz (by norm_num)) (R 15710608313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 15710608313 g15710608313 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13399 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13399) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13399) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39125081 : 39125081 ∈ P := S2 39125081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39125081 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g53597 : 53597 ∈ P := S2 53597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53597 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53597 g53597 39125081 g39125081 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13411 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13411) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13411) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g181263077 : 181263077 ∈ P := S2 181263077 pr_181263077 (by norm_num) (hnz (by norm_num)) (R 181263077 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 181263077 g181263077 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13417 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13417) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13417) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g271840073952533 : 271840073952533 ∈ P := S2 271840073952533 pr_271840073952533 (by norm_num) (hnz (by norm_num)) (R 271840073952533 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g214673 : 214673 ∈ P := S2 214673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214673 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 214673 g214673 271840073952533 g271840073952533 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13421 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13421) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13421) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41014577 : 41014577 ∈ P := S2 41014577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41014577 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 41014577 g41014577 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41014577 g41014577 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13441 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13441) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13441) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g19607354453 : 19607354453 ∈ P := S2 19607354453 pr_19607354453 (by norm_num) (hnz (by norm_num)) (R 19607354453 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11547323 : 11547323 ∈ P := S1 11547323 (by norm_num) (by norm_num) (hnz (by norm_num)) 19607354453 g19607354453 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11547323 g11547323 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13451 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13451) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13451) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g76509289 : 76509289 ∈ P := S2 76509289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 76509289 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g53503 : 53503 ∈ P := S1 53503 (by norm_num) (by norm_num) (hnz (by norm_num)) 76509289 g76509289 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 76509289 g76509289 53503 g53503 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13457 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13457) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13457) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g74304709481 : 74304709481 ∈ P := S2 74304709481 pr_74304709481 (by norm_num) (hnz (by norm_num)) (R 74304709481 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3209 : 3209 ∈ P := S1 3209 (by norm_num) (by norm_num) (hnz (by norm_num)) 74304709481 g74304709481 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 74304709481 g74304709481 3209 g3209 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13463 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13463) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13463) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g334367069 : 334367069 ∈ P := S2 334367069 pr_334367069 (by norm_num) (hnz (by norm_num)) (R 334367069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11145569 : 11145569 ∈ P := S1 11145569 (by norm_num) (by norm_num) (hnz (by norm_num)) 334367069 g334367069 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 334367069 g334367069 11145569 g11145569 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13477 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13477) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13477) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g646897 : 646897 ∈ P := S2 646897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 646897 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 646897 g646897 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13487 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13487) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13487) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g122138273 : 122138273 ∈ P := S2 122138273 pr_122138273 (by norm_num) (hnz (by norm_num)) (R 122138273 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g20356379 : 20356379 ∈ P := S1 20356379 (by norm_num) (by norm_num) (hnz (by norm_num)) 122138273 g122138273 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20356379 g20356379 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13499 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13499) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13499) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g269981 : 269981 ∈ P := S2 269981 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 269981 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269981 g269981 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13513 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13513) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13513) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2918809 : 2918809 ∈ P := S2 2918809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2918809 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 2918809 g2918809 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13523 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13523) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13523) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g432737 : 432737 ∈ P := S2 432737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 432737 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 432737 g432737 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13537 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13537) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13537) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5767790813 : 5767790813 ∈ P := S2 5767790813 pr_5767790813 (by norm_num) (hnz (by norm_num)) (R 5767790813 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5767790813 g5767790813 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13553 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13553) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13553) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g758969 : 758969 ∈ P := S2 758969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 758969 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 758969 g758969 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13567 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13567) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13567) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54269 : 54269 ∈ P := S2 54269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54269 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54269 g54269 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13577 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13577) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13577) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8761183793 : 8761183793 ∈ P := S2 8761183793 pr_8761183793 (by norm_num) (hnz (by norm_num)) (R 8761183793 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8761183793 g8761183793 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13597 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13597) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13597) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g24691825673 : 24691825673 ∈ P := S2 24691825673 pr_24691825673 (by norm_num) (hnz (by norm_num)) (R 24691825673 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24691825673 g24691825673 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13613 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13613) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13613) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1449176597873 : 1449176597873 ∈ P := S2 1449176597873 pr_1449176597873 (by norm_num) (hnz (by norm_num)) (R 1449176597873 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1449176597873 g1449176597873 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13627 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13627) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13627) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g190559969 : 190559969 ∈ P := S2 190559969 pr_190559969 (by norm_num) (hnz (by norm_num)) (R 190559969 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 190559969 g190559969 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13649 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13649) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13649) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4367681 : 4367681 ∈ P := S2 4367681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4367681 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4367681 g4367681 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13679 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13679) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13679) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g22678940657801098949 : 22678940657801098949 ∈ P := S2 22678940657801098949 pr_22678940657801098949 (by norm_num) (hnz (by norm_num)) (R 22678940657801098949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g437729 : 437729 ∈ P := S2 437729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 437729 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 437729 g437729 22678940657801098949 g22678940657801098949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13681 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13681) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13681) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g46772985869 : 46772985869 ∈ P := S2 46772985869 pr_46772985869 (by norm_num) (hnz (by norm_num)) (R 46772985869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 46772985869 g46772985869 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13691 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13691) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13691) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g48018389537 : 48018389537 ∈ P := S2 48018389537 pr_48018389537 (by norm_num) (hnz (by norm_num)) (R 48018389537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g2135797 : 2135797 ∈ P := S2 2135797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2135797 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2135797 g2135797 48018389537 g48018389537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13693 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13693) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13693) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54773 : 54773 ∈ P := S2 54773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54773 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54773 g54773 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13697 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13697) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13697) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g395624149 : 395624149 ∈ P := S2 395624149 pr_395624149 (by norm_num) (hnz (by norm_num)) (R 395624149 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g344021 : 344021 ∈ P := S1 344021 (by norm_num) (by norm_num) (hnz (by norm_num)) 395624149 g395624149 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 395624149 g395624149 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 344021 g344021 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13709 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13709) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13709) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g109673 : 109673 ∈ P := S2 109673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109673 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 109673 g109673 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13711 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13711) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13711) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2213962884281 : 2213962884281 ∈ P := S2 2213962884281 pr_2213962884281 (by norm_num) (hnz (by norm_num)) (R 2213962884281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g219377 : 219377 ∈ P := S2 219377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 219377 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 219377 g219377 2213962884281 g2213962884281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13721 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13721) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13721) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8347856401 : 8347856401 ∈ P := S2 8347856401 pr_8347856401 (by norm_num) (hnz (by norm_num)) (R 8347856401 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 8347856401 g8347856401 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 8347856401 g8347856401 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47 g47 311 g311 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13729 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13729) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13729) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54917 : 54917 ∈ P := S2 54917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54917 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54917 g54917 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13751 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13751) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13751) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g119083661 : 119083661 ∈ P := S2 119083661 pr_119083661 (by norm_num) (hnz (by norm_num)) (R 119083661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 119083661 g119083661 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13757 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13757) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13757) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g528958961177 : 528958961177 ∈ P := S2 528958961177 pr_528958961177 (by norm_num) (hnz (by norm_num)) (R 528958961177 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g20147 : 20147 ∈ P := S1 20147 (by norm_num) (by norm_num) (hnz (by norm_num)) 528958961177 g528958961177 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 528958961177 g528958961177 20147 g20147 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13759 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13759) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13759) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10291733 : 10291733 ∈ P := S2 10291733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10291733 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10291733 g10291733 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13781 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13781) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13781) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g29524965641 : 29524965641 ∈ P := S2 29524965641 pr_29524965641 (by norm_num) (hnz (by norm_num)) (R 29524965641 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29524965641 g29524965641 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13789 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13789) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13789) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g165469 : 165469 ∈ P := S2 165469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 165469 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g16547 : 16547 ∈ P := S1 16547 (by norm_num) (by norm_num) (hnz (by norm_num)) 165469 g165469 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g18594682390953329 : 18594682390953329 ∈ P := S2 18594682390953329 pr_18594682390953329 (by norm_num) (hnz (by norm_num)) (R 18594682390953329 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18594682390953329 g18594682390953329 16547 g16547 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13799 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13799) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13799) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g142184897 : 142184897 ∈ P := S2 142184897 pr_142184897 (by norm_num) (hnz (by norm_num)) (R 142184897 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 142184897 g142184897 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13807 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13807) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13807) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1697653493 : 1697653493 ∈ P := S2 1697653493 pr_1697653493 (by norm_num) (hnz (by norm_num)) (R 1697653493 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1697653493 g1697653493 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13829 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13829) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13829) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4910038355538817337 : 4910038355538817337 ∈ P := S2 4910038355538817337 pr_4910038355538817337 (by norm_num) (hnz (by norm_num)) (R 4910038355538817337 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g386697616517 : 386697616517 ∈ P := S2 386697616517 pr_386697616517 (by norm_num) (hnz (by norm_num)) (R 386697616517 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 386697616517 g386697616517 4910038355538817337 g4910038355538817337 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13831) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13831) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g509850815542301 : 509850815542301 ∈ P := S2 509850815542301 pr_509850815542301 (by norm_num) (hnz (by norm_num)) (R 509850815542301 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 509850815542301 g509850815542301 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 359 g359 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13841 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13841) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13841) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g107776442146918037 : 107776442146918037 ∈ P := S2 107776442146918037 pr_107776442146918037 (by norm_num) (hnz (by norm_num)) (R 107776442146918037 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g22402750167353 : 22402750167353 ∈ P := S2 22402750167353 pr_22402750167353 (by norm_num) (hnz (by norm_num)) (R 22402750167353 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22402750167353 g22402750167353 107776442146918037 g107776442146918037 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13859 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13859) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13859) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g443489 : 443489 ∈ P := S2 443489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 443489 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g14783 : 14783 ∈ P := S1 14783 (by norm_num) (by norm_num) (hnz (by norm_num)) 443489 g443489 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 443489 g443489 14783 g14783 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13877) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13877) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1332193 : 1332193 ∈ P := S2 1332193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1332193 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g21487 : 21487 ∈ P := S1 21487 (by norm_num) (by norm_num) (hnz (by norm_num)) 1332193 g1332193 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g267544618933 : 267544618933 ∈ P := S2 267544618933 pr_267544618933 (by norm_num) (hnz (by norm_num)) (R 267544618933 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 267544618933 g267544618933 21487 g21487 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13879) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13879) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4552313 : 4552313 ∈ P := S2 4552313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4552313 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g58363 : 58363 ∈ P := S1 58363 (by norm_num) (by norm_num) (hnz (by norm_num)) 4552313 g4552313 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g14591 : 14591 ∈ P := S1 14591 (by norm_num) (by norm_num) (hnz (by norm_num)) 58363 g58363 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4552313 g4552313 14591 g14591 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13883 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13883) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13883) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7441289 : 7441289 ∈ P := S2 7441289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7441289 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7441289 g7441289 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13901 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13901) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13901) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32580474558004613 : 32580474558004613 ∈ P := S2 32580474558004613 pr_32580474558004613 (by norm_num) (hnz (by norm_num)) (R 32580474558004613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1612517 : 1612517 ∈ P := S2 1612517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1612517 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1612517 g1612517 32580474558004613 g32580474558004613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13913 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13913) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13913) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g21278893586729 : 21278893586729 ∈ P := S2 21278893586729 pr_21278893586729 (by norm_num) (hnz (by norm_num)) (R 21278893586729 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g29326433573 : 29326433573 ∈ P := S2 29326433573 pr_29326433573 (by norm_num) (hnz (by norm_num)) (R 29326433573 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29326433573 g29326433573 21278893586729 g21278893586729 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13921 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13921) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13921) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17540461 : 17540461 ∈ P := S2 17540461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17540461 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 17540461 g17540461 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13931 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13931) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13931) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g167173 : 167173 ∈ P := S2 167173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167173 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11941 : 11941 ∈ P := S1 11941 (by norm_num) (by norm_num) (hnz (by norm_num)) 167173 g167173 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167173 g167173 11941 g11941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13933 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13933) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13933) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15772157 : 15772157 ∈ P := S2 15772157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15772157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 15772157 g15772157 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13963 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13963) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13963) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g558521 : 558521 ∈ P := S2 558521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 558521 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 558521 g558521 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13967 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13967) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13967) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g101082084137 : 101082084137 ∈ P := S2 101082084137 pr_101082084137 (by norm_num) (hnz (by norm_num)) (R 101082084137 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 101082084137 g101082084137 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13997 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13997) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13997) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g111977 : 111977 ∈ P := S2 111977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 111977 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 111977 g111977 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q13999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 13999) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 13999) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g55997 : 55997 ∈ P := S2 55997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55997 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 55997 g55997 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14009 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14009) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14009) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26729173 : 26729173 ∈ P := S2 26729173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26729173 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g581069 : 581069 ∈ P := S1 581069 (by norm_num) (by norm_num) (hnz (by norm_num)) 26729173 g26729173 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 26729173 g26729173 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 581069 g581069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14011) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14011) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g64394557 : 64394557 ∈ P := S2 64394557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64394557 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 64394557 g64394557 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g1042679565041 : 1042679565041 ∈ P := S2 1042679565041 pr_1042679565041 (by norm_num) (hnz (by norm_num)) (R 1042679565041 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1042679565041 g1042679565041 29 g29 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14033 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14033) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14033) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3620461893861890787097 : 3620461893861890787097 ∈ P := S2 3620461893861890787097 pr_3620461893861890787097 (by norm_num) (hnz (by norm_num)) (R 3620461893861890787097 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 3620461893861890787097 g3620461893861890787097 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14051 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14051) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14051) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6013829 : 6013829 ∈ P := S2 6013829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6013829 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g200461 : 200461 ∈ P := S1 200461 (by norm_num) (by norm_num) (hnz (by norm_num)) 6013829 g6013829 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 200461 g200461 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6013829 g6013829 113 g113 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14057 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14057) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14057) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5211476098793 : 5211476098793 ∈ P := S2 5211476098793 pr_5211476098793 (by norm_num) (hnz (by norm_num)) (R 5211476098793 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5211476098793 g5211476098793 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14071 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14071) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14071) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5466892255056293 : 5466892255056293 ∈ P := S2 5466892255056293 pr_5466892255056293 (by norm_num) (hnz (by norm_num)) (R 5466892255056293 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 5466892255056293 g5466892255056293 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5466892255056293 g5466892255056293 59 g59 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14081 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14081) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14081) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g22090723393 : 22090723393 ∈ P := S2 22090723393 pr_22090723393 (by norm_num) (hnz (by norm_num)) (R 22090723393 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g281 : 281 ∈ P := S1 281 (by norm_num) (by norm_num) (hnz (by norm_num)) 22090723393 g22090723393 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g314019367169 : 314019367169 ∈ P := S2 314019367169 pr_314019367169 (by norm_num) (hnz (by norm_num)) (R 314019367169 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 314019367169 g314019367169 281 g281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14083 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14083) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14083) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16617941 : 16617941 ∈ P := S2 16617941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16617941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16617941 g16617941 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14107 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14107) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14107) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g251612453 : 251612453 ∈ P := S2 251612453 pr_251612453 (by norm_num) (hnz (by norm_num)) (R 251612453 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g41935409 : 41935409 ∈ P := S1 41935409 (by norm_num) (by norm_num) (hnz (by norm_num)) 251612453 g251612453 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41935409 g41935409 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14143 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14143) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14143) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35069774809 : 35069774809 ∈ P := S2 35069774809 pr_35069774809 (by norm_num) (hnz (by norm_num)) (R 35069774809 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 35069774809 g35069774809 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14149 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14149) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14149) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1245113 : 1245113 ∈ P := S2 1245113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1245113 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1245113 g1245113 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14153 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14153) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14153) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g275304157 : 275304157 ∈ P := S2 275304157 pr_275304157 (by norm_num) (hnz (by norm_num)) (R 275304157 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 275304157 g275304157 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14159 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14159) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14159) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2548621 : 2548621 ∈ P := S2 2548621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2548621 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1427 : 1427 ∈ P := S1 1427 (by norm_num) (by norm_num) (hnz (by norm_num)) 2548621 g2548621 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 2548621 g2548621 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47 g47 1427 g1427 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14173 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14173) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14173) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g542769209 : 542769209 ∈ P := S2 542769209 pr_542769209 (by norm_num) (hnz (by norm_num)) (R 542769209 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 542769209 g542769209 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14177 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14177) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14177) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g113417 : 113417 ∈ P := S2 113417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 113417 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 113417 g113417 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14197 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14197) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14197) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g227153 : 227153 ∈ P := S2 227153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227153 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 227153 g227153 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14207 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14207) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14207) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g74268570029 : 74268570029 ∈ P := S2 74268570029 pr_74268570029 (by norm_num) (hnz (by norm_num)) (R 74268570029 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g19493063 : 19493063 ∈ P := S1 19493063 (by norm_num) (by norm_num) (hnz (by norm_num)) 74268570029 g74268570029 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19493063 g19493063 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14243 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14243) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14243) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g30423049 : 30423049 ∈ P := S2 30423049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30423049 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g86923 : 86923 ∈ P := S1 86923 (by norm_num) (by norm_num) (hnz (by norm_num)) 30423049 g30423049 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g701 : 701 ∈ P := S1 701 (by norm_num) (by norm_num) (hnz (by norm_num)) 86923 g86923 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 701 g701 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14249 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14249) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14249) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g321137158705004717 : 321137158705004717 ∈ P := S2 321137158705004717 pr_321137158705004717 (by norm_num) (hnz (by norm_num)) (R 321137158705004717 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 321137158705004717 g321137158705004717 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14251 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14251) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14251) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g19381361 : 19381361 ∈ P := S2 19381361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19381361 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 19381361 g19381361 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14293 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14293) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14293) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g28871861 : 28871861 ∈ P := S2 28871861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28871861 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g57173 : 57173 ∈ P := S2 57173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57173 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 57173 g57173 28871861 g28871861 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14303 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14303) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14303) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3966450749 : 3966450749 ∈ P := S2 3966450749 pr_3966450749 (by norm_num) (hnz (by norm_num)) (R 3966450749 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3966450749 g3966450749 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14321 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14321) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14321) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g427279755771461 : 427279755771461 ∈ P := S2 427279755771461 pr_427279755771461 (by norm_num) (hnz (by norm_num)) (R 427279755771461 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 427279755771461 g427279755771461 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 427279755771461 g427279755771461 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14323 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14323) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14323) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g518263433 : 518263433 ∈ P := S2 518263433 pr_518263433 (by norm_num) (hnz (by norm_num)) (R 518263433 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 518263433 g518263433 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14327 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14327) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14327) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g515773 : 515773 ∈ P := S2 515773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 515773 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 515773 g515773 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14341 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14341) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14341) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1639692577 : 1639692577 ∈ P := S2 1639692577 pr_1639692577 (by norm_num) (hnz (by norm_num)) (R 1639692577 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g79589 : 79589 ∈ P := S1 79589 (by norm_num) (by norm_num) (hnz (by norm_num)) 1639692577 g1639692577 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g10301 : 10301 ∈ P := S1 10301 (by norm_num) (by norm_num) (hnz (by norm_num)) 1639692577 g1639692577 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10301 g10301 79589 g79589 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14347 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14347) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14347) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1549477 : 1549477 ∈ P := S2 1549477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1549477 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1549477 g1549477 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14369 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14369) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14369) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2591190509 : 2591190509 ∈ P := S2 2591190509 pr_2591190509 (by norm_num) (hnz (by norm_num)) (R 2591190509 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3908369 : 3908369 ∈ P := S2 3908369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3908369 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3908369 g3908369 2591190509 g2591190509 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14407 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14407) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14407) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g384847615940024849 : 384847615940024849 ∈ P := S2 384847615940024849 pr_384847615940024849 (by norm_num) (hnz (by norm_num)) (R 384847615940024849 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 384847615940024849 g384847615940024849 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 384847615940024849 g384847615940024849 599 g599 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14411 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14411) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14411) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g691729 : 691729 ∈ P := S2 691729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 691729 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 691729 g691729 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14423) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14423) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g807208579481 : 807208579481 ∈ P := S2 807208579481 pr_807208579481 (by norm_num) (hnz (by norm_num)) (R 807208579481 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 807208579481 g807208579481 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 807208579481 g807208579481 151 g151 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14431 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14431) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14431) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35622798642989 : 35622798642989 ∈ P := S2 35622798642989 pr_35622798642989 (by norm_num) (hnz (by norm_num)) (R 35622798642989 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 35622798642989 g35622798642989 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14437 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14437) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14437) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13397537 : 13397537 ∈ P := S2 13397537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13397537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g6410029 : 6410029 ∈ P := S2 6410029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6410029 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6410029 g6410029 13397537 g13397537 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14447 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14447) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14447) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52568812346381 : 52568812346381 ∈ P := S2 52568812346381 pr_52568812346381 (by norm_num) (hnz (by norm_num)) (R 52568812346381 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52568812346381 g52568812346381 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14449 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14449) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14449) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1095866661629 : 1095866661629 ∈ P := S2 1095866661629 pr_1095866661629 (by norm_num) (hnz (by norm_num)) (R 1095866661629 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3541 : 3541 ∈ P := S1 3541 (by norm_num) (by norm_num) (hnz (by norm_num)) 1095866661629 g1095866661629 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1095866661629 g1095866661629 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3541 g3541 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14479 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14479) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14479) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g57917 : 57917 ∈ P := S2 57917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57917 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 57917 g57917 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14489 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14489) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14489) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g48561969917 : 48561969917 ∈ P := S2 48561969917 pr_48561969917 (by norm_num) (hnz (by norm_num)) (R 48561969917 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g8100626033 : 8100626033 ∈ P := S2 8100626033 pr_8100626033 (by norm_num) (hnz (by norm_num)) (R 8100626033 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8100626033 g8100626033 48561969917 g48561969917 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14503 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14503) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14503) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g58013 : 58013 ∈ P := S2 58013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58013 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58013 g58013 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14519 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14519) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14519) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g348457 : 348457 ∈ P := S2 348457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 348457 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 348457 g348457 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 348457 g348457 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 47 g47 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14533 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14533) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14533) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6975841 : 6975841 ∈ P := S2 6975841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6975841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3487921 : 3487921 ∈ P := S1 3487921 (by norm_num) (by norm_num) (hnz (by norm_num)) 6975841 g6975841 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g1433 : 1433 ∈ P := S1 1433 (by norm_num) (by norm_num) (hnz (by norm_num)) 3487921 g3487921 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g1217 : 1217 ∈ P := S1 1217 (by norm_num) (by norm_num) (hnz (by norm_num)) 3487921 g3487921 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1217 g1217 1433 g1433 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14543 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14543) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14543) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g397663793 : 397663793 ∈ P := S2 397663793 pr_397663793 (by norm_num) (hnz (by norm_num)) (R 397663793 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 397663793 g397663793 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14549 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14549) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14549) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g992080637526221 : 992080637526221 ∈ P := S2 992080637526221 pr_992080637526221 (by norm_num) (hnz (by norm_num)) (R 992080637526221 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 992080637526221 g992080637526221 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14551 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14551) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14551) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g22699561 : 22699561 ∈ P := S2 22699561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22699561 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1567 : 1567 ∈ P := S1 1567 (by norm_num) (by norm_num) (hnz (by norm_num)) 22699561 g22699561 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1567 g1567 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14557 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14557) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14557) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g58229 : 58229 ∈ P := S2 58229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58229 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58229 g58229 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14561 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14561) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14561) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13473176813 : 13473176813 ∈ P := S2 13473176813 pr_13473176813 (by norm_num) (hnz (by norm_num)) (R 13473176813 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13473176813 g13473176813 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14591 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14591) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14591) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5369489 : 5369489 ∈ P := S2 5369489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5369489 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5369489 g5369489 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14593 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14593) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14593) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27576041869 : 27576041869 ∈ P := S2 27576041869 pr_27576041869 (by norm_num) (hnz (by norm_num)) (R 27576041869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 27576041869 g27576041869 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14621 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14621) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14621) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16838361908129 : 16838361908129 ∈ P := S2 16838361908129 pr_16838361908129 (by norm_num) (hnz (by norm_num)) (R 16838361908129 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g116969 : 116969 ∈ P := S2 116969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 116969 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 116969 g116969 16838361908129 g16838361908129 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14627 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14627) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14627) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g117017 : 117017 ∈ P := S2 117017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 117017 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 117017 g117017 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14629 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14629) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14629) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g649235021 : 649235021 ∈ P := S2 649235021 pr_649235021 (by norm_num) (hnz (by norm_num)) (R 649235021 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g6729341 : 6729341 ∈ P := S2 6729341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6729341 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6729341 g6729341 649235021 g649235021 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14633 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14633) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14633) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g28308709141 : 28308709141 ∈ P := S2 28308709141 pr_28308709141 (by norm_num) (hnz (by norm_num)) (R 28308709141 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28308709141 g28308709141 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14639 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14639) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14639) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52831272661 : 52831272661 ∈ P := S2 52831272661 pr_52831272661 (by norm_num) (hnz (by norm_num)) (R 52831272661 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 52831272661 g52831272661 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14653 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14653) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14653) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2987859698048776273 : 2987859698048776273 ∈ P := S2 2987859698048776273 pr_2987859698048776273 (by norm_num) (hnz (by norm_num)) (R 2987859698048776273 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2987859698048776273 g2987859698048776273 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g58613 : 58613 ∈ P := S2 58613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58613 g58613 59 g59 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14683 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14683) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14683) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g58733 : 58733 ∈ P := S2 58733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58733 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58733 g58733 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14699 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14699) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14699) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g45933890578333136801 : 45933890578333136801 ∈ P := S2 45933890578333136801 pr_45933890578333136801 (by norm_num) (hnz (by norm_num)) (R 45933890578333136801 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45933890578333136801 g45933890578333136801 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14713 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14713) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14713) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g56691484229 : 56691484229 ∈ P := S2 56691484229 pr_56691484229 (by norm_num) (hnz (by norm_num)) (R 56691484229 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 56691484229 g56691484229 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14717 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14717) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14717) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7005293 : 7005293 ∈ P := S2 7005293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7005293 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7005293 g7005293 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14723 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14723) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14723) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g720249161 : 720249161 ∈ P := S2 720249161 pr_720249161 (by norm_num) (hnz (by norm_num)) (R 720249161 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 720249161 g720249161 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 720249161 g720249161 29 g29 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14731 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14731) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14731) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8462503592461189 : 8462503592461189 ∈ P := S2 8462503592461189 pr_8462503592461189 (by norm_num) (hnz (by norm_num)) (R 8462503592461189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g33159167 : 33159167 ∈ P := S1 33159167 (by norm_num) (by norm_num) (hnz (by norm_num)) 8462503592461189 g8462503592461189 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33159167 g33159167 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14737 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14737) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14737) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2650537873 : 2650537873 ∈ P := S2 2650537873 pr_2650537873 (by norm_num) (hnz (by norm_num)) (R 2650537873 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 2650537873 g2650537873 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g123635499489769 : 123635499489769 ∈ P := S2 123635499489769 pr_123635499489769 (by norm_num) (hnz (by norm_num)) (R 123635499489769 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 123635499489769 g123635499489769 73 g73 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14741 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14741) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14741) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3537841 : 3537841 ∈ P := S2 3537841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3537841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g22973 : 22973 ∈ P := S1 22973 (by norm_num) (by norm_num) (hnz (by norm_num)) 3537841 g3537841 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3537841 g3537841 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 22973 g22973 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14753 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14753) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14753) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g21837154553 : 21837154553 ∈ P := S2 21837154553 pr_21837154553 (by norm_num) (hnz (by norm_num)) (R 21837154553 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21837154553 g21837154553 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14759 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14759) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14759) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39258941 : 39258941 ∈ P := S2 39258941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39258941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g472289 : 472289 ∈ P := S2 472289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 472289 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 472289 g472289 39258941 g39258941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14767 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14767) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14767) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1762105802522800541 : 1762105802522800541 ∈ P := S2 1762105802522800541 pr_1762105802522800541 (by norm_num) (hnz (by norm_num)) (R 1762105802522800541 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g59069 : 59069 ∈ P := S2 59069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59069 g59069 1762105802522800541 g1762105802522800541 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14771 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14771) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14771) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g69135070318448597 : 69135070318448597 ∈ P := S2 69135070318448597 pr_69135070318448597 (by norm_num) (hnz (by norm_num)) (R 69135070318448597 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 69135070318448597 g69135070318448597 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14783 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14783) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14783) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g519609630313480328813 : 519609630313480328813 ∈ P := S2 519609630313480328813 pr_519609630313480328813 (by norm_num) (hnz (by norm_num)) (R 519609630313480328813 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g8832994831799 : 8832994831799 ∈ P := S1 8832994831799 pr_8832994831799 (by norm_num) (hnz (by norm_num)) 519609630313480328813 g519609630313480328813 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8832994831799 g8832994831799 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14797 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14797) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14797) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5499216269 : 5499216269 ∈ P := S2 5499216269 pr_5499216269 (by norm_num) (hnz (by norm_num)) (R 5499216269 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5499216269 g5499216269 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14813 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14813) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14813) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8800284797 : 8800284797 ∈ P := S2 8800284797 pr_8800284797 (by norm_num) (hnz (by norm_num)) (R 8800284797 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8800284797 g8800284797 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14821) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14821) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4965928824869 : 4965928824869 ∈ P := S2 4965928824869 pr_4965928824869 (by norm_num) (hnz (by norm_num)) (R 4965928824869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4965928824869 g4965928824869 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14827 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14827) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14827) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g195775709 : 195775709 ∈ P := S2 195775709 pr_195775709 (by norm_num) (hnz (by norm_num)) (R 195775709 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g237233 : 237233 ∈ P := S2 237233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 237233 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 237233 g237233 195775709 g195775709 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14843 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14843) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14843) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g178117 : 178117 ∈ P := S2 178117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 178117 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 178117 g178117 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 178117 g178117 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 83 g83 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14851 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14851) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14851) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1069273 : 1069273 ∈ P := S2 1069273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1069273 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S4 534637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 534637 (Nat.dvd_of_mod_eq_zero (by decide +kernel))) 1069273 g1069273 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14867) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14867) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g106863997 : 106863997 ∈ P := S2 106863997 pr_106863997 (by norm_num) (hnz (by norm_num)) (R 106863997 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g53431999 : 53431999 ∈ P := S1 53431999 (by norm_num) (by norm_num) (hnz (by norm_num)) 106863997 g106863997 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g6679 : 6679 ∈ P := S1 6679 (by norm_num) (by norm_num) (hnz (by norm_num)) 53431999 g53431999 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g53431999 (by simp) (show 5 ^ 3 ∣ 53431999 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g6679 (by simp) (show 5 ^ 1 ∣ 6679 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b2.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14869 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14869) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14869) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11989420468244190689 : 11989420468244190689 ∈ P := S2 11989420468244190689 pr_11989420468244190689 (by norm_num) (hnz (by norm_num)) (R 11989420468244190689 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g392957933 : 392957933 ∈ P := S2 392957933 pr_392957933 (by norm_num) (hnz (by norm_num)) (R 392957933 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 392957933 g392957933 11989420468244190689 g11989420468244190689 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14879) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14879) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4263726241 : 4263726241 ∈ P := S2 4263726241 pr_4263726241 (by norm_num) (hnz (by norm_num)) (R 4263726241 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4263726241 g4263726241 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14887 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14887) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14887) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g99385613 : 99385613 ∈ P := S2 99385613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 99385613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 99385613 g99385613 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14891 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14891) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14891) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g119129 : 119129 ∈ P := S2 119129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 119129 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 119129 g119129 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14897 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14897) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14897) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37361677 : 37361677 ∈ P := S2 37361677 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37361677 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 37361677 g37361677 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g10726137941 : 10726137941 ∈ P := S2 10726137941 pr_10726137941 (by norm_num) (hnz (by norm_num)) (R 10726137941 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10726137941 g10726137941 569 g569 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14923 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14923) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14923) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2566757 : 2566757 ∈ P := S2 2566757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2566757 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g59693 : 59693 ∈ P := S2 59693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59693 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59693 g59693 2566757 g2566757 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14929 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14929) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14929) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g955457 : 955457 ∈ P := S2 955457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 955457 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 955457 g955457 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14939 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14939) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14939) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g119513 : 119513 ∈ P := S2 119513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 119513 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g19919 : 19919 ∈ P := S1 19919 (by norm_num) (by norm_num) (hnz (by norm_num)) 119513 g119513 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 119513 g119513 19919 g19919 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14947 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14947) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14947) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15297167494373 : 15297167494373 ∈ P := S2 15297167494373 pr_15297167494373 (by norm_num) (hnz (by norm_num)) (R 15297167494373 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 15297167494373 g15297167494373 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14951) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14951) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g478433 : 478433 ∈ P := S2 478433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 478433 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 478433 g478433 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14957 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14957) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14957) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g617544617 : 617544617 ∈ P := S2 617544617 pr_617544617 (by norm_num) (hnz (by norm_num)) (R 617544617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g226269497 : 226269497 ∈ P := S2 226269497 pr_226269497 (by norm_num) (hnz (by norm_num)) (R 226269497 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 226269497 g226269497 617544617 g617544617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14969 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14969) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14969) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54043059709 : 54043059709 ∈ P := S2 54043059709 pr_54043059709 (by norm_num) (hnz (by norm_num)) (R 54043059709 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 54043059709 g54043059709 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q14983 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 14983) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 14983) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g141019997 : 141019997 ∈ P := S2 141019997 pr_141019997 (by norm_num) (hnz (by norm_num)) (R 141019997 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g599321 : 599321 ∈ P := S2 599321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 599321 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 599321 g599321 141019997 g141019997 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13001, 13007, 13009, 13037, 13063, 13093, 13099, 13103, 13121, 13147, 13151, 13159] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q13001 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13007 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13009 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13037 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13063 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13093 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13099 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13103 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13121 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13147 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13151 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13159 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13249, 13267, 13291, 13297] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q13163 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13171 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13177 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13183 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13187 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13217 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13219 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13229 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13249 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13267 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13291 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13297 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13309, 13313, 13327, 13331, 13337, 13367, 13381, 13397, 13399, 13411, 13417, 13421] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q13309 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13313 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13327 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13331 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13337 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13367 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13381 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13397 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13399 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13411 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13417 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13421 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13441, 13451, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q13441 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13451 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13457 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13463 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13477 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13487 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13499 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13513 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13523 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13537 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13553 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13567 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13577, 13597, 13613, 13627, 13649, 13679, 13681, 13691, 13693, 13697, 13709, 13711] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q13577 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13597 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13613 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13627 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13649 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13679 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13681 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13691 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13693 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13697 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13709 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13711 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13721, 13729, 13751, 13757, 13759, 13781, 13789, 13799, 13807, 13829, 13831, 13841] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q13721 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13729 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13751 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13757 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13759 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13781 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13789 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13799 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13807 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13829 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13831 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13841 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13859, 13877, 13879, 13883, 13901, 13913, 13921, 13931, 13933, 13963, 13967, 13997] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q13859 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13877 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13879 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13883 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13901 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13913 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13921 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13931 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13933 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13963 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13967 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q13997 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13999, 14009, 14011, 14033, 14051, 14057, 14071, 14081, 14083, 14107, 14143, 14149] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q13999 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14009 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14011 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14033 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14051 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14057 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14071 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14081 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14083 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14107 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14143 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14149 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([14153, 14159, 14173, 14177, 14197, 14207, 14243, 14249, 14251, 14293, 14303, 14321] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q14153 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14159 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14173 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14177 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14197 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14207 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14243 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14249 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14251 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14293 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14303 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14321 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([14323, 14327, 14341, 14347, 14369, 14407, 14411, 14423, 14431, 14437, 14447, 14449] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q14323 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14327 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14341 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14347 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14369 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14407 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14411 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14423 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14431 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14437 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14447 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14449 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([14479, 14489, 14503, 14519, 14533, 14543, 14549, 14551, 14557, 14561, 14591, 14593] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q14479 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14489 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14503 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14519 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14533 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14543 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14549 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14551 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14557 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14561 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14591 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14593 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([14621, 14627, 14629, 14633, 14639, 14653, 14683, 14699, 14713, 14717, 14723, 14731] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q14621 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14627 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14629 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14633 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14639 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14653 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14683 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14699 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14713 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14717 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14723 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14731 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([14737, 14741, 14753, 14759, 14767, 14771, 14783, 14797, 14813, 14821, 14827, 14843] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q14737 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14741 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14753 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14759 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14767 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14771 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14783 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14797 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14813 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14821 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14827 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14843 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_13 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q14851 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14867 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14869 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14879 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14887 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14891 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14897 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14923 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14929 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14939 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14947 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14951 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_14 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([14957, 14969, 14983] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact k_q14957 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14969 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q14983 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13001, 13007, 13009, 13037, 13063, 13093, 13099, 13103, 13121, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13249, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13597, 13613, 13627, 13649, 13679, 13681, 13691, 13693, 13697, 13709, 13711, 13721, 13729, 13751, 13757, 13759, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13877, 13879, 13883, 13901, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14033, 14051, 14057, 14071, 14081, 14083, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14243, 14249, 14251, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14407, 14411, 14423, 14431, 14437, 14447, 14449, 14479, 14489, 14503, 14519, 14533, 14543, 14549, 14551, 14557, 14561, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14753, 14759, 14767, 14771, 14783, 14797, 14813, 14821, 14827, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([13001, 13007, 13009, 13037, 13063, 13093, 13099, 13103, 13121, 13147, 13151, 13159] : List ℕ) ++ ([13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13249, 13267, 13291, 13297] : List ℕ) ++ ([13309, 13313, 13327, 13331, 13337, 13367, 13381, 13397, 13399, 13411, 13417, 13421] : List ℕ) ++ ([13441, 13451, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567] : List ℕ) ++ ([13577, 13597, 13613, 13627, 13649, 13679, 13681, 13691, 13693, 13697, 13709, 13711] : List ℕ) ++ ([13721, 13729, 13751, 13757, 13759, 13781, 13789, 13799, 13807, 13829, 13831, 13841] : List ℕ) ++ ([13859, 13877, 13879, 13883, 13901, 13913, 13921, 13931, 13933, 13963, 13967, 13997] : List ℕ) ++ ([13999, 14009, 14011, 14033, 14051, 14057, 14071, 14081, 14083, 14107, 14143, 14149] : List ℕ) ++ ([14153, 14159, 14173, 14177, 14197, 14207, 14243, 14249, 14251, 14293, 14303, 14321] : List ℕ) ++ ([14323, 14327, 14341, 14347, 14369, 14407, 14411, 14423, 14431, 14437, 14447, 14449] : List ℕ) ++ ([14479, 14489, 14503, 14519, 14533, 14543, 14549, 14551, 14557, 14561, 14591, 14593] : List ℕ) ++ ([14621, 14627, 14629, 14633, 14639, 14653, 14683, 14699, 14713, 14717, 14723, 14731] : List ℕ) ++ ([14737, 14741, 14753, 14759, 14767, 14771, 14783, 14797, 14813, 14821, 14827, 14843] : List ℕ) ++ ([14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951] : List ℕ) ++ ([14957, 14969, 14983] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with (((((((((((((c0 | c1) | c2) | c3) | c4) | c5) | c6) | c7) | c8) | c9) | c10) | c11) | c12) | c13) | c14
  · exact gbc_0 hP hzP E hpar q c0 hqa
  · exact gbc_1 hP hzP E hpar q c1 hqa
  · exact gbc_2 hP hzP E hpar q c2 hqa
  · exact gbc_3 hP hzP E hpar q c3 hqa
  · exact gbc_4 hP hzP E hpar q c4 hqa
  · exact gbc_5 hP hzP E hpar q c5 hqa
  · exact gbc_6 hP hzP E hpar q c6 hqa
  · exact gbc_7 hP hzP E hpar q c7 hqa
  · exact gbc_8 hP hzP E hpar q c8 hqa
  · exact gbc_9 hP hzP E hpar q c9 hqa
  · exact gbc_10 hP hzP E hpar q c10 hqa
  · exact gbc_11 hP hzP E hpar q c11 hqa
  · exact gbc_12 hP hzP E hpar q c12 hqa
  · exact gbc_13 hP hzP E hpar q c13 hqa
  · exact gbc_14 hP hzP E hpar q c14 hqa

theorem gb_cov {R K : List ℕ} {lo len F : ℕ}
    (h : (List.range' lo len).all (fun k => (List.range' 2 F).any (fun f => k % f == 0) || R.elem k ||
      K.elem k) = true) :
    ∀ q, q.Prime → F + 2 ≤ q → lo ≤ q → q < lo + len → q ∈ R ∨ q ∈ K := by
  intro q hq hF h1 h2
  have hk := List.all_eq_true.mp h q (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hk
  rcases hk with (⟨f, hf, hfz⟩ | h0) | h0
  · have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero hfz) with rfl | rfl <;> omega
  · exact Or.inl h0
  · exact Or.inr h0

theorem gb_v0 : (List.range' 13001 400).all (fun k => (List.range' 2 112).any (fun f => k % f == 0) ||
    ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ).elem k || ([13001, 13007, 13009, 13037, 13063, 13093, 13099, 13103, 13121, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13249, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13597, 13613, 13627, 13649, 13679, 13681, 13691, 13693, 13697, 13709, 13711, 13721, 13729, 13751, 13757, 13759, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13877, 13879, 13883, 13901, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14033, 14051, 14057, 14071, 14081, 14083, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14243, 14249, 14251, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14407, 14411, 14423, 14431, 14437, 14447, 14449, 14479, 14489, 14503, 14519, 14533, 14543, 14549, 14551, 14557, 14561, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14753, 14759, 14767, 14771, 14783, 14797, 14813, 14821, 14827, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v1 : (List.range' 13401 400).all (fun k => (List.range' 2 112).any (fun f => k % f == 0) ||
    ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ).elem k || ([13001, 13007, 13009, 13037, 13063, 13093, 13099, 13103, 13121, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13249, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13597, 13613, 13627, 13649, 13679, 13681, 13691, 13693, 13697, 13709, 13711, 13721, 13729, 13751, 13757, 13759, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13877, 13879, 13883, 13901, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14033, 14051, 14057, 14071, 14081, 14083, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14243, 14249, 14251, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14407, 14411, 14423, 14431, 14437, 14447, 14449, 14479, 14489, 14503, 14519, 14533, 14543, 14549, 14551, 14557, 14561, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14753, 14759, 14767, 14771, 14783, 14797, 14813, 14821, 14827, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v2 : (List.range' 13801 400).all (fun k => (List.range' 2 112).any (fun f => k % f == 0) ||
    ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ).elem k || ([13001, 13007, 13009, 13037, 13063, 13093, 13099, 13103, 13121, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13249, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13597, 13613, 13627, 13649, 13679, 13681, 13691, 13693, 13697, 13709, 13711, 13721, 13729, 13751, 13757, 13759, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13877, 13879, 13883, 13901, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14033, 14051, 14057, 14071, 14081, 14083, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14243, 14249, 14251, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14407, 14411, 14423, 14431, 14437, 14447, 14449, 14479, 14489, 14503, 14519, 14533, 14543, 14549, 14551, 14557, 14561, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14753, 14759, 14767, 14771, 14783, 14797, 14813, 14821, 14827, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v3 : (List.range' 14201 400).all (fun k => (List.range' 2 112).any (fun f => k % f == 0) ||
    ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ).elem k || ([13001, 13007, 13009, 13037, 13063, 13093, 13099, 13103, 13121, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13249, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13597, 13613, 13627, 13649, 13679, 13681, 13691, 13693, 13697, 13709, 13711, 13721, 13729, 13751, 13757, 13759, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13877, 13879, 13883, 13901, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14033, 14051, 14057, 14071, 14081, 14083, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14243, 14249, 14251, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14407, 14411, 14423, 14431, 14437, 14447, 14449, 14479, 14489, 14503, 14519, 14533, 14543, 14549, 14551, 14557, 14561, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14753, 14759, 14767, 14771, 14783, 14797, 14813, 14821, 14827, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v4 : (List.range' 14601 400).all (fun k => (List.range' 2 112).any (fun f => k % f == 0) ||
    ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ).elem k || ([13001, 13007, 13009, 13037, 13063, 13093, 13099, 13103, 13121, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13249, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13597, 13613, 13627, 13649, 13679, 13681, 13691, 13693, 13697, 13709, 13711, 13721, 13729, 13751, 13757, 13759, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13877, 13879, 13883, 13901, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14033, 14051, 14057, 14071, 14081, 14083, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14243, 14249, 14251, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14407, 14411, 14423, 14431, 14437, 14447, 14449, 14479, 14489, 14503, 14519, 14533, 14543, 14549, 14551, 14557, 14561, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14753, 14759, 14767, 14771, 14783, 14797, 14813, 14821, 14827, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983] : List ℕ).elem k) = true := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 hgt => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  have hcov : ∀ q, q.Prime → 13000 < q → q ≤ 15000 → q ∈ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ) ∨ q ∈ ([13001, 13007, 13009, 13037, 13063, 13093, 13099, 13103, 13121, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13249, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13597, 13613, 13627, 13649, 13679, 13681, 13691, 13693, 13697, 13709, 13711, 13721, 13729, 13751, 13757, 13759, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13877, 13879, 13883, 13901, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14033, 14051, 14057, 14071, 14081, 14083, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14243, 14249, 14251, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14407, 14411, 14423, 14431, 14437, 14447, 14449, 14479, 14489, 14503, 14519, 14533, 14543, 14549, 14551, 14557, 14561, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14753, 14759, 14767, 14771, 14783, 14797, 14813, 14821, 14827, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 13401
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 13801
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 14201
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    by_cases b3 : q < 14601
    · exact gb_cov gb_v3 q hq (by omega) (by omega) b3
    exact gb_cov gb_v4 q hq (by omega) (by omega) (by omega)
  have hK : ∀ q, q.Prime → 7 ≤ q → q ≤ 15000 → q ∉ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq h7 hY hR hqa
    by_cases hX : q ≤ 13000
    · exact hgt q hq h7 hX hqa
    · rcases hcov q hq (by omega) hY with hr | hk
      · exact hR hr
      · exact gb_killS hP hzP E hpar q hk hqa
  by_cases hy : ∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 15000 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 hK hy 
    omega
  · have := h2 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 (fun q hq h7 hY hd => hy ⟨q, hq, h7, hY, hd⟩) 
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1
