import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1 (3 is the only repeated odd prime of n, its exponent is 13, a = padicValNat 2 n is odd, the parent's conditions, and no prime 401..5200 divides a) by extending the prime sieve on a
-- from 5200 to 7000: of the 208 primes q in (5200, 7000], 151 are shown not to divide a.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 3^13) prod_P (p + 1) = 2^(a+1) 3^13 prod_P p.
--
-- PROVED BELOW, no hypothesis needed:
--   kill lemmas, one for each of the 151 primes q: the chain starts at a prime r of 2^q + 1 (q odd, a odd multiple of q),
--     taken from the known factorizations (factordb) and re-checked by divisibility in Lean (kernel arithmetic),
--     or at the forced primes of the kernel; odd primes other than the repeated one of p + 1 for a simple p are
--     simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (44), a prime with two
--     sources (107), or the 5-adic budget (0).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (gb_lucas_cert, from Mathlib lucas_primality).
--   gb_v<i>, gb_cov: kernel computations that every prime in (5200, 7000] is killed or in R (trial division by
--     2..83 rules out composite numbers).
--
-- R = the 57 primes in (5200, 7000] left open: 5237, 5261, 5297, 5323, 5431, 5437, 5443, 5449, 5471, 5477, 5521, 5557, 5693, 5741, 5749, 5783, 5807, 5869, 5897, 5953, 5981, 6043, 6091, 6121, 6133, 6143, 6197, 6211, 6221, 6229, 6277, 6301, 6323, 6353, 6359, 6367, 6379, 6389, 6473, 6491, 6529, 6551, 6599, 6673, 6679, 6701, 6763, 6779, 6781, 6791, 6823, 6827, 6841, 6907, 6971, 6983, 6997.
-- H1 (OPEN): the parent conditions with the sieve extended to 7000 (no prime 401..7000 outside R divides a), and some prime 401..7000 (necessarily in R) divides a.
-- H2 (OPEN): the parent conditions with the bound raised: no prime 401..7000 divides a.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- H1: a prime of R divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 → d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 7000 → q ∉ ([5237, 5261, 5297, 5323, 5431, 5437, 5443, 5449, 5471, 5477, 5521, 5557, 5693, 5741, 5749, 5783, 5807, 5869, 5897, 5953, 5981, 6043, 6091, 6121, 6133, 6143, 6197, 6211, 6221, 6229, 6277, 6301, 6323, 6353, 6359, 6367, 6379, 6389, 6473, 6491, 6529, 6551, 6599, 6673, 6679, 6701, 6763, 6779, 6781, 6791, 6823, 6827, 6841, 6907, 6971, 6983, 6997] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 7000 ∧ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the sieve bound raised to 7000.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 → d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 7000 → ¬ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

theorem gb_oddmul {m d : ℕ} (hm : m % 2 = 1) (hd1 : d % 2 = 1) (hd : d ∣ m) :
    m % (2 * d) = d := by
  obtain ⟨t, rfl⟩ := hd
  have ht : t % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [Nat.mul_mod, h0] at hm; simp at hm
    · exact h1
  obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
  rw [show d * (2 * s + 1) = 2 * d * s + d from by ring, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem gd {a b : ℕ} (h : b % a = 0) : a ∣ b := Nat.dvd_of_mod_eq_zero h

theorem gb_lucas_cert (p a : ℕ) (fs : List (ℕ × ℕ))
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
theorem gbp_27189589067 : Nat.Prime 27189589067 :=
  gb_lucas_cert 27189589067 5 [(2, 1), (523, 1), (4973, 1), (5227, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_463309659539 : Nat.Prime 463309659539 :=
  gb_lucas_cert 463309659539 6 [(2, 1), (11, 1), (5231, 1), (4025909, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_44463262499 : Nat.Prime 44463262499 :=
  gb_lucas_cert 44463262499 6 [(2, 1), (23, 1), (5233, 1), (184711, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1030090144788097574177 : Nat.Prime 1030090144788097574177 :=
  gb_lucas_cert 1030090144788097574177 3 [(2, 5), (53, 1), (1031, 1), (5273, 1), (144289, 1), (774283, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_220465451 : Nat.Prime 220465451 :=
  gb_lucas_cert 220465451 2 [(2, 1), (5, 2), (613, 1), (7193, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_278597845313 : Nat.Prime 278597845313 :=
  gb_lucas_cert 278597845313 3 [(2, 6), (61, 1), (5281, 1), (13513, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_67372934249612785291 : Nat.Prime 67372934249612785291 :=
  gb_lucas_cert 67372934249612785291 3 [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (5333, 1), (9349, 1), (11863, 1), (31907, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_76703156651507 : Nat.Prime 76703156651507 :=
  gb_lucas_cert 76703156651507 6 [(2, 1), (7, 1), (11, 1), (5347, 1), (93149887, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_471526078105454881 : Nat.Prime 471526078105454881 :=
  gb_lucas_cert 471526078105454881 7 [(2, 5), (3, 1), (5, 1), (1997, 1), (5351, 1), (5399, 1), (17027, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_35547478057219 : Nat.Prime 35547478057219 :=
  gb_lucas_cert 35547478057219 3 [(2, 1), (3, 1), (5399, 1), (31643, 1), (34679, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_13238562462019 : Nat.Prime 13238562462019 :=
  gb_lucas_cert 13238562462019 11 [(2, 1), (3, 1), (17, 1), (5407, 1), (24004037, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_11007367979 : Nat.Prime 11007367979 :=
  gb_lucas_cert 11007367979 6 [(2, 1), (17, 1), (5413, 1), (59809, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_242618973282953 : Nat.Prime 242618973282953 :=
  gb_lucas_cert 242618973282953 3 [(2, 3), (7, 1), (79, 1), (5417, 1), (10123969, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_487276481 : Nat.Prime 487276481 :=
  gb_lucas_cert 487276481 3 [(2, 6), (5, 1), (281, 1), (5419, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_886425341 : Nat.Prime 886425341 :=
  gb_lucas_cert 886425341 2 [(2, 2), (5, 1), (44321267, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_349684159920409 : Nat.Prime 349684159920409 :=
  gb_lucas_cert 349684159920409 7 [(2, 3), (3, 2), (5479, 1), (886425341, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_886425341 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_81893245883 : Nat.Prime 81893245883 :=
  gb_lucas_cert 81893245883 2 [(2, 1), (7, 1), (29947, 1), (195329, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4826045439643 : Nat.Prime 4826045439643 :=
  gb_lucas_cert 4826045439643 7 [(2, 1), (3, 1), (7, 2), (163, 1), (5483, 1), (18367, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_11767443565259 : Nat.Prime 11767443565259 :=
  gb_lucas_cert 11767443565259 6 [(2, 1), (31, 1), (5501, 1), (34502359, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_183040787 : Nat.Prime 183040787 :=
  gb_lucas_cert 183040787 5 [(2, 1), (5503, 1), (16631, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4001484540393409 : Nat.Prime 4001484540393409 :=
  gb_lucas_cert 4001484540393409 19 [(2, 6), (3, 1), (3607, 1), (5507, 1), (1049201, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_248405489 : Nat.Prime 248405489 :=
  gb_lucas_cert 248405489 3 [(2, 4), (53, 2), (5527, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_120804693221257 : Nat.Prime 120804693221257 :=
  gb_lucas_cert 120804693221257 7 [(2, 3), (3, 1), (11, 1), (211, 1), (25799, 1), (84061, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_705588320666351725153 : Nat.Prime 705588320666351725153 :=
  gb_lucas_cert 705588320666351725153 5 [(2, 5), (3, 1), (11, 1), (5531, 1), (120804693221257, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_120804693221257 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1575842137 : Nat.Prime 1575842137 :=
  gb_lucas_cert 1575842137 17 [(2, 3), (3, 1), (11, 1), (29, 1), (37, 1), (5563, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_60070535401 : Nat.Prime 60070535401 :=
  gb_lucas_cert 60070535401 11 [(2, 3), (3, 1), (5, 2), (5581, 1), (17939, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_105035153771 : Nat.Prime 105035153771 :=
  gb_lucas_cert 105035153771 6 [(2, 1), (5, 1), (359, 1), (5233, 1), (5591, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_30836137670257 : Nat.Prime 30836137670257 :=
  gb_lucas_cert 30836137670257 5 [(2, 4), (3, 1), (19, 1), (5623, 1), (6013081, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_15418068835129 : Nat.Prime 15418068835129 :=
  gb_lucas_cert 15418068835129 17 [(2, 3), (3, 1), (19, 1), (5623, 1), (6013081, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10319114654803 : Nat.Prime 10319114654803 :=
  gb_lucas_cert 10319114654803 3 [(2, 1), (3, 2), (463, 1), (5639, 1), (219577, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7852831241 : Nat.Prime 7852831241 :=
  gb_lucas_cert 7852831241 3 [(2, 3), (5, 1), (103, 1), (1069, 1), (1783, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4039217530411133522849491 : Nat.Prime 4039217530411133522849491 :=
  gb_lucas_cert 4039217530411133522849491 3 [(2, 1), (3, 2), (5, 1), (53, 1), (5641, 1), (19115977, 1), (7852831241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_7852831241 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_941285812041803843 : Nat.Prime 941285812041803843 :=
  gb_lucas_cert 941285812041803843 5 [(2, 1), (673, 1), (5653, 1), (18913, 1), (6540893, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_153507734499620353 : Nat.Prime 153507734499620353 :=
  gb_lucas_cert 153507734499620353 5 [(2, 9), (3, 1), (4651, 1), (5657, 1), (3798451, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4288225114351 : Nat.Prime 4288225114351 :=
  gb_lucas_cert 4288225114351 12 [(2, 1), (3, 2), (5, 2), (19, 1), (43, 2), (271253, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_777918341544186209 : Nat.Prime 777918341544186209 :=
  gb_lucas_cert 777918341544186209 3 [(2, 5), (5669, 1), (4288225114351, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_4288225114351 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_272293409 : Nat.Prime 272293409 :=
  gb_lucas_cert 272293409 3 [(2, 5), (19, 1), (79, 1), (5669, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9015130539191291 : Nat.Prime 9015130539191291 :=
  gb_lucas_cert 9015130539191291 6 [(2, 1), (5, 1), (281, 1), (5683, 1), (14869, 1), (37967, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3696040059643 : Nat.Prime 3696040059643 :=
  gb_lucas_cert 3696040059643 3 [(2, 1), (3, 2), (7, 1), (233, 1), (5683, 1), (22153, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2570990140427 : Nat.Prime 2570990140427 :=
  gb_lucas_cert 2570990140427 5 [(2, 1), (43, 1), (307, 1), (5689, 1), (17117, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_214249178369 : Nat.Prime 214249178369 :=
  gb_lucas_cert 214249178369 3 [(2, 8), (6883, 1), (121591, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_353336579 : Nat.Prime 353336579 :=
  gb_lucas_cert 353336579 6 [(2, 1), (7, 1), (19, 1), (233, 1), (5701, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_359381809 : Nat.Prime 359381809 :=
  gb_lucas_cert 359381809 7 [(2, 4), (3, 2), (19, 1), (23, 1), (5711, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5462509848857 : Nat.Prime 5462509848857 :=
  gb_lucas_cert 5462509848857 3 [(2, 3), (4219, 1), (5717, 1), (28309, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_15788609657 : Nat.Prime 15788609657 :=
  gb_lucas_cert 15788609657 3 [(2, 3), (5743, 1), (343649, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7234213251726626329 : Nat.Prime 7234213251726626329 :=
  gb_lucas_cert 7234213251726626329 7 [(2, 3), (3, 2), (1097, 1), (5791, 1), (34367, 1), (460211, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6059743864579 : Nat.Prime 6059743864579 :=
  gb_lucas_cert 6059743864579 11 [(2, 1), (3, 2), (2039, 1), (5813, 1), (28403, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_14192808769 : Nat.Prime 14192808769 :=
  gb_lucas_cert 14192808769 7 [(2, 6), (3, 3), (17, 1), (83, 1), (5821, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_202754411 : Nat.Prime 202754411 :=
  gb_lucas_cert 202754411 2 [(2, 1), (5, 1), (17, 1), (1192673, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2479438583 : Nat.Prime 2479438583 :=
  gb_lucas_cert 2479438583 5 [(2, 1), (67, 1), (83, 1), (222931, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5906022704707 : Nat.Prime 5906022704707 :=
  gb_lucas_cert 5906022704707 2 [(2, 1), (3, 1), (397, 1), (2479438583, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_2479438583 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_353022856732761433763 : Nat.Prime 353022856732761433763 :=
  gb_lucas_cert 353022856732761433763 5 [(2, 1), (23, 1), (223, 1), (5827, 1), (5906022704707, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_5906022704707 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_293860463708633369459 : Nat.Prime 293860463708633369459 :=
  gb_lucas_cert 293860463708633369459 6 [(2, 1), (47, 1), (61, 1), (3121, 1), (5843, 1), (9679, 1), (290351, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1010136255176069867 : Nat.Prime 1010136255176069867 :=
  gb_lucas_cert 1010136255176069867 5 [(2, 1), (13, 1), (19, 1), (79, 2), (953, 1), (5857, 1), (58699, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_29727695321 : Nat.Prime 29727695321 :=
  gb_lucas_cert 29727695321 3 [(2, 3), (5, 1), (17, 1), (5861, 1), (7459, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_127041433 : Nat.Prime 127041433 :=
  gb_lucas_cert 127041433 11 [(2, 3), (3, 1), (7, 1), (756199, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_711264937 : Nat.Prime 711264937 :=
  gb_lucas_cert 711264937 5 [(2, 3), (3, 1), (71, 2), (5879, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_56288212626883 : Nat.Prime 56288212626883 :=
  gb_lucas_cert 56288212626883 3 [(2, 1), (3, 1), (19, 1), (41, 1), (353, 1), (5801, 1), (5881, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1198554257686507961 : Nat.Prime 1198554257686507961 :=
  gb_lucas_cert 1198554257686507961 3 [(2, 3), (5, 1), (7, 2), (1583, 1), (5903, 1), (65440699, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_688042409 : Nat.Prime 688042409 :=
  gb_lucas_cert 688042409 3 [(2, 3), (229, 1), (375569, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_60860159665163539 : Nat.Prime 60860159665163539 :=
  gb_lucas_cert 60860159665163539 3 [(2, 1), (3, 1), (19, 1), (131, 1), (5923, 1), (688042409, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_688042409 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4224990827 : Nat.Prime 4224990827 :=
  gb_lucas_cert 4224990827 5 [(2, 1), (7, 1), (59, 1), (863, 1), (5927, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_352082569 : Nat.Prime 352082569 :=
  gb_lucas_cert 352082569 7 [(2, 3), (3, 1), (14670107, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_465914392148483175235983131 : Nat.Prime 465914392148483175235983131 :=
  gb_lucas_cert 465914392148483175235983131 6 [(2, 1), (5, 1), (5987, 1), (6073, 1), (99317, 1), (1229159, 1), (10496921, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_123840313 : Nat.Prime 123840313 :=
  gb_lucas_cert 123840313 5 [(2, 3), (3, 1), (859, 1), (6007, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_64343525803 : Nat.Prime 64343525803 :=
  gb_lucas_cert 64343525803 3 [(2, 1), (3, 1), (19, 1), (179, 1), (523, 1), (6029, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_17988427153373713 : Nat.Prime 17988427153373713 :=
  gb_lucas_cert 17988427153373713 15 [(2, 4), (3, 1), (7, 1), (631, 1), (6037, 1), (14054111, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_252271394587 : Nat.Prime 252271394587 :=
  gb_lucas_cert 252271394587 5 [(2, 1), (3, 2), (6047, 1), (2317691, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_63067848647 : Nat.Prime 63067848647 :=
  gb_lucas_cert 63067848647 5 [(2, 1), (11, 1), (233, 1), (757, 1), (16253, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_597258084617 : Nat.Prime 597258084617 :=
  gb_lucas_cert 597258084617 3 [(2, 3), (977, 1), (76414801, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_173529752936961649 : Nat.Prime 173529752936961649 :=
  gb_lucas_cert 173529752936961649 11 [(2, 4), (3, 1), (6053, 1), (597258084617, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_597258084617 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_485933032724257 : Nat.Prime 485933032724257 :=
  gb_lucas_cert 485933032724257 5 [(2, 5), (3, 3), (13, 1), (877, 1), (6073, 1), (8123, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_888263455463471 : Nat.Prime 888263455463471 :=
  gb_lucas_cert 888263455463471 29 [(2, 1), (5, 1), (16693, 1), (25793, 1), (206303, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10799507091524880419 : Nat.Prime 10799507091524880419 :=
  gb_lucas_cert 10799507091524880419 6 [(2, 1), (6079, 1), (888263455463471, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_888263455463471 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_174171416689504001 : Nat.Prime 174171416689504001 :=
  gb_lucas_cert 174171416689504001 3 [(2, 8), (5, 3), (13, 1), (23, 1), (83, 1), (181, 1), (199, 1), (6089, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_35580351113 : Nat.Prime 35580351113 :=
  gb_lucas_cert 35580351113 3 [(2, 3), (223, 1), (3253, 1), (6131, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4311907777 : Nat.Prime 4311907777 :=
  gb_lucas_cert 4311907777 29 [(2, 6), (3, 3), (11, 1), (37, 1), (6131, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3241513241 : Nat.Prime 3241513241 :=
  gb_lucas_cert 3241513241 12 [(2, 3), (5, 1), (7, 1), (19, 1), (609307, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9585079621343248561254227 : Nat.Prime 9585079621343248561254227 :=
  gb_lucas_cert 9585079621343248561254227 5 [(2, 1), (7, 1), (631, 1), (1021, 1), (6151, 1), (53299, 1), (3241513241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_3241513241 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_25389759827 : Nat.Prime 25389759827 :=
  gb_lucas_cert 25389759827 5 [(2, 1), (677, 1), (3023, 1), (6203, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1074508979 : Nat.Prime 1074508979 :=
  gb_lucas_cert 1074508979 6 [(2, 1), (103, 1), (839, 1), (6217, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_43191445651 : Nat.Prime 43191445651 :=
  gb_lucas_cert 43191445651 7 [(2, 1), (3, 1), (5, 2), (6247, 1), (46093, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_36534973393 : Nat.Prime 36534973393 :=
  gb_lucas_cert 36534973393 11 [(2, 4), (3, 2), (23, 1), (41, 1), (43, 1), (6257, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_429815179 : Nat.Prime 429815179 :=
  gb_lucas_cert 429815179 3 [(2, 1), (3, 2), (13, 1), (293, 1), (6269, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_458190313993 : Nat.Prime 458190313993 :=
  gb_lucas_cert 458190313993 5 [(2, 3), (3, 2), (41, 1), (53, 1), (467, 1), (6271, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_34476693934513 : Nat.Prime 34476693934513 :=
  gb_lucas_cert 34476693934513 7 [(2, 4), (3, 1), (337, 1), (563, 1), (601, 1), (6299, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_19550758547 : Nat.Prime 19550758547 :=
  gb_lucas_cert 19550758547 5 [(2, 1), (11, 1), (6311, 1), (140813, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4158261459047 : Nat.Prime 4158261459047 :=
  gb_lucas_cert 4158261459047 5 [(2, 1), (17, 1), (29, 1), (347, 1), (1019, 1), (11927, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4452100846789097209 : Nat.Prime 4452100846789097209 :=
  gb_lucas_cert 4452100846789097209 13 [(2, 3), (3, 1), (7, 1), (6373, 1), (4158261459047, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_4158261459047 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_26061789093371820584092147 : Nat.Prime 26061789093371820584092147 :=
  gb_lucas_cert 26061789093371820584092147 3 [(2, 1), (3, 1), (23, 1), (83, 1), (881, 1), (6421, 1), (10429, 1), (33503, 1), (1151177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_15689294757402449 : Nat.Prime 15689294757402449 :=
  gb_lucas_cert 15689294757402449 3 [(2, 4), (7, 1), (13, 1), (6469, 1), (15667, 1), (106321, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_30705941041 : Nat.Prime 30705941041 :=
  gb_lucas_cert 30705941041 7 [(2, 4), (3, 1), (5, 1), (19, 1), (1039, 1), (6481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_505560089 : Nat.Prime 505560089 :=
  gb_lucas_cert 505560089 3 [(2, 3), (11, 1), (881, 1), (6521, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_231951971 : Nat.Prime 231951971 :=
  gb_lucas_cert 231951971 6 [(2, 1), (5, 1), (3557, 1), (6521, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_15443807273731 : Nat.Prime 15443807273731 :=
  gb_lucas_cert 15443807273731 10 [(2, 1), (3, 4), (5, 1), (11, 1), (6547, 1), (264749, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2071809587 : Nat.Prime 2071809587 :=
  gb_lucas_cert 2071809587 6 [(2, 1), (7, 1), (11, 1), (2053, 1), (6553, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_172650799 : Nat.Prime 172650799 :=
  gb_lucas_cert 172650799 6 [(2, 1), (3, 3), (439, 1), (7283, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_470902896043 : Nat.Prime 470902896043 :=
  gb_lucas_cert 470902896043 2 [(2, 1), (3, 1), (29, 1), (311, 1), (1597, 1), (5449, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1417818440599578432246883619 : Nat.Prime 1417818440599578432246883619 :=
  gb_lucas_cert 1417818440599578432246883619 6 [(2, 1), (7, 1), (37, 1), (43, 1), (653, 1), (6563, 1), (31541, 1), (470902896043, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_470902896043 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_144483181 : Nat.Prime 144483181 :=
  gb_lucas_cert 144483181 2 [(2, 2), (3, 1), (5, 1), (41, 1), (58733, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1401256367171711579 : Nat.Prime 1401256367171711579 :=
  gb_lucas_cert 1401256367171711579 6 [(2, 1), (11, 1), (97, 1), (691, 1), (6577, 1), (144483181, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_144483181 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_550092911 : Nat.Prime 550092911 :=
  gb_lucas_cert 550092911 7 [(2, 1), (5, 1), (4111, 1), (13381, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6296262376428645540713 : Nat.Prime 6296262376428645540713 :=
  gb_lucas_cert 6296262376428645540713 3 [(2, 3), (13, 1), (6581, 1), (16723283, 1), (550092911, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_550092911 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_536070943313 : Nat.Prime 536070943313 :=
  gb_lucas_cert 536070943313 3 [(2, 4), (83, 1), (107, 1), (571, 1), (6607, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_8361107563 : Nat.Prime 8361107563 :=
  gb_lucas_cert 8361107563 7 [(2, 1), (3, 1), (6619, 1), (210533, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5554033980083 : Nat.Prime 5554033980083 :=
  gb_lucas_cert 5554033980083 5 [(2, 1), (7, 1), (6637, 1), (59773499, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_111898510169 : Nat.Prime 111898510169 :=
  gb_lucas_cert 111898510169 3 [(2, 3), (17, 1), (19, 1), (23, 1), (283, 1), (6653, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_35543147597 : Nat.Prime 35543147597 :=
  gb_lucas_cert 35543147597 2 [(2, 2), (11, 1), (17, 1), (47517577, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_16567727389389611 : Nat.Prime 16567727389389611 :=
  gb_lucas_cert 16567727389389611 7 [(2, 1), (5, 1), (7, 1), (6659, 1), (35543147597, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_35543147597 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_18329738458492001 : Nat.Prime 18329738458492001 :=
  gb_lucas_cert 18329738458492001 11 [(2, 5), (5, 3), (37, 1), (6689, 1), (18515411, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_215174671 : Nat.Prime 215174671 :=
  gb_lucas_cert 215174671 6 [(2, 1), (3, 1), (5, 1), (79, 1), (163, 1), (557, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_15453715901337137993819777 : Nat.Prime 15453715901337137993819777 :=
  gb_lucas_cert 15453715901337137993819777 3 [(2, 7), (113, 1), (6703, 1), (21319, 1), (34747, 1), (215174671, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_215174671 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_27793776841 : Nat.Prime 27793776841 :=
  gb_lucas_cert 27793776841 11 [(2, 3), (3, 1), (5, 1), (19, 1), (23, 1), (79, 1), (6709, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_198600203 : Nat.Prime 198600203 :=
  gb_lucas_cert 198600203 5 [(2, 1), (6719, 1), (14779, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_111175297 : Nat.Prime 111175297 :=
  gb_lucas_cert 111175297 5 [(2, 7), (3, 1), (43, 1), (6733, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6448009649 : Nat.Prime 6448009649 :=
  gb_lucas_cert 6448009649 3 [(2, 4), (41, 1), (1459, 1), (6737, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9447552463 : Nat.Prime 9447552463 :=
  gb_lucas_cert 9447552463 3 [(2, 1), (3, 1), (199, 1), (7912523, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1411898925385499 : Nat.Prime 1411898925385499 :=
  gb_lucas_cert 1411898925385499 6 [(2, 1), (11, 1), (6793, 1), (9447552463, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_9447552463 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_23314328923 : Nat.Prime 23314328923 :=
  gb_lucas_cert 23314328923 5 [(2, 1), (3, 1), (6829, 1), (569003, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7917253505471648594179375369 : Nat.Prime 7917253505471648594179375369 :=
  gb_lucas_cert 7917253505471648594179375369 13 [(2, 3), (3, 1), (7, 1), (17, 2), (4817, 1), (6833, 1), (38971, 1), (49741, 1), (2555779, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10730339567 : Nat.Prime 10730339567 :=
  gb_lucas_cert 10730339567 5 [(2, 1), (19, 1), (31, 2), (61, 1), (4817, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_345963466408141139 : Nat.Prime 345963466408141139 :=
  gb_lucas_cert 345963466408141139 6 [(2, 1), (2351, 1), (6857, 1), (10730339567, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_10730339567 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_90612691633 : Nat.Prime 90612691633 :=
  gb_lucas_cert 90612691633 10 [(2, 4), (3, 3), (173, 1), (1212437, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7744107061023338950921 : Nat.Prime 7744107061023338950921 :=
  gb_lucas_cert 7744107061023338950921 13 [(2, 3), (3, 2), (5, 1), (17, 1), (19, 1), (107, 1), (6869, 1), (90612691633, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_90612691633 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_89502705564211 : Nat.Prime 89502705564211 :=
  gb_lucas_cert 89502705564211 7 [(2, 1), (3, 2), (5, 1), (3833, 1), (6899, 1), (37607, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_157666099 : Nat.Prime 157666099 :=
  gb_lucas_cert 157666099 3 [(2, 1), (3, 1), (29, 1), (131, 1), (6917, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5534864603 : Nat.Prime 5534864603 :=
  gb_lucas_cert 5534864603 5 [(2, 1), (6949, 1), (398249, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4054313401 : Nat.Prime 4054313401 :=
  gb_lucas_cert 4054313401 7 [(2, 3), (3, 1), (5, 2), (971, 1), (6959, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2027156701 : Nat.Prime 2027156701 :=
  gb_lucas_cert 2027156701 2 [(2, 2), (3, 1), (5, 2), (971, 1), (6959, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_867140689 : Nat.Prime 867140689 :=
  gb_lucas_cert 867140689 11 [(2, 4), (3, 1), (2593, 1), (6967, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5209 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5209) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5209) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g9970027 : 9970027 ∈ P := S2 9970027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9970027 (gd (by decide +kernel)))
  have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 9970027 g9970027 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 929 g929 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5227 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5227) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5227) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27189589067 : 27189589067 ∈ P := S2 27189589067 gbp_27189589067 (by norm_num) (hnz (by norm_num)) (R 27189589067 (gd (by decide +kernel)))
  have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 27189589067 g27189589067 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5231 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5231) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5231) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g463309659539 : 463309659539 ∈ P := S2 463309659539 gbp_463309659539 (by norm_num) (hnz (by norm_num)) (R 463309659539 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 463309659539 g463309659539 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 463309659539 g463309659539 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5233 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5233) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5233) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g44463262499 : 44463262499 ∈ P := S2 44463262499 gbp_44463262499 (by norm_num) (hnz (by norm_num)) (R 44463262499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 44463262499 g44463262499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5273 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5273) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5273) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1030090144788097574177 : 1030090144788097574177 ∈ P := S2 1030090144788097574177 gbp_1030090144788097574177 (by norm_num) (hnz (by norm_num)) (R 1030090144788097574177 (gd (by decide +kernel)))
  have g220465451 : 220465451 ∈ P := S1 220465451 gbp_220465451 (by norm_num) (hnz (by norm_num)) 1030090144788097574177 g1030090144788097574177 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 220465451 g220465451 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5279 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5279) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5279) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1900441 : 1900441 ∈ P := S2 1900441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1900441 (gd (by decide +kernel)))
  have g950221 : 950221 ∈ P := S1 950221 (by norm_num) (by norm_num) (hnz (by norm_num)) 1900441 g1900441 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 950221 g950221 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 950221 g950221 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5281 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5281) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5281) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g278597845313 : 278597845313 ∈ P := S2 278597845313 gbp_278597845313 (by norm_num) (hnz (by norm_num)) (R 278597845313 (gd (by decide +kernel)))
  have g51893 : 51893 ∈ P := S1 51893 (by norm_num) (by norm_num) (hnz (by norm_num)) 278597845313 g278597845313 (gd (by decide +kernel))
  exact S6 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 51893 g51893 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5303 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5303) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5303) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g710603 : 710603 ∈ P := S2 710603 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 710603 (gd (by decide +kernel)))
  have g19739 : 19739 ∈ P := S1 19739 (by norm_num) (by norm_num) (hnz (by norm_num)) 710603 g710603 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19739 g19739 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5309 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5309) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5309) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1114891 : 1114891 ∈ P := S2 1114891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1114891 (gd (by decide +kernel)))
  have g1669 : 1669 ∈ P := S1 1669 (by norm_num) (by norm_num) (hnz (by norm_num)) 1114891 g1114891 (gd (by decide +kernel))
  have g42473 : 42473 ∈ P := S2 42473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42473 (gd (by decide +kernel)))
  have g7079 : 7079 ∈ P := S1 7079 (by norm_num) (by norm_num) (hnz (by norm_num)) 42473 g42473 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7079 g7079 1669 g1669 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5333 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5333) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5333) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67372934249612785291 : 67372934249612785291 ∈ P := S2 67372934249612785291 gbp_67372934249612785291 (by norm_num) (hnz (by norm_num)) (R 67372934249612785291 (gd (by decide +kernel)))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 67372934249612785291 g67372934249612785291 (gd (by decide +kernel))
  have g10667 : 10667 ∈ P := S2 10667 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10667 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10667 g10667 83 g83 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5347 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5347) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5347) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g76703156651507 : 76703156651507 ∈ P := S2 76703156651507 gbp_76703156651507 (by norm_num) (hnz (by norm_num)) (R 76703156651507 (gd (by decide +kernel)))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 76703156651507 g76703156651507 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5351 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5351) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5351) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g471526078105454881 : 471526078105454881 ∈ P := S2 471526078105454881 gbp_471526078105454881 (by norm_num) (hnz (by norm_num)) (R 471526078105454881 (gd (by decide +kernel)))
  exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 471526078105454881 g471526078105454881 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5381 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5381) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5381) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g43049 : 43049 ∈ P := S2 43049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 43049 g43049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5387 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5387) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5387) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g8048179 : 8048179 ∈ P := S2 8048179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8048179 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8048179 g8048179 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5393 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5393) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5393) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5738153 : 5738153 ∈ P := S2 5738153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5738153 (gd (by decide +kernel)))
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 5738153 g5738153 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5399 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5399) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5399) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35547478057219 : 35547478057219 ∈ P := S2 35547478057219 gbp_35547478057219 (by norm_num) (hnz (by norm_num)) (R 35547478057219 (gd (by decide +kernel)))
  have g6867529 : 6867529 ∈ P := S2 6867529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6867529 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6867529 g6867529 35547478057219 g35547478057219 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5407 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5407) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5407) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g648841 : 648841 ∈ P := S2 648841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 648841 (gd (by decide +kernel)))
  have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 648841 g648841 (gd (by decide +kernel))
  have g13238562462019 : 13238562462019 ∈ P := S2 13238562462019 gbp_13238562462019 (by norm_num) (hnz (by norm_num)) (R 13238562462019 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13238562462019 g13238562462019 439 g439 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5413 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5413) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5413) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11007367979 : 11007367979 ∈ P := S2 11007367979 gbp_11007367979 (by norm_num) (hnz (by norm_num)) (R 11007367979 (gd (by decide +kernel)))
  have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 11007367979 g11007367979 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11007367979 g11007367979 929 g929 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5417 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5417) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5417) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g242618973282953 : 242618973282953 ∈ P := S2 242618973282953 gbp_242618973282953 (by norm_num) (hnz (by norm_num)) (R 242618973282953 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 242618973282953 g242618973282953 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5419 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5419) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5419) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g487276481 : 487276481 ∈ P := S2 487276481 gbp_487276481 (by norm_num) (hnz (by norm_num)) (R 487276481 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 487276481 g487276481 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5441 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5441) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5441) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g7182121 : 7182121 ∈ P := S2 7182121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7182121 (gd (by decide +kernel)))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 7182121 g7182121 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5479 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5479) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5479) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g349684159920409 : 349684159920409 ∈ P := S2 349684159920409 gbp_349684159920409 (by norm_num) (hnz (by norm_num)) (R 349684159920409 (gd (by decide +kernel)))
  have g81893245883 : 81893245883 ∈ P := S1 81893245883 gbp_81893245883 (by norm_num) (hnz (by norm_num)) 349684159920409 g349684159920409 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 81893245883 g81893245883 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5483 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5483) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5483) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4826045439643 : 4826045439643 ∈ P := S2 4826045439643 gbp_4826045439643 (by norm_num) (hnz (by norm_num)) (R 4826045439643 (gd (by decide +kernel)))
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 4826045439643 g4826045439643 (gd (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4826045439643 g4826045439643 131 g131 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5501 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5501) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5501) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g11767443565259 : 11767443565259 ∈ P := S2 11767443565259 gbp_11767443565259 (by norm_num) (hnz (by norm_num)) (R 11767443565259 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11767443565259 g11767443565259 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5503 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5503) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5503) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g183040787 : 183040787 ∈ P := S2 183040787 gbp_183040787 (by norm_num) (hnz (by norm_num)) (R 183040787 (gd (by decide +kernel)))
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 183040787 g183040787 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5507 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5507) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5507) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g4001484540393409 : 4001484540393409 ∈ P := S2 4001484540393409 gbp_4001484540393409 (by norm_num) (hnz (by norm_num)) (R 4001484540393409 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4001484540393409 g4001484540393409 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5519 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5519) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5519) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g573977 : 573977 ∈ P := S2 573977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 573977 (gd (by decide +kernel)))
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 573977 g573977 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5527 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5527) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5527) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g248405489 : 248405489 ∈ P := S2 248405489 gbp_248405489 (by norm_num) (hnz (by norm_num)) (R 248405489 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 248405489 g248405489 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5531 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5531) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5531) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g705588320666351725153 : 705588320666351725153 ∈ P := S2 705588320666351725153 gbp_705588320666351725153 (by norm_num) (hnz (by norm_num)) (R 705588320666351725153 (gd (by decide +kernel)))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 705588320666351725153 g705588320666351725153 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5563 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5563) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5563) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1575842137 : 1575842137 ∈ P := S2 1575842137 gbp_1575842137 (by norm_num) (hnz (by norm_num)) (R 1575842137 (gd (by decide +kernel)))
  have g60609313 : 60609313 ∈ P := S1 60609313 (by norm_num) (by norm_num) (hnz (by norm_num)) 1575842137 g1575842137 (gd (by decide +kernel))
  have g30304657 : 30304657 ∈ P := S1 30304657 (by norm_num) (by norm_num) (hnz (by norm_num)) 60609313 g60609313 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 30304657 g30304657 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5569 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5569) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5569) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g133657 : 133657 ∈ P := S2 133657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133657 (gd (by decide +kernel)))
  have g9547 : 9547 ∈ P := S1 9547 (by norm_num) (by norm_num) (hnz (by norm_num)) 133657 g133657 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 133657 g133657 9547 g9547 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5573 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5573) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5573) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g46958099 : 46958099 ∈ P := S2 46958099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46958099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 46958099 g46958099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5581 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5581) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5581) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g60070535401 : 60070535401 ∈ P := S2 60070535401 gbp_60070535401 (by norm_num) (hnz (by norm_num)) (R 60070535401 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 60070535401 g60070535401 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5591 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5591) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5591) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g105035153771 : 105035153771 ∈ P := S2 105035153771 gbp_105035153771 (by norm_num) (hnz (by norm_num)) (R 105035153771 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 105035153771 g105035153771 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5623 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5623) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5623) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g30836137670257 : 30836137670257 ∈ P := S2 30836137670257 gbp_30836137670257 (by norm_num) (hnz (by norm_num)) (R 30836137670257 (gd (by decide +kernel)))
  have g15418068835129 : 15418068835129 ∈ P := S1 15418068835129 gbp_15418068835129 (by norm_num) (hnz (by norm_num)) 30836137670257 g30836137670257 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15418068835129 g15418068835129 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5639 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5639) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5639) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10319114654803 : 10319114654803 ∈ P := S2 10319114654803 gbp_10319114654803 (by norm_num) (hnz (by norm_num)) (R 10319114654803 (gd (by decide +kernel)))
  have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 10319114654803 g10319114654803 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 10319114654803 g10319114654803 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 223 g223 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5641 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5641) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5641) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4039217530411133522849491 : 4039217530411133522849491 ∈ P := S2 4039217530411133522849491 gbp_4039217530411133522849491 (by norm_num) (hnz (by norm_num)) (R 4039217530411133522849491 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 4039217530411133522849491 g4039217530411133522849491 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5647 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5647) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5647) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g90353 : 90353 ∈ P := S2 90353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90353 (gd (by decide +kernel)))
  exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 90353 g90353 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5651 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5651) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5651) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g23903731 : 23903731 ∈ P := S2 23903731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23903731 (gd (by decide +kernel)))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 23903731 g23903731 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5653 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5653) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5653) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g941285812041803843 : 941285812041803843 ∈ P := S2 941285812041803843 gbp_941285812041803843 (by norm_num) (hnz (by norm_num)) (R 941285812041803843 (gd (by decide +kernel)))
  have g37957 : 37957 ∈ P := S1 37957 (by norm_num) (by norm_num) (hnz (by norm_num)) 941285812041803843 g941285812041803843 (gd (by decide +kernel))
  have g18979 : 18979 ∈ P := S1 18979 (by norm_num) (by norm_num) (hnz (by norm_num)) 37957 g37957 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 18979 g18979 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5657 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5657) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5657) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g153507734499620353 : 153507734499620353 ∈ P := S2 153507734499620353 gbp_153507734499620353 (by norm_num) (hnz (by norm_num)) (R 153507734499620353 (gd (by decide +kernel)))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 153507734499620353 g153507734499620353 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 153507734499620353 g153507734499620353 41 g41 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5659 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5659) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5659) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3700987 : 3700987 ∈ P := S2 3700987 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3700987 (gd (by decide +kernel)))
  have g22567 : 22567 ∈ P := S1 22567 (by norm_num) (by norm_num) (hnz (by norm_num)) 3700987 g3700987 (gd (by decide +kernel))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3700987 g3700987 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 22567 g22567 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5669 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5669) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5669) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g777918341544186209 : 777918341544186209 ∈ P := S2 777918341544186209 gbp_777918341544186209 (by norm_num) (hnz (by norm_num)) (R 777918341544186209 (gd (by decide +kernel)))
  have g272293409 : 272293409 ∈ P := S2 272293409 gbp_272293409 (by norm_num) (hnz (by norm_num)) (R 272293409 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 272293409 g272293409 777918341544186209 g777918341544186209 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5683 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5683) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5683) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9015130539191291 : 9015130539191291 ∈ P := S2 9015130539191291 gbp_9015130539191291 (by norm_num) (hnz (by norm_num)) (R 9015130539191291 (gd (by decide +kernel)))
  have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 9015130539191291 g9015130539191291 (gd (by decide +kernel))
  have g3696040059643 : 3696040059643 ∈ P := S2 3696040059643 gbp_3696040059643 (by norm_num) (hnz (by norm_num)) (R 3696040059643 (gd (by decide +kernel)))
  have g261337 : 261337 ∈ P := S1 261337 (by norm_num) (by norm_num) (hnz (by norm_num)) 3696040059643 g3696040059643 (gd (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 261337 g261337 43 g43 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5689 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5689) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5689) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g2570990140427 : 2570990140427 ∈ P := S2 2570990140427 gbp_2570990140427 (by norm_num) (hnz (by norm_num)) (R 2570990140427 (gd (by decide +kernel)))
  have g214249178369 : 214249178369 ∈ P := S1 214249178369 gbp_214249178369 (by norm_num) (hnz (by norm_num)) 2570990140427 g2570990140427 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 214249178369 g214249178369 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5701 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5701) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5701) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g353336579 : 353336579 ∈ P := S2 353336579 gbp_353336579 (by norm_num) (hnz (by norm_num)) (R 353336579 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 353336579 g353336579 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 353336579 g353336579 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5711 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5711) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5711) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g359381809 : 359381809 ∈ P := S2 359381809 gbp_359381809 (by norm_num) (hnz (by norm_num)) (R 359381809 (gd (by decide +kernel)))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 359381809 g359381809 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5717 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5717) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5717) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5462509848857 : 5462509848857 ∈ P := S2 5462509848857 gbp_5462509848857 (by norm_num) (hnz (by norm_num)) (R 5462509848857 (gd (by decide +kernel)))
  have g41898767 : 41898767 ∈ P := S1 41898767 (by norm_num) (by norm_num) (hnz (by norm_num)) 5462509848857 g5462509848857 (gd (by decide +kernel))
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 41898767 g41898767 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5737 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5737) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5737) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1067083 : 1067083 ∈ P := S2 1067083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1067083 (gd (by decide +kernel)))
  have g9199 : 9199 ∈ P := S1 9199 (by norm_num) (by norm_num) (hnz (by norm_num)) 1067083 g1067083 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9199 g9199 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5743 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5743) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5743) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15788609657 : 15788609657 ∈ P := S2 15788609657 gbp_15788609657 (by norm_num) (hnz (by norm_num)) (R 15788609657 (gd (by decide +kernel)))
  have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 15788609657 g15788609657 (gd (by decide +kernel))
  have g57326627 : 57326627 ∈ P := S2 57326627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57326627 (gd (by decide +kernel)))
  have g4777219 : 4777219 ∈ P := S1 4777219 (by norm_num) (by norm_num) (hnz (by norm_num)) 57326627 g57326627 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4777219 g4777219 503 g503 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5779 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5779) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5779) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g404531 : 404531 ∈ P := S2 404531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404531 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 404531 g404531 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5791 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5791) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5791) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7234213251726626329 : 7234213251726626329 ∈ P := S2 7234213251726626329 gbp_7234213251726626329 (by norm_num) (hnz (by norm_num)) (R 7234213251726626329 (gd (by decide +kernel)))
  have g4621219 : 4621219 ∈ P := S2 4621219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4621219 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4621219 g4621219 7234213251726626329 g7234213251726626329 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5801 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5801) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5801) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g16115179 : 16115179 ∈ P := S2 16115179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16115179 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16115179 g16115179 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5813 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5813) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5813) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6059743864579 : 6059743864579 ∈ P := S2 6059743864579 gbp_6059743864579 (by norm_num) (hnz (by norm_num)) (R 6059743864579 (gd (by decide +kernel)))
  have g383659 : 383659 ∈ P := S2 383659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 383659 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 383659 g383659 6059743864579 g6059743864579 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5821) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5821) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14192808769 : 14192808769 ∈ P := S2 14192808769 gbp_14192808769 (by norm_num) (hnz (by norm_num)) (R 14192808769 (gd (by decide +kernel)))
  have g202754411 : 202754411 ∈ P := S1 202754411 gbp_202754411 (by norm_num) (hnz (by norm_num)) 14192808769 g14192808769 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14192808769 g14192808769 202754411 g202754411 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5827 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5827) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5827) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g353022856732761433763 : 353022856732761433763 ∈ P := S2 353022856732761433763 gbp_353022856732761433763 (by norm_num) (hnz (by norm_num)) (R 353022856732761433763 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 353022856732761433763 g353022856732761433763 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5839 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5839) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5839) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6025849 : 6025849 ∈ P := S2 6025849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6025849 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6025849 g6025849 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5843 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5843) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5843) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g293860463708633369459 : 293860463708633369459 ∈ P := S2 293860463708633369459 gbp_293860463708633369459 (by norm_num) (hnz (by norm_num)) (R 293860463708633369459 (gd (by decide +kernel)))
  have g35059 : 35059 ∈ P := S2 35059 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35059 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35059 g35059 293860463708633369459 g293860463708633369459 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5849 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5849) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5849) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11699 : 11699 ∈ P := S2 11699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11699 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11699 g11699 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5851 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5851) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5851) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1497857 : 1497857 ∈ P := S2 1497857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1497857 (gd (by decide +kernel)))
  have g8053 : 8053 ∈ P := S1 8053 (by norm_num) (by norm_num) (hnz (by norm_num)) 1497857 g1497857 (gd (by decide +kernel))
  have g4027 : 4027 ∈ P := S1 4027 (by norm_num) (by norm_num) (hnz (by norm_num)) 8053 g8053 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 4027 g4027 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5857 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5857) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5857) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1010136255176069867 : 1010136255176069867 ∈ P := S2 1010136255176069867 gbp_1010136255176069867 (by norm_num) (hnz (by norm_num)) (R 1010136255176069867 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1010136255176069867 g1010136255176069867 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5861 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5861) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5861) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g29727695321 : 29727695321 ∈ P := S2 29727695321 gbp_29727695321 (by norm_num) (hnz (by norm_num)) (R 29727695321 (gd (by decide +kernel)))
  have g127041433 : 127041433 ∈ P := S1 127041433 gbp_127041433 (by norm_num) (hnz (by norm_num)) 29727695321 g29727695321 (gd (by decide +kernel))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 29727695321 g29727695321 127041433 g127041433 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5867) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5867) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g82139 : 82139 ∈ P := S2 82139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82139 (gd (by decide +kernel)))
  exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 82139 g82139 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5879) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5879) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g711264937 : 711264937 ∈ P := S2 711264937 gbp_711264937 (by norm_num) (hnz (by norm_num)) (R 711264937 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 711264937 g711264937 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5881 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5881) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5881) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g56288212626883 : 56288212626883 ∈ P := S2 56288212626883 gbp_56288212626883 (by norm_num) (hnz (by norm_num)) (R 56288212626883 (gd (by decide +kernel)))
  have g2729 : 2729 ∈ P := S1 2729 (by norm_num) (by norm_num) (hnz (by norm_num)) 56288212626883 g56288212626883 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 56288212626883 g56288212626883 2729 g2729 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5903 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5903) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5903) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1198554257686507961 : 1198554257686507961 ∈ P := S2 1198554257686507961 gbp_1198554257686507961 (by norm_num) (hnz (by norm_num)) (R 1198554257686507961 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1198554257686507961 g1198554257686507961 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5923 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5923) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5923) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g60860159665163539 : 60860159665163539 ∈ P := S2 60860159665163539 gbp_60860159665163539 (by norm_num) (hnz (by norm_num)) (R 60860159665163539 (gd (by decide +kernel)))
  have g9496439 : 9496439 ∈ P := S1 9496439 (by norm_num) (by norm_num) (hnz (by norm_num)) 60860159665163539 g60860159665163539 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 60860159665163539 g60860159665163539 9496439 g9496439 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5927 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5927) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5927) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g4224990827 : 4224990827 ∈ P := S2 4224990827 gbp_4224990827 (by norm_num) (hnz (by norm_num)) (R 4224990827 (gd (by decide +kernel)))
  have g352082569 : 352082569 ∈ P := S1 352082569 gbp_352082569 (by norm_num) (hnz (by norm_num)) 4224990827 g4224990827 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 352082569 g352082569 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5939 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5939) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5939) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g142537 : 142537 ∈ P := S2 142537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142537 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 142537 g142537 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_5987 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (5987) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (5987) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g465914392148483175235983131 : 465914392148483175235983131 ∈ P := S2 465914392148483175235983131 gbp_465914392148483175235983131 (by norm_num) (hnz (by norm_num)) (R 465914392148483175235983131 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 465914392148483175235983131 g465914392148483175235983131 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6007 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6007) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6007) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g123840313 : 123840313 ∈ P := S2 123840313 gbp_123840313 (by norm_num) (hnz (by norm_num)) (R 123840313 (gd (by decide +kernel)))
  have g4763089 : 4763089 ∈ P := S1 4763089 (by norm_num) (by norm_num) (hnz (by norm_num)) 123840313 g123840313 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4763089 g4763089 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6011) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6011) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g30042979 : 30042979 ∈ P := S2 30042979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30042979 (gd (by decide +kernel)))
  have g136559 : 136559 ∈ P := S1 136559 (by norm_num) (by norm_num) (hnz (by norm_num)) 30042979 g30042979 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30042979 g30042979 136559 g136559 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6029 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6029) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6029) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g64343525803 : 64343525803 ∈ P := S2 64343525803 gbp_64343525803 (by norm_num) (hnz (by norm_num)) (R 64343525803 (gd (by decide +kernel)))
  have g1699153 : 1699153 ∈ P := S1 1699153 (by norm_num) (by norm_num) (hnz (by norm_num)) 64343525803 g64343525803 (gd (by decide +kernel))
  have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 1699153 g1699153 (gd (by decide +kernel))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6037 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6037) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6037) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17988427153373713 : 17988427153373713 ∈ P := S2 17988427153373713 gbp_17988427153373713 (by norm_num) (hnz (by norm_num)) (R 17988427153373713 (gd (by decide +kernel)))
  have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 17988427153373713 g17988427153373713 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 101 g101 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6047 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6047) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6047) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g252271394587 : 252271394587 ∈ P := S2 252271394587 gbp_252271394587 (by norm_num) (hnz (by norm_num)) (R 252271394587 (gd (by decide +kernel)))
  have g63067848647 : 63067848647 ∈ P := S1 63067848647 gbp_63067848647 (by norm_num) (hnz (by norm_num)) 252271394587 g252271394587 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 63067848647 g63067848647 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6053 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6053) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6053) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g173529752936961649 : 173529752936961649 ∈ P := S2 173529752936961649 gbp_173529752936961649 (by norm_num) (hnz (by norm_num)) (R 173529752936961649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 173529752936961649 g173529752936961649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6067 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6067) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6067) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1783699 : 1783699 ∈ P := S2 1783699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1783699 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1783699 g1783699 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6073 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6073) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6073) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g485933032724257 : 485933032724257 ∈ P := S2 485933032724257 gbp_485933032724257 (by norm_num) (hnz (by norm_num)) (R 485933032724257 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 485933032724257 g485933032724257 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6079 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6079) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6079) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10799507091524880419 : 10799507091524880419 ∈ P := S2 10799507091524880419 gbp_10799507091524880419 (by norm_num) (hnz (by norm_num)) (R 10799507091524880419 (gd (by decide +kernel)))
  exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 10799507091524880419 g10799507091524880419 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6089 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6089) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6089) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g174171416689504001 : 174171416689504001 ∈ P := S2 174171416689504001 gbp_174171416689504001 (by norm_num) (hnz (by norm_num)) (R 174171416689504001 (gd (by decide +kernel)))
  have g6619 : 6619 ∈ P := S1 6619 (by norm_num) (by norm_num) (hnz (by norm_num)) 174171416689504001 g174171416689504001 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6619 g6619 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6101 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6101) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6101) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12203 : 12203 ∈ P := S2 12203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12203 (gd (by decide +kernel)))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 12203 g12203 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6113 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6113) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6113) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12227 : 12227 ∈ P := S2 12227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12227 (gd (by decide +kernel)))
  have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 12227 g12227 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1019 g1019 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6131 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6131) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6131) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35580351113 : 35580351113 ∈ P := S2 35580351113 gbp_35580351113 (by norm_num) (hnz (by norm_num)) (R 35580351113 (gd (by decide +kernel)))
  have g4311907777 : 4311907777 ∈ P := S2 4311907777 gbp_4311907777 (by norm_num) (hnz (by norm_num)) (R 4311907777 (gd (by decide +kernel)))
  exact absurd (S3 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 4311907777 g4311907777 35580351113 g35580351113 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6151 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6151) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6151) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g9585079621343248561254227 : 9585079621343248561254227 ∈ P := S2 9585079621343248561254227 gbp_9585079621343248561254227 (by norm_num) (hnz (by norm_num)) (R 9585079621343248561254227 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 9585079621343248561254227 g9585079621343248561254227 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6163) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6163) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g36979 : 36979 ∈ P := S2 36979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36979 (gd (by decide +kernel)))
  exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 36979 g36979 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6173 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6173) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6173) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12347 : 12347 ∈ P := S2 12347 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12347 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12347 g12347 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6199 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6199) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6199) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g892657 : 892657 ∈ P := S2 892657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 892657 (gd (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 892657 g892657 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6203 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6203) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6203) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g25389759827 : 25389759827 ∈ P := S2 25389759827 gbp_25389759827 (by norm_num) (hnz (by norm_num)) (R 25389759827 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 25389759827 g25389759827 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6217 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6217) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6217) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1074508979 : 1074508979 ∈ P := S2 1074508979 gbp_1074508979 (by norm_num) (hnz (by norm_num)) (R 1074508979 (gd (by decide +kernel)))
  have g5399 : 5399 ∈ P := S1 5399 (by norm_num) (by norm_num) (hnz (by norm_num)) 1074508979 g1074508979 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5399 g5399 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6247 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6247) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6247) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g43191445651 : 43191445651 ∈ P := S2 43191445651 gbp_43191445651 (by norm_num) (hnz (by norm_num)) (R 43191445651 (gd (by decide +kernel)))
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 43191445651 g43191445651 (gd (by decide +kernel))
  have g1186931 : 1186931 ∈ P := S2 1186931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1186931 (gd (by decide +kernel)))
  have g98911 : 98911 ∈ P := S1 98911 (by norm_num) (by norm_num) (hnz (by norm_num)) 1186931 g1186931 (gd (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 98911 g98911 131 g131 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6257 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6257) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6257) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g36534973393 : 36534973393 ∈ P := S2 36534973393 gbp_36534973393 (by norm_num) (hnz (by norm_num)) (R 36534973393 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 36534973393 g36534973393 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6263 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6263) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6263) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g20480011 : 20480011 ∈ P := S2 20480011 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20480011 (gd (by decide +kernel)))
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 20480011 g20480011 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6269 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6269) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6269) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g429815179 : 429815179 ∈ P := S2 429815179 gbp_429815179 (by norm_num) (hnz (by norm_num)) (R 429815179 (gd (by decide +kernel)))
  have g12539 : 12539 ∈ P := S2 12539 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12539 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12539 g12539 429815179 g429815179 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6271 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6271) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6271) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g458190313993 : 458190313993 ∈ P := S2 458190313993 gbp_458190313993 (by norm_num) (hnz (by norm_num)) (R 458190313993 (gd (by decide +kernel)))
  have g23531 : 23531 ∈ P := S1 23531 (by norm_num) (by norm_num) (hnz (by norm_num)) 458190313993 g458190313993 (gd (by decide +kernel))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 23531 g23531 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6287 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6287) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6287) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g502961 : 502961 ∈ P := S2 502961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 502961 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 502961 g502961 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6299 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6299) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6299) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g34476693934513 : 34476693934513 ∈ P := S2 34476693934513 gbp_34476693934513 (by norm_num) (hnz (by norm_num)) (R 34476693934513 (gd (by decide +kernel)))
  have g165437 : 165437 ∈ P := S1 165437 (by norm_num) (by norm_num) (hnz (by norm_num)) 34476693934513 g34476693934513 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 34476693934513 g34476693934513 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 165437 g165437 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6311 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6311) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6311) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19550758547 : 19550758547 ∈ P := S2 19550758547 gbp_19550758547 (by norm_num) (hnz (by norm_num)) (R 19550758547 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 19550758547 g19550758547 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6317 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6317) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6317) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1478179 : 1478179 ∈ P := S2 1478179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1478179 (gd (by decide +kernel)))
  have g6719 : 6719 ∈ P := S1 6719 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478179 g1478179 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478179 g1478179 6719 g6719 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6329 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6329) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6329) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g12659 : 12659 ∈ P := S2 12659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12659 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12659 g12659 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6337 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6337) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6337) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g215459 : 215459 ∈ P := S2 215459 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 215459 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 215459 g215459 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6343 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6343) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6343) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (gd (by decide +kernel))
  have g761161 : 761161 ∈ P := S2 761161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 761161 (gd (by decide +kernel)))
  have g16547 : 16547 ∈ P := S1 16547 (by norm_num) (by norm_num) (hnz (by norm_num)) 761161 g761161 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16547 g16547 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6361 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6361) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6361) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7442371 : 7442371 ∈ P := S2 7442371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7442371 (gd (by decide +kernel)))
  have g2029 : 2029 ∈ P := S1 2029 (by norm_num) (by norm_num) (hnz (by norm_num)) 7442371 g7442371 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7442371 g7442371 2029 g2029 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6373 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6373) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6373) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g4452100846789097209 : 4452100846789097209 ∈ P := S2 4452100846789097209 gbp_4452100846789097209 (by norm_num) (hnz (by norm_num)) (R 4452100846789097209 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4452100846789097209 g4452100846789097209 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6397 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6397) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6397) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g614113 : 614113 ∈ P := S2 614113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 614113 (gd (by decide +kernel)))
  have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 614113 g614113 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6421 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6421) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6421) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (gd (by decide +kernel))
  have g26061789093371820584092147 : 26061789093371820584092147 ∈ P := S2 26061789093371820584092147 gbp_26061789093371820584092147 (by norm_num) (hnz (by norm_num)) (R 26061789093371820584092147 (gd (by decide +kernel)))
  have g14563 : 14563 ∈ P := S1 14563 (by norm_num) (by norm_num) (hnz (by norm_num)) 26061789093371820584092147 g26061789093371820584092147 (gd (by decide +kernel))
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 14563 g14563 (gd (by decide +kernel))
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6427 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6427) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6427) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g43035193 : 43035193 ∈ P := S2 43035193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43035193 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 43035193 g43035193 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6449 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6449) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6449) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12899 : 12899 ∈ P := S2 12899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12899 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12899 g12899 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6451 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6451) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6451) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8966891 : 8966891 ∈ P := S2 8966891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8966891 (gd (by decide +kernel)))
  have g67931 : 67931 ∈ P := S1 67931 (by norm_num) (by norm_num) (hnz (by norm_num)) 8966891 g8966891 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67931 g67931 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6469 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6469) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6469) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15689294757402449 : 15689294757402449 ∈ P := S2 15689294757402449 gbp_15689294757402449 (by norm_num) (hnz (by norm_num)) (R 15689294757402449 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15689294757402449 g15689294757402449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6481 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6481) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6481) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g30705941041 : 30705941041 ∈ P := S2 30705941041 gbp_30705941041 (by norm_num) (hnz (by norm_num)) (R 30705941041 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 30705941041 g30705941041 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6521 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6521) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6521) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g505560089 : 505560089 ∈ P := S2 505560089 gbp_505560089 (by norm_num) (hnz (by norm_num)) (R 505560089 (gd (by decide +kernel)))
  have g231951971 : 231951971 ∈ P := S2 231951971 gbp_231951971 (by norm_num) (hnz (by norm_num)) (R 231951971 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 231951971 g231951971 505560089 g505560089 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6547 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6547) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6547) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g15443807273731 : 15443807273731 ∈ P := S2 15443807273731 gbp_15443807273731 (by norm_num) (hnz (by norm_num)) (R 15443807273731 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 15443807273731 g15443807273731 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6553 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6553) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6553) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2071809587 : 2071809587 ∈ P := S2 2071809587 gbp_2071809587 (by norm_num) (hnz (by norm_num)) (R 2071809587 (gd (by decide +kernel)))
  have g172650799 : 172650799 ∈ P := S1 172650799 gbp_172650799 (by norm_num) (hnz (by norm_num)) 2071809587 g2071809587 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 172650799 g172650799 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6563 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6563) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6563) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1417818440599578432246883619 : 1417818440599578432246883619 ∈ P := S2 1417818440599578432246883619 gbp_1417818440599578432246883619 (by norm_num) (hnz (by norm_num)) (R 1417818440599578432246883619 (gd (by decide +kernel)))
  have g36595289 : 36595289 ∈ P := S2 36595289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36595289 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 36595289 g36595289 1417818440599578432246883619 g1417818440599578432246883619 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6569 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6569) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6569) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g52553 : 52553 ∈ P := S2 52553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52553 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 52553 g52553 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6571 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6571) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6571) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g105137 : 105137 ∈ P := S2 105137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105137 (gd (by decide +kernel)))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 105137 g105137 (gd (by decide +kernel))
  have g28899259 : 28899259 ∈ P := S2 28899259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28899259 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 28899259 g28899259 59 g59 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6577 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6577) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6577) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1401256367171711579 : 1401256367171711579 ∈ P := S2 1401256367171711579 gbp_1401256367171711579 (by norm_num) (hnz (by norm_num)) (R 1401256367171711579 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1401256367171711579 g1401256367171711579 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6581 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6581) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6581) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g6296262376428645540713 : 6296262376428645540713 ∈ P := S2 6296262376428645540713 gbp_6296262376428645540713 (by norm_num) (hnz (by norm_num)) (R 6296262376428645540713 (gd (by decide +kernel)))
  have g10559 : 10559 ∈ P := S1 10559 (by norm_num) (by norm_num) (hnz (by norm_num)) 6296262376428645540713 g6296262376428645540713 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10559 g10559 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6607 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6607) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6607) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g536070943313 : 536070943313 ∈ P := S2 536070943313 gbp_536070943313 (by norm_num) (hnz (by norm_num)) (R 536070943313 (gd (by decide +kernel)))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 536070943313 g536070943313 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6619 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6619) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6619) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8361107563 : 8361107563 ∈ P := S2 8361107563 gbp_8361107563 (by norm_num) (hnz (by norm_num)) (R 8361107563 (gd (by decide +kernel)))
  have g910003 : 910003 ∈ P := S1 910003 (by norm_num) (by norm_num) (hnz (by norm_num)) 8361107563 g8361107563 (gd (by decide +kernel))
  have g227501 : 227501 ∈ P := S1 227501 (by norm_num) (by norm_num) (hnz (by norm_num)) 910003 g910003 (gd (by decide +kernel))
  have g2297 : 2297 ∈ P := S1 2297 (by norm_num) (by norm_num) (hnz (by norm_num)) 8361107563 g8361107563 (gd (by decide +kernel))
  exact absurd (S3 383 (by norm_num) (by norm_num) (hnz (by norm_num)) 2297 g2297 227501 g227501 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6637 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6637) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6637) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5554033980083 : 5554033980083 ∈ P := S2 5554033980083 gbp_5554033980083 (by norm_num) (hnz (by norm_num)) (R 5554033980083 (gd (by decide +kernel)))
  have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 5554033980083 g5554033980083 (gd (by decide +kernel))
  exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 5554033980083 g5554033980083 157 g157 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6653 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6653) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6653) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g111898510169 : 111898510169 ∈ P := S2 111898510169 gbp_111898510169 (by norm_num) (hnz (by norm_num)) (R 111898510169 (gd (by decide +kernel)))
  have g971339 : 971339 ∈ P := S2 971339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 971339 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 971339 g971339 111898510169 g111898510169 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6659 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6659) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6659) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16567727389389611 : 16567727389389611 ∈ P := S2 16567727389389611 gbp_16567727389389611 (by norm_num) (hnz (by norm_num)) (R 16567727389389611 (gd (by decide +kernel)))
  have g7517 : 7517 ∈ P := S1 7517 (by norm_num) (by norm_num) (hnz (by norm_num)) 16567727389389611 g16567727389389611 (gd (by decide +kernel))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 16567727389389611 g16567727389389611 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 7517 g7517 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6661 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6661) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6661) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g319729 : 319729 ∈ P := S2 319729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 319729 (gd (by decide +kernel)))
  have g31973 : 31973 ∈ P := S1 31973 (by norm_num) (by norm_num) (hnz (by norm_num)) 319729 g319729 (gd (by decide +kernel))
  exact S6 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 31973 g31973 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6689 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6689) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6689) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18329738458492001 : 18329738458492001 ∈ P := S2 18329738458492001 gbp_18329738458492001 (by norm_num) (hnz (by norm_num)) (R 18329738458492001 (gd (by decide +kernel)))
  have g3079 : 3079 ∈ P := S1 3079 (by norm_num) (by norm_num) (hnz (by norm_num)) 18329738458492001 g18329738458492001 (gd (by decide +kernel))
  have g280939 : 280939 ∈ P := S2 280939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 280939 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 280939 g280939 3079 g3079 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6691 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6691) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6691) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g200731 : 200731 ∈ P := S2 200731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 200731 (gd (by decide +kernel)))
  have g107057 : 107057 ∈ P := S2 107057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 107057 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 107057 g107057 200731 g200731 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6703 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6703) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6703) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15453715901337137993819777 : 15453715901337137993819777 ∈ P := S2 15453715901337137993819777 gbp_15453715901337137993819777 (by norm_num) (hnz (by norm_num)) (R 15453715901337137993819777 (gd (by decide +kernel)))
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 15453715901337137993819777 g15453715901337137993819777 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 227 g227 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6709 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6709) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6709) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27793776841 : 27793776841 ∈ P := S2 27793776841 gbp_27793776841 (by norm_num) (hnz (by norm_num)) (R 27793776841 (gd (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 27793776841 g27793776841 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6719 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6719) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6719) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g198600203 : 198600203 ∈ P := S2 198600203 gbp_198600203 (by norm_num) (hnz (by norm_num)) (R 198600203 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 198600203 g198600203 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6733 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6733) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6733) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g111175297 : 111175297 ∈ P := S2 111175297 gbp_111175297 (by norm_num) (hnz (by norm_num)) (R 111175297 (gd (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 111175297 g111175297 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6737 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6737) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6737) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6448009649 : 6448009649 ∈ P := S2 6448009649 gbp_6448009649 (by norm_num) (hnz (by norm_num)) (R 6448009649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6448009649 g6448009649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6761 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6761) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6761) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13523 : 13523 ∈ P := S2 13523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13523 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13523 g13523 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6793 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6793) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6793) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1411898925385499 : 1411898925385499 ∈ P := S2 1411898925385499 gbp_1411898925385499 (by norm_num) (hnz (by norm_num)) (R 1411898925385499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1411898925385499 g1411898925385499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6803 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6803) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6803) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g40819 : 40819 ∈ P := S2 40819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40819 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 40819 g40819 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6829 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6829) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6829) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23314328923 : 23314328923 ∈ P := S2 23314328923 gbp_23314328923 (by norm_num) (hnz (by norm_num)) (R 23314328923 (gd (by decide +kernel)))
  have g60913 : 60913 ∈ P := S1 60913 (by norm_num) (by norm_num) (hnz (by norm_num)) 23314328923 g23314328923 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 60913 g60913 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6833 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6833) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6833) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7917253505471648594179375369 : 7917253505471648594179375369 ∈ P := S2 7917253505471648594179375369 gbp_7917253505471648594179375369 (by norm_num) (hnz (by norm_num)) (R 7917253505471648594179375369 (gd (by decide +kernel)))
  have g503267 : 503267 ∈ P := S1 503267 (by norm_num) (by norm_num) (hnz (by norm_num)) 7917253505471648594179375369 g7917253505471648594179375369 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 503267 g503267 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6857 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6857) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6857) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g345963466408141139 : 345963466408141139 ∈ P := S2 345963466408141139 gbp_345963466408141139 (by norm_num) (hnz (by norm_num)) (R 345963466408141139 (gd (by decide +kernel)))
  have g1399 : 1399 ∈ P := S1 1399 (by norm_num) (by norm_num) (hnz (by norm_num)) 345963466408141139 g345963466408141139 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1399 g1399 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6863 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6863) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6863) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1043177 : 1043177 ∈ P := S2 1043177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1043177 (gd (by decide +kernel)))
  exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1043177 g1043177 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6869 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6869) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6869) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7744107061023338950921 : 7744107061023338950921 ∈ P := S2 7744107061023338950921 gbp_7744107061023338950921 (by norm_num) (hnz (by norm_num)) (R 7744107061023338950921 (gd (by decide +kernel)))
  have g148921 : 148921 ∈ P := S1 148921 (by norm_num) (by norm_num) (hnz (by norm_num)) 7744107061023338950921 g7744107061023338950921 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 148921 g148921 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6871 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6871) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6871) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1484137 : 1484137 ∈ P := S2 1484137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1484137 (gd (by decide +kernel)))
  have g742069 : 742069 ∈ P := S1 742069 (by norm_num) (by norm_num) (hnz (by norm_num)) 1484137 g1484137 (gd (by decide +kernel))
  have g109937 : 109937 ∈ P := S2 109937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109937 (gd (by decide +kernel)))
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 109937 g109937 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 742069 g742069 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6883 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6883) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6883) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g275321 : 275321 ∈ P := S2 275321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275321 (gd (by decide +kernel)))
  have g45887 : 45887 ∈ P := S1 45887 (by norm_num) (by norm_num) (hnz (by norm_num)) 275321 g275321 (gd (by decide +kernel))
  have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 45887 g45887 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 239 g239 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6899 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6899) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6899) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g89502705564211 : 89502705564211 ∈ P := S2 89502705564211 gbp_89502705564211 (by norm_num) (hnz (by norm_num)) (R 89502705564211 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 89502705564211 g89502705564211 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6911 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6911) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6911) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41467 : 41467 ∈ P := S2 41467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41467 (gd (by decide +kernel)))
  have g1481 : 1481 ∈ P := S1 1481 (by norm_num) (by norm_num) (hnz (by norm_num)) 41467 g41467 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1481 g1481 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6917 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6917) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6917) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g157666099 : 157666099 ∈ P := S2 157666099 gbp_157666099 (by norm_num) (hnz (by norm_num)) (R 157666099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 157666099 g157666099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6947 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6947) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6947) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g97259 : 97259 ∈ P := S2 97259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97259 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 97259 g97259 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6949 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6949) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6949) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5534864603 : 5534864603 ∈ P := S2 5534864603 gbp_5534864603 (by norm_num) (hnz (by norm_num)) (R 5534864603 (gd (by decide +kernel)))
  have g4409 : 4409 ∈ P := S1 4409 (by norm_num) (by norm_num) (hnz (by norm_num)) 5534864603 g5534864603 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4409 g4409 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6959 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6959) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6959) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4054313401 : 4054313401 ∈ P := S2 4054313401 gbp_4054313401 (by norm_num) (hnz (by norm_num)) (R 4054313401 (gd (by decide +kernel)))
  have g2027156701 : 2027156701 ∈ P := S1 2027156701 gbp_2027156701 (by norm_num) (hnz (by norm_num)) 4054313401 g4054313401 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2027156701 g2027156701 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6961 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6961) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6961) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g125299 : 125299 ∈ P := S2 125299 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125299 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 125299 g125299 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6967 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6967) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6967) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g867140689 : 867140689 ∈ P := S2 867140689 gbp_867140689 (by norm_num) (hnz (by norm_num)) (R 867140689 (gd (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 867140689 g867140689 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6977 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6977) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6977) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g62681369 : 62681369 ∈ P := S2 62681369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 62681369 (gd (by decide +kernel)))
  have g2089379 : 2089379 ∈ P := S1 2089379 (by norm_num) (by norm_num) (hnz (by norm_num)) 62681369 g62681369 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 62681369 g62681369 2089379 g2089379 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_6991 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (6991) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (6991) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41947 : 41947 ∈ P := S2 41947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41947 (gd (by decide +kernel)))
  have g10487 : 10487 ∈ P := S1 10487 (by norm_num) (by norm_num) (hnz (by norm_num)) 41947 g41947 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 10487 g10487 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5209, 5227, 5231, 5233, 5273, 5279, 5281, 5303, 5309, 5333, 5347, 5351] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_5209 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5227 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5231 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5233 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5273 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5279 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5281 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5303 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5309 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5333 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5347 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5351 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5441, 5479, 5483, 5501] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_5381 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5387 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5393 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5399 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5407 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5413 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5417 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5419 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5441 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5479 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5483 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5501 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5503, 5507, 5519, 5527, 5531, 5563, 5569, 5573, 5581, 5591, 5623, 5639] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_5503 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5507 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5519 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5527 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5531 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5563 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5569 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5573 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5581 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5591 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5623 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5639 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5701, 5711, 5717] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_5641 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5647 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5651 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5653 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5657 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5659 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5669 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5683 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5689 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5701 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5711 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5717 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5737, 5743, 5779, 5791, 5801, 5813, 5821, 5827, 5839, 5843, 5849, 5851] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_5737 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5743 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5779 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5791 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5801 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5813 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5821 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5827 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5839 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5843 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5849 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5851 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5857, 5861, 5867, 5879, 5881, 5903, 5923, 5927, 5939, 5987, 6007, 6011] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_5857 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5861 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5867 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5879 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5881 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5903 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5923 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5927 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5939 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_5987 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6007 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6011 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([6029, 6037, 6047, 6053, 6067, 6073, 6079, 6089, 6101, 6113, 6131, 6151] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_6029 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6037 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6047 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6053 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6067 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6073 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6079 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6089 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6101 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6113 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6131 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6151 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([6163, 6173, 6199, 6203, 6217, 6247, 6257, 6263, 6269, 6271, 6287, 6299] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_6163 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6173 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6199 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6203 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6217 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6247 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6257 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6263 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6269 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6271 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6287 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6299 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([6311, 6317, 6329, 6337, 6343, 6361, 6373, 6397, 6421, 6427, 6449, 6451] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_6311 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6317 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6329 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6337 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6343 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6361 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6373 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6397 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6421 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6427 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6449 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6451 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([6469, 6481, 6521, 6547, 6553, 6563, 6569, 6571, 6577, 6581, 6607, 6619] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_6469 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6481 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6521 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6547 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6553 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6563 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6569 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6571 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6577 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6581 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6607 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6619 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([6637, 6653, 6659, 6661, 6689, 6691, 6703, 6709, 6719, 6733, 6737, 6761] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_6637 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6653 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6659 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6661 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6689 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6691 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6703 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6709 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6719 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6733 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6737 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6761 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([6793, 6803, 6829, 6833, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_6793 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6803 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6829 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6833 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6857 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6863 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6869 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6871 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6883 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6899 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6911 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6917 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gbc_12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([6947, 6949, 6959, 6961, 6967, 6977, 6991] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_6947 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6949 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6959 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6961 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6967 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6977 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))
  · exact gbk_6991 hP hzP E (two_pow_add_one_dvd_of_odd_mul (gb_oddmul hpar (by norm_num) hqa))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hpar : m % 2 = 1) (q : ℕ) (hs : q ∈ ([5209, 5227, 5231, 5233, 5273, 5279, 5281, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5441, 5479, 5483, 5501, 5503, 5507, 5519, 5527, 5531, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5701, 5711, 5717, 5737, 5743, 5779, 5791, 5801, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5879, 5881, 5903, 5923, 5927, 5939, 5987, 6007, 6011, 6029, 6037, 6047, 6053, 6067, 6073, 6079, 6089, 6101, 6113, 6131, 6151, 6163, 6173, 6199, 6203, 6217, 6247, 6257, 6263, 6269, 6271, 6287, 6299, 6311, 6317, 6329, 6337, 6343, 6361, 6373, 6397, 6421, 6427, 6449, 6451, 6469, 6481, 6521, 6547, 6553, 6563, 6569, 6571, 6577, 6581, 6607, 6619, 6637, 6653, 6659, 6661, 6689, 6691, 6703, 6709, 6719, 6733, 6737, 6761, 6793, 6803, 6829, 6833, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6977, 6991] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([5209, 5227, 5231, 5233, 5273, 5279, 5281, 5303, 5309, 5333, 5347, 5351] : List ℕ) ++ ([5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5441, 5479, 5483, 5501] : List ℕ) ++ ([5503, 5507, 5519, 5527, 5531, 5563, 5569, 5573, 5581, 5591, 5623, 5639] : List ℕ) ++ ([5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5701, 5711, 5717] : List ℕ) ++ ([5737, 5743, 5779, 5791, 5801, 5813, 5821, 5827, 5839, 5843, 5849, 5851] : List ℕ) ++ ([5857, 5861, 5867, 5879, 5881, 5903, 5923, 5927, 5939, 5987, 6007, 6011] : List ℕ) ++ ([6029, 6037, 6047, 6053, 6067, 6073, 6079, 6089, 6101, 6113, 6131, 6151] : List ℕ) ++ ([6163, 6173, 6199, 6203, 6217, 6247, 6257, 6263, 6269, 6271, 6287, 6299] : List ℕ) ++ ([6311, 6317, 6329, 6337, 6343, 6361, 6373, 6397, 6421, 6427, 6449, 6451] : List ℕ) ++ ([6469, 6481, 6521, 6547, 6553, 6563, 6569, 6571, 6577, 6581, 6607, 6619] : List ℕ) ++ ([6637, 6653, 6659, 6661, 6689, 6691, 6703, 6709, 6719, 6733, 6737, 6761] : List ℕ) ++ ([6793, 6803, 6829, 6833, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917] : List ℕ) ++ ([6947, 6949, 6959, 6961, 6967, 6977, 6991] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with (((((((((((c0 | c1) | c2) | c3) | c4) | c5) | c6) | c7) | c8) | c9) | c10) | c11) | c12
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

theorem gb_v0 : (List.range' 5201 400).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5237, 5261, 5297, 5323, 5431, 5437, 5443, 5449, 5471, 5477, 5521, 5557, 5693, 5741, 5749, 5783, 5807, 5869, 5897, 5953, 5981, 6043, 6091, 6121, 6133, 6143, 6197, 6211, 6221, 6229, 6277, 6301, 6323, 6353, 6359, 6367, 6379, 6389, 6473, 6491, 6529, 6551, 6599, 6673, 6679, 6701, 6763, 6779, 6781, 6791, 6823, 6827, 6841, 6907, 6971, 6983, 6997] : List ℕ).elem k || ([5209, 5227, 5231, 5233, 5273, 5279, 5281, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5441, 5479, 5483, 5501, 5503, 5507, 5519, 5527, 5531, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5701, 5711, 5717, 5737, 5743, 5779, 5791, 5801, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5879, 5881, 5903, 5923, 5927, 5939, 5987, 6007, 6011, 6029, 6037, 6047, 6053, 6067, 6073, 6079, 6089, 6101, 6113, 6131, 6151, 6163, 6173, 6199, 6203, 6217, 6247, 6257, 6263, 6269, 6271, 6287, 6299, 6311, 6317, 6329, 6337, 6343, 6361, 6373, 6397, 6421, 6427, 6449, 6451, 6469, 6481, 6521, 6547, 6553, 6563, 6569, 6571, 6577, 6581, 6607, 6619, 6637, 6653, 6659, 6661, 6689, 6691, 6703, 6709, 6719, 6733, 6737, 6761, 6793, 6803, 6829, 6833, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6977, 6991] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v1 : (List.range' 5601 400).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5237, 5261, 5297, 5323, 5431, 5437, 5443, 5449, 5471, 5477, 5521, 5557, 5693, 5741, 5749, 5783, 5807, 5869, 5897, 5953, 5981, 6043, 6091, 6121, 6133, 6143, 6197, 6211, 6221, 6229, 6277, 6301, 6323, 6353, 6359, 6367, 6379, 6389, 6473, 6491, 6529, 6551, 6599, 6673, 6679, 6701, 6763, 6779, 6781, 6791, 6823, 6827, 6841, 6907, 6971, 6983, 6997] : List ℕ).elem k || ([5209, 5227, 5231, 5233, 5273, 5279, 5281, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5441, 5479, 5483, 5501, 5503, 5507, 5519, 5527, 5531, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5701, 5711, 5717, 5737, 5743, 5779, 5791, 5801, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5879, 5881, 5903, 5923, 5927, 5939, 5987, 6007, 6011, 6029, 6037, 6047, 6053, 6067, 6073, 6079, 6089, 6101, 6113, 6131, 6151, 6163, 6173, 6199, 6203, 6217, 6247, 6257, 6263, 6269, 6271, 6287, 6299, 6311, 6317, 6329, 6337, 6343, 6361, 6373, 6397, 6421, 6427, 6449, 6451, 6469, 6481, 6521, 6547, 6553, 6563, 6569, 6571, 6577, 6581, 6607, 6619, 6637, 6653, 6659, 6661, 6689, 6691, 6703, 6709, 6719, 6733, 6737, 6761, 6793, 6803, 6829, 6833, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6977, 6991] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v2 : (List.range' 6001 400).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5237, 5261, 5297, 5323, 5431, 5437, 5443, 5449, 5471, 5477, 5521, 5557, 5693, 5741, 5749, 5783, 5807, 5869, 5897, 5953, 5981, 6043, 6091, 6121, 6133, 6143, 6197, 6211, 6221, 6229, 6277, 6301, 6323, 6353, 6359, 6367, 6379, 6389, 6473, 6491, 6529, 6551, 6599, 6673, 6679, 6701, 6763, 6779, 6781, 6791, 6823, 6827, 6841, 6907, 6971, 6983, 6997] : List ℕ).elem k || ([5209, 5227, 5231, 5233, 5273, 5279, 5281, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5441, 5479, 5483, 5501, 5503, 5507, 5519, 5527, 5531, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5701, 5711, 5717, 5737, 5743, 5779, 5791, 5801, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5879, 5881, 5903, 5923, 5927, 5939, 5987, 6007, 6011, 6029, 6037, 6047, 6053, 6067, 6073, 6079, 6089, 6101, 6113, 6131, 6151, 6163, 6173, 6199, 6203, 6217, 6247, 6257, 6263, 6269, 6271, 6287, 6299, 6311, 6317, 6329, 6337, 6343, 6361, 6373, 6397, 6421, 6427, 6449, 6451, 6469, 6481, 6521, 6547, 6553, 6563, 6569, 6571, 6577, 6581, 6607, 6619, 6637, 6653, 6659, 6661, 6689, 6691, 6703, 6709, 6719, 6733, 6737, 6761, 6793, 6803, 6829, 6833, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6977, 6991] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v3 : (List.range' 6401 400).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5237, 5261, 5297, 5323, 5431, 5437, 5443, 5449, 5471, 5477, 5521, 5557, 5693, 5741, 5749, 5783, 5807, 5869, 5897, 5953, 5981, 6043, 6091, 6121, 6133, 6143, 6197, 6211, 6221, 6229, 6277, 6301, 6323, 6353, 6359, 6367, 6379, 6389, 6473, 6491, 6529, 6551, 6599, 6673, 6679, 6701, 6763, 6779, 6781, 6791, 6823, 6827, 6841, 6907, 6971, 6983, 6997] : List ℕ).elem k || ([5209, 5227, 5231, 5233, 5273, 5279, 5281, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5441, 5479, 5483, 5501, 5503, 5507, 5519, 5527, 5531, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5701, 5711, 5717, 5737, 5743, 5779, 5791, 5801, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5879, 5881, 5903, 5923, 5927, 5939, 5987, 6007, 6011, 6029, 6037, 6047, 6053, 6067, 6073, 6079, 6089, 6101, 6113, 6131, 6151, 6163, 6173, 6199, 6203, 6217, 6247, 6257, 6263, 6269, 6271, 6287, 6299, 6311, 6317, 6329, 6337, 6343, 6361, 6373, 6397, 6421, 6427, 6449, 6451, 6469, 6481, 6521, 6547, 6553, 6563, 6569, 6571, 6577, 6581, 6607, 6619, 6637, 6653, 6659, 6661, 6689, 6691, 6703, 6709, 6719, 6733, 6737, 6761, 6793, 6803, 6829, 6833, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6977, 6991] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v4 : (List.range' 6801 200).all (fun k => (List.range' 2 82).any (fun f => k % f == 0) ||
    ([5237, 5261, 5297, 5323, 5431, 5437, 5443, 5449, 5471, 5477, 5521, 5557, 5693, 5741, 5749, 5783, 5807, 5869, 5897, 5953, 5981, 6043, 6091, 6121, 6133, 6143, 6197, 6211, 6221, 6229, 6277, 6301, 6323, 6353, 6359, 6367, 6379, 6389, 6473, 6491, 6529, 6551, 6599, 6673, 6679, 6701, 6763, 6779, 6781, 6791, 6823, 6827, 6841, 6907, 6971, 6983, 6997] : List ℕ).elem k || ([5209, 5227, 5231, 5233, 5273, 5279, 5281, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5441, 5479, 5483, 5501, 5503, 5507, 5519, 5527, 5531, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5701, 5711, 5717, 5737, 5743, 5779, 5791, 5801, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5879, 5881, 5903, 5923, 5927, 5939, 5987, 6007, 6011, 6029, 6037, 6047, 6053, 6067, 6073, 6079, 6089, 6101, 6113, 6131, 6151, 6163, 6173, 6199, 6203, 6217, 6247, 6257, 6263, 6269, 6271, 6287, 6299, 6311, 6317, 6329, 6337, 6343, 6361, 6373, 6397, 6421, 6427, 6449, 6451, 6469, 6481, 6521, 6547, 6553, 6563, 6569, 6571, 6577, 6581, 6607, 6619, 6637, 6653, 6659, 6661, 6689, 6691, 6703, 6709, 6719, 6733, 6737, 6761, 6793, 6803, 6829, 6833, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6977, 6991] : List ℕ).elem k) = true := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 hgt x9 => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hzP : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he, ha] at E
  have hcov : ∀ q, q.Prime → 5200 < q → q ≤ 7000 → q ∈ ([5237, 5261, 5297, 5323, 5431, 5437, 5443, 5449, 5471, 5477, 5521, 5557, 5693, 5741, 5749, 5783, 5807, 5869, 5897, 5953, 5981, 6043, 6091, 6121, 6133, 6143, 6197, 6211, 6221, 6229, 6277, 6301, 6323, 6353, 6359, 6367, 6379, 6389, 6473, 6491, 6529, 6551, 6599, 6673, 6679, 6701, 6763, 6779, 6781, 6791, 6823, 6827, 6841, 6907, 6971, 6983, 6997] : List ℕ) ∨ q ∈ ([5209, 5227, 5231, 5233, 5273, 5279, 5281, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5441, 5479, 5483, 5501, 5503, 5507, 5519, 5527, 5531, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5701, 5711, 5717, 5737, 5743, 5779, 5791, 5801, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5879, 5881, 5903, 5923, 5927, 5939, 5987, 6007, 6011, 6029, 6037, 6047, 6053, 6067, 6073, 6079, 6089, 6101, 6113, 6131, 6151, 6163, 6173, 6199, 6203, 6217, 6247, 6257, 6263, 6269, 6271, 6287, 6299, 6311, 6317, 6329, 6337, 6343, 6361, 6373, 6397, 6421, 6427, 6449, 6451, 6469, 6481, 6521, 6547, 6553, 6563, 6569, 6571, 6577, 6581, 6607, 6619, 6637, 6653, 6659, 6661, 6689, 6691, 6703, 6709, 6719, 6733, 6737, 6761, 6793, 6803, 6829, 6833, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6977, 6991] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 5601
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 6001
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 6401
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    by_cases b3 : q < 6801
    · exact gb_cov gb_v3 q hq (by omega) (by omega) b3
    exact gb_cov gb_v4 q hq (by omega) (by omega) (by omega)
  have hK : ∀ q, q.Prime → 401 ≤ q → q ≤ 7000 → q ∉ ([5237, 5261, 5297, 5323, 5431, 5437, 5443, 5449, 5471, 5477, 5521, 5557, 5693, 5741, 5749, 5783, 5807, 5869, 5897, 5953, 5981, 6043, 6091, 6121, 6133, 6143, 6197, 6211, 6221, 6229, 6277, 6301, 6323, 6353, 6359, 6367, 6379, 6389, 6473, 6491, 6529, 6551, 6599, 6673, 6679, 6701, 6763, 6779, 6781, 6791, 6823, 6827, 6841, 6907, 6971, 6983, 6997] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq h7 hY hR hqa
    by_cases hX : q ≤ 5200
    · exact hgt q hq h7 hX hqa
    · rcases hcov q hq (by omega) hY with hr | hk
      · exact hR hr
      · exact gb_killS hP hzP E hpar q hk hqa
  by_cases hy : ∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 7000 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hiff he hpar x4 x5 x6 x7 hK hy x9
    omega
  · have := h2 n h hiff he hpar x4 x5 x6 x7 (fun q hq h7 hY hd => hy ⟨q, hq, h7, hY, hd⟩) x9
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
