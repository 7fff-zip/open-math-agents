import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2.R1.H2.R1 (5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the parent's conditions, and no prime 7..7400 divides a) by extending the prime sieve on a
-- from 7400 to 9400: of the 223 primes q in (7400, 9400], 106 are shown not to divide a.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p.
--
-- PROVED BELOW, no hypothesis needed:
--   kill lemmas, one for each of the 106 primes q: the chain starts at a prime r of 2^(2q) + 1 (a = 2 mod 4, an odd multiple of 2q),
--     taken from the known factorizations (factordb) and re-checked by divisibility in Lean (kernel arithmetic),
--     or at the forced primes of the kernel; odd primes other than the repeated one of p + 1 for a simple p are
--     simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (62), a prime with two
--     sources (41), or the 5-adic budget (3).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (lucas_cert, from Mathlib lucas_primality).
--   gb_v<i>, gb_cov: kernel computations that every prime in (7400, 9400] is killed or in R (trial division by
--     2..93 rules out composite numbers).
--
-- R = the 117 primes in (7400, 9400] left open: 7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849.
-- H1 (OPEN): the parent conditions with the sieve extended to 9400 (no prime 7..9400 outside R divides a), and some prime 7..9400 (necessarily in R) divides a.
-- H2 (OPEN): the parent conditions with the bound raised: no prime 7..9400 divides a.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1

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
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 9400 → q ∉ ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 9400 ∧ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the sieve bound raised to 9400.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 9400 → ¬ q ∣ padicValNat 2 n) →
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
theorem pr_7492004640673243 : Nat.Prime 7492004640673243 :=
  lucas_cert 7492004640673243 2 [(2, 1), (3, 1), (101, 1), (139, 1), (24223, 1), (3671831, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_177756321017244494979049 : Nat.Prime 177756321017244494979049 :=
  lucas_cert 177756321017244494979049 23 [(2, 3), (3, 1), (7, 1), (19, 1), (7433, 1), (7492004640673243, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_7492004640673243)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_13944481921 : Nat.Prime 13944481921 :=
  lucas_cert 13944481921 7 [(2, 7), (3, 2), (5, 1), (2420917, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1103956744721729 : Nat.Prime 1103956744721729 :=
  lucas_cert 1103956744721729 3 [(2, 6), (1237, 1), (13944481921, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_13944481921)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_30661077572907206891828461249 : Nat.Prime 30661077572907206891828461249 :=
  lucas_cert 30661077572907206891828461249 7 [(2, 6), (3, 1), (281, 1), (7433, 1), (69257, 1), (1103956744721729, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1103956744721729)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1870045961589385823 : Nat.Prime 1870045961589385823 :=
  lucas_cert 1870045961589385823 5 [(2, 1), (11, 1), (31, 1), (48589081, 1), (56432491, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1792611098411892534841217 : Nat.Prime 1792611098411892534841217 :=
  lucas_cert 1792611098411892534841217 3 [(2, 7), (7489, 1), (1870045961589385823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_1870045961589385823)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1325133617 : Nat.Prime 1325133617 :=
  lucas_cert 1325133617 3 [(2, 4), (7489, 1), (11059, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7358768701 : Nat.Prime 7358768701 :=
  lucas_cert 7358768701 10 [(2, 2), (3, 1), (5, 2), (3271, 1), (7499, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4153566397 : Nat.Prime 4153566397 :=
  lucas_cert 4153566397 13 [(2, 2), (3, 1), (7, 1), (49447219, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_96428503547 : Nat.Prime 96428503547 :=
  lucas_cert 96428503547 2 [(2, 1), (881, 1), (6883, 1), (7951, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_801044384091629020319 : Nat.Prime 801044384091629020319 :=
  lucas_cert 801044384091629020319 7 [(2, 1), (4153566397, 1), (96428503547, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · exact pr_4153566397
        · exact pr_96428503547)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5766750562851000982437293761 : Nat.Prime 5766750562851000982437293761 :=
  lucas_cert 5766750562851000982437293761 23 [(2, 6), (3, 1), (5, 1), (7499, 1), (801044384091629020319, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_801044384091629020319)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_596061121 : Nat.Prime 596061121 :=
  lucas_cert 596061121 7 [(2, 6), (3, 1), (5, 1), (37, 1), (97, 1), (173, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_372175847916810649 : Nat.Prime 372175847916810649 :=
  lucas_cert 372175847916810649 7 [(2, 3), (3, 1), (3461, 1), (7517, 1), (596061121, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_596061121)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3068585706013 : Nat.Prime 3068585706013 :=
  lucas_cert 3068585706013 17 [(2, 2), (3, 1), (503, 1), (7529, 1), (67523, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2569316905955985121 : Nat.Prime 2569316905955985121 :=
  lucas_cert 2569316905955985121 11 [(2, 5), (3, 2), (5, 1), (13, 1), (7529, 1), (15139, 1), (1204141, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2051496389 : Nat.Prime 2051496389 :=
  lucas_cert 2051496389 2 [(2, 2), (5503, 1), (93199, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_133179518528264249 : Nat.Prime 133179518528264249 :=
  lucas_cert 133179518528264249 3 [(2, 3), (1069, 1), (7591, 1), (2051496389, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2051496389)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_235704169633 : Nat.Prime 235704169633 :=
  lucas_cert 235704169633 15 [(2, 5), (3, 1), (7691, 1), (319237, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1997492963 : Nat.Prime 1997492963 :=
  lucas_cert 1997492963 2 [(2, 1), (17, 1), (58749793, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_993717077 : Nat.Prime 993717077 :=
  lucas_cert 993717077 2 [(2, 2), (11, 1), (1033, 1), (21863, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_83884512582722597909 : Nat.Prime 83884512582722597909 :=
  lucas_cert 83884512582722597909 3 [(2, 2), (317, 1), (7699, 1), (8647, 1), (993717077, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_993717077)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_173198297 : Nat.Prime 173198297 :=
  lucas_cert 173198297 3 [(2, 3), (2791, 1), (7757, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_135606348416153 : Nat.Prime 135606348416153 :=
  lucas_cert 135606348416153 3 [(2, 3), (647, 1), (7759, 1), (3376603, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_294407497 : Nat.Prime 294407497 :=
  lucas_cert 294407497 7 [(2, 3), (3, 2), (17, 1), (31, 1), (7759, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1585726567177 : Nat.Prime 1585726567177 :=
  lucas_cert 1585726567177 5 [(2, 3), (3, 1), (41, 1), (53, 1), (191, 1), (159193, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_12901344492426697841 : Nat.Prime 12901344492426697841 :=
  lucas_cert 12901344492426697841 3 [(2, 4), (5, 1), (13, 1), (7823, 1), (1585726567177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1585726567177)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_14740526082701 : Nat.Prime 14740526082701 :=
  lucas_cert 14740526082701 3 [(2, 2), (5, 2), (11, 1), (1103, 1), (1553, 1), (7823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_26384897608780675717 : Nat.Prime 26384897608780675717 :=
  lucas_cert 26384897608780675717 6 [(2, 2), (3, 2), (5737, 1), (7873, 1), (19141, 1), (847741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_248566613 : Nat.Prime 248566613 :=
  lucas_cert 248566613 3 [(2, 2), (7, 3), (23, 1), (7877, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_117137666077 : Nat.Prime 117137666077 :=
  lucas_cert 117137666077 5 [(2, 2), (3, 1), (7901, 1), (1235473, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_496004976989 : Nat.Prime 496004976989 :=
  lucas_cert 496004976989 3 [(2, 2), (31, 1), (7949, 1), (503213, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_170592973 : Nat.Prime 170592973 :=
  lucas_cert 170592973 6 [(2, 2), (3, 1), (11, 1), (1292371, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_66595762720206977 : Nat.Prime 66595762720206977 :=
  lucas_cert 66595762720206977 3 [(2, 7), (383, 1), (7963, 1), (170592973, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_170592973)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1502857788373 : Nat.Prime 1502857788373 :=
  lucas_cert 1502857788373 2 [(2, 2), (3, 2), (17, 1), (10903, 1), (225227, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_836557347848490947233 : Nat.Prime 836557347848490947233 :=
  lucas_cert 836557347848490947233 5 [(2, 5), (3, 2), (239, 1), (8087, 1), (1502857788373, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1502857788373)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_418278673924245473617 : Nat.Prime 418278673924245473617 :=
  lucas_cert 418278673924245473617 5 [(2, 4), (3, 2), (239, 1), (8087, 1), (1502857788373, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1502857788373)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_47669303636627489145773 : Nat.Prime 47669303636627489145773 :=
  lucas_cert 47669303636627489145773 3 [(2, 2), (17, 1), (31, 1), (109, 1), (8089, 1), (517499, 1), (49560691, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2817086955137573 : Nat.Prime 2817086955137573 :=
  lucas_cert 2817086955137573 2 [(2, 2), (13, 1), (47, 1), (227, 1), (1279, 1), (3970111, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_549196736077980131497 : Nat.Prime 549196736077980131497 :=
  lucas_cert 549196736077980131497 5 [(2, 3), (3, 1), (8123, 1), (2817086955137573, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_2817086955137573)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_32244044745288737 : Nat.Prime 32244044745288737 :=
  lucas_cert 32244044745288737 3 [(2, 5), (19, 1), (101, 1), (109, 1), (347, 1), (1699, 1), (8171, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2761094992526189749 : Nat.Prime 2761094992526189749 :=
  lucas_cert 2761094992526189749 7 [(2, 2), (3, 2), (11, 1), (13, 1), (43, 1), (127, 1), (8191, 1), (11990401, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_190420344312151 : Nat.Prime 190420344312151 :=
  lucas_cert 190420344312151 13 [(2, 1), (3, 1), (5, 2), (19, 2), (4073, 1), (863377, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_11044379970104759 : Nat.Prime 11044379970104759 :=
  lucas_cert 11044379970104759 11 [(2, 1), (29, 1), (190420344312151, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_190420344312151)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_36720597635101 : Nat.Prime 36720597635101 :=
  lucas_cert 36720597635101 6 [(2, 2), (3, 2), (5, 2), (269, 1), (1279, 1), (118589, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_45874601978360058089 : Nat.Prime 45874601978360058089 :=
  lucas_cert 45874601978360058089 3 [(2, 3), (19, 1), (8219, 1), (36720597635101, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_36720597635101)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_410237173289 : Nat.Prime 410237173289 :=
  lucas_cert 410237173289 3 [(2, 3), (8221, 1), (6237641, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_85692776381 : Nat.Prime 85692776381 :=
  lucas_cert 85692776381 3 [(2, 2), (5, 1), (8231, 1), (520549, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1420564447 : Nat.Prime 1420564447 :=
  lucas_cert 1420564447 3 [(2, 1), (3, 3), (7, 1), (3758107, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_643532197699583999921 : Nat.Prime 643532197699583999921 :=
  lucas_cert 643532197699583999921 3 [(2, 4), (5, 1), (367, 1), (1861, 1), (8291, 1), (1420564447, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1420564447)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_18139716986603557133 : Nat.Prime 18139716986603557133 :=
  lucas_cert 18139716986603557133 3 [(2, 2), (53, 1), (8291, 1), (396119, 1), (26053259, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1426928513 : Nat.Prime 1426928513 :=
  lucas_cert 1426928513 3 [(2, 7), (31, 1), (43, 1), (8363, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_290798237 : Nat.Prime 290798237 :=
  lucas_cert 290798237 3 [(2, 2), (8363, 1), (8693, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_957334913 : Nat.Prime 957334913 :=
  lucas_cert 957334913 3 [(2, 7), (19, 1), (41, 1), (9601, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_44524789031547953 : Nat.Prime 44524789031547953 :=
  lucas_cert 44524789031547953 3 [(2, 4), (347, 1), (8377, 1), (957334913, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_957334913)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_160437281 : Nat.Prime 160437281 :=
  lucas_cert 160437281 3 [(2, 5), (5, 1), (29, 1), (71, 1), (487, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_132411973539088193 : Nat.Prime 132411973539088193 :=
  lucas_cert 132411973539088193 3 [(2, 6), (1531, 1), (8423, 1), (160437281, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_160437281)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_11034867810881 : Nat.Prime 11034867810881 :=
  lucas_cert 11034867810881 3 [(2, 6), (5, 1), (8431, 1), (4090139, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_124824125057 : Nat.Prime 124824125057 :=
  lucas_cert 124824125057 3 [(2, 7), (23, 1), (47, 1), (107, 1), (8431, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3707708956793 : Nat.Prime 3707708956793 :=
  lucas_cert 3707708956793 3 [(2, 3), (8461, 1), (54776459, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5634005557 : Nat.Prime 5634005557 :=
  lucas_cert 5634005557 5 [(2, 2), (3, 1), (131, 1), (421, 1), (8513, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2817002779 : Nat.Prime 2817002779 :=
  lucas_cert 2817002779 2 [(2, 1), (3, 1), (131, 1), (421, 1), (8513, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_39257881121 : Nat.Prime 39257881121 :=
  lucas_cert 39257881121 3 [(2, 5), (5, 1), (463, 1), (529939, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_94229624317943381895097 : Nat.Prime 94229624317943381895097 :=
  lucas_cert 94229624317943381895097 11 [(2, 3), (3, 1), (7, 2), (59, 1), (4057, 1), (8527, 1), (39257881121, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_39257881121)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_47114812158971690947549 : Nat.Prime 47114812158971690947549 :=
  lucas_cert 47114812158971690947549 2 [(2, 2), (3, 1), (7, 2), (59, 1), (4057, 1), (8527, 1), (39257881121, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_39257881121)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_593280698293 : Nat.Prime 593280698293 :=
  lucas_cert 593280698293 2 [(2, 2), (3, 3), (709, 1), (7748011, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_875641967592984077 : Nat.Prime 875641967592984077 :=
  lucas_cert 875641967592984077 3 [(2, 2), (43, 1), (8581, 1), (593280698293, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_593280698293)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_412855189 : Nat.Prime 412855189 :=
  lucas_cert 412855189 6 [(2, 2), (3, 1), (4001, 1), (8599, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_13158410716133 : Nat.Prime 13158410716133 :=
  lucas_cert 13158410716133 3 [(2, 2), (11, 1), (19, 1), (8623, 1), (1825319, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3802109981 : Nat.Prime 3802109981 :=
  lucas_cert 3802109981 3 [(2, 2), (5, 1), (8629, 1), (22031, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_168714209 : Nat.Prime 168714209 :=
  lucas_cert 168714209 3 [(2, 5), (13, 1), (47, 1), (8629, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_22728501874354141637 : Nat.Prime 22728501874354141637 :=
  lucas_cert 22728501874354141637 3 [(2, 2), (37, 1), (8663, 1), (192347, 1), (92162737, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1711714397 : Nat.Prime 1711714397 :=
  lucas_cert 1711714397 2 [(2, 2), (7, 1), (61132657, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4039892463793169 : Nat.Prime 4039892463793169 :=
  lucas_cert 4039892463793169 3 [(2, 4), (17, 1), (8677, 1), (1711714397, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1711714397)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_117652177 : Nat.Prime 117652177 :=
  lucas_cert 117652177 7 [(2, 4), (3, 4), (23, 1), (3947, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3208933380027958613 : Nat.Prime 3208933380027958613 :=
  lucas_cert 3208933380027958613 3 [(2, 2), (23, 1), (79, 1), (431, 1), (8707, 1), (117652177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_117652177)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_577686869 : Nat.Prime 577686869 :=
  lucas_cert 577686869 3 [(2, 2), (11, 1), (19, 1), (79, 1), (8747, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_724581098257 : Nat.Prime 724581098257 :=
  lucas_cert 724581098257 5 [(2, 4), (3, 1), (8761, 1), (1723027, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_243638567 : Nat.Prime 243638567 :=
  lucas_cert 243638567 5 [(2, 1), (157, 1), (775919, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6174771336101 : Nat.Prime 6174771336101 :=
  lucas_cert 6174771336101 3 [(2, 2), (5, 2), (17, 1), (8783, 1), (413551, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_54164660843 : Nat.Prime 54164660843 :=
  lucas_cert 54164660843 5 [(2, 1), (23, 1), (3767, 1), (312581, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1786356992510462917 : Nat.Prime 1786356992510462917 :=
  lucas_cert 1786356992510462917 5 [(2, 2), (3, 3), (137, 1), (277, 1), (2833, 1), (8803, 1), (17477, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6409578707621 : Nat.Prime 6409578707621 :=
  lucas_cert 6409578707621 3 [(2, 2), (5, 1), (11, 1), (8821, 1), (3302851, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_48802190117 : Nat.Prime 48802190117 :=
  lucas_cert 48802190117 3 [(2, 2), (8831, 1), (1381559, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_86906946281 : Nat.Prime 86906946281 :=
  lucas_cert 86906946281 3 [(2, 3), (5, 1), (7, 1), (11, 1), (31, 1), (103, 1), (8837, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2797440721 : Nat.Prime 2797440721 :=
  lucas_cert 2797440721 7 [(2, 4), (3, 1), (5, 1), (1319, 1), (8837, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7155877621 : Nat.Prime 7155877621 :=
  lucas_cert 7155877621 6 [(2, 2), (3, 1), (5, 1), (103, 1), (131, 1), (8839, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_337781321 : Nat.Prime 337781321 :=
  lucas_cert 337781321 3 [(2, 3), (5, 1), (953, 1), (8861, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_85153882907 : Nat.Prime 85153882907 :=
  lucas_cert 85153882907 2 [(2, 1), (45013, 1), (945881, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3020237918945477 : Nat.Prime 3020237918945477 :=
  lucas_cert 3020237918945477 3 [(2, 2), (8867, 1), (85153882907, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_85153882907)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2459237016617 : Nat.Prime 2459237016617 :=
  lucas_cert 2459237016617 3 [(2, 3), (719, 1), (8887, 1), (48109, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_9991264236901 : Nat.Prime 9991264236901 :=
  lucas_cert 9991264236901 6 [(2, 2), (3, 1), (5, 2), (17, 1), (181, 1), (1213, 1), (8923, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2083325298286602053 : Nat.Prime 2083325298286602053 :=
  lucas_cert 2083325298286602053 3 [(2, 2), (113, 1), (7219, 1), (8923, 1), (71553473, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_67189519881636845029 : Nat.Prime 67189519881636845029 :=
  lucas_cert 67189519881636845029 10 [(2, 2), (3, 1), (7, 1), (23, 1), (8929, 1), (171697, 1), (22684483, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_133803521 : Nat.Prime 133803521 :=
  lucas_cert 133803521 6 [(2, 9), (5, 1), (52267, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_54076594409 : Nat.Prime 54076594409 :=
  lucas_cert 54076594409 3 [(2, 3), (29, 1), (97, 1), (269, 1), (8933, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4120753969 : Nat.Prime 4120753969 :=
  lucas_cert 4120753969 13 [(2, 4), (3, 2), (23, 1), (139, 1), (8951, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_412075397 : Nat.Prime 412075397 :=
  lucas_cert 412075397 2 [(2, 2), (103, 1), (1000183, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1559311037 : Nat.Prime 1559311037 :=
  lucas_cert 1559311037 3 [(2, 2), (23, 1), (31, 1), (61, 1), (8963, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_842772803075223182549 : Nat.Prime 842772803075223182549 :=
  lucas_cert 842772803075223182549 3 [(2, 2), (17, 1), (311, 1), (8969, 1), (2072117, 1), (2144287, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_147270447881 : Nat.Prime 147270447881 :=
  lucas_cert 147270447881 3 [(2, 3), (5, 1), (97, 1), (4231, 1), (8971, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_35938220693 : Nat.Prime 35938220693 :=
  lucas_cert 35938220693 5 [(2, 2), (11, 1), (103, 1), (881, 1), (9001, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_18939832193 : Nat.Prime 18939832193 :=
  lucas_cert 18939832193 3 [(2, 7), (17, 1), (967, 1), (9001, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_98836738635281 : Nat.Prime 98836738635281 :=
  lucas_cert 98836738635281 3 [(2, 4), (5, 1), (59, 1), (131, 1), (9007, 1), (17747, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_160898836330299469 : Nat.Prime 160898836330299469 :=
  lucas_cert 160898836330299469 6 [(2, 2), (3, 1), (83, 1), (9029, 1), (26437, 1), (676771, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_29826649126708277 : Nat.Prime 29826649126708277 :=
  lucas_cert 29826649126708277 3 [(2, 2), (19, 1), (23, 1), (79, 1), (1889, 1), (9041, 1), (12647, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_7454053363 : Nat.Prime 7454053363 :=
  lucas_cert 7454053363 3 [(2, 1), (3, 1), (7, 4), (19, 1), (113, 1), (241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_382392937521901 : Nat.Prime 382392937521901 :=
  lucas_cert 382392937521901 2 [(2, 2), (3, 3), (5, 2), (19, 1), (7454053363, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_7454053363)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_83952531853 : Nat.Prime 83952531853 :=
  lucas_cert 83952531853 6 [(2, 2), (3, 1), (7, 1), (19, 1), (5813, 1), (9049, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_3049574870619113 : Nat.Prime 3049574870619113 :=
  lucas_cert 3049574870619113 3 [(2, 3), (11, 1), (127, 1), (193, 1), (9049, 1), (156241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_155928833 : Nat.Prime 155928833 :=
  lucas_cert 155928833 3 [(2, 8), (67, 1), (9091, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4316933897 : Nat.Prime 4316933897 :=
  lucas_cert 4316933897 3 [(2, 3), (11, 1), (17, 1), (317, 1), (9103, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_5026638979 : Nat.Prime 5026638979 :=
  lucas_cert 5026638979 2 [(2, 1), (3, 3), (179, 1), (433, 1), (1201, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_6525199203946518312707275277 : Nat.Prime 6525199203946518312707275277 :=
  lucas_cert 6525199203946518312707275277 3 [(2, 2), (107, 1), (9109, 1), (58699, 1), (5672453, 1), (5026638979, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_5026638979)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_108061697 : Nat.Prime 108061697 :=
  lucas_cert 108061697 3 [(2, 10), (105529, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_78675496163525342749150829 : Nat.Prime 78675496163525342749150829 :=
  lucas_cert 78675496163525342749150829 3 [(2, 2), (29, 1), (2549, 1), (5059, 1), (9127, 1), (53327, 1), (108061697, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact pr_108061697)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_247796557 : Nat.Prime 247796557 :=
  lucas_cert 247796557 5 [(2, 2), (3, 1), (7, 1), (17, 1), (19, 1), (9133, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_137225566936788442337 : Nat.Prime 137225566936788442337 :=
  lucas_cert 137225566936788442337 5 [(2, 5), (7, 1), (41, 1), (9161, 1), (164377, 1), (9922457, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_134226221 : Nat.Prime 134226221 :=
  lucas_cert 134226221 3 [(2, 2), (5, 1), (17, 1), (43, 1), (9181, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_169432393900280317 : Nat.Prime 169432393900280317 :=
  lucas_cert 169432393900280317 5 [(2, 2), (3, 1), (13, 1), (257, 1), (347, 1), (9199, 1), (1323941, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_2641927153 : Nat.Prime 2641927153 :=
  lucas_cert 2641927153 5 [(2, 4), (3, 1), (47, 1), (127, 1), (9221, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_26428231757 : Nat.Prime 26428231757 :=
  lucas_cert 26428231757 3 [(2, 2), (17, 1), (73, 1), (577, 1), (9227, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1670888651 : Nat.Prime 1670888651 :=
  lucas_cert 1670888651 2 [(2, 1), (5, 2), (29, 1), (1152337, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_4490845776454712813 : Nat.Prime 4490845776454712813 :=
  lucas_cert 4490845776454712813 3 [(2, 2), (9239, 1), (72727, 1), (1670888651, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact pr_1670888651)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_1506270411651053 : Nat.Prime 1506270411651053 :=
  lucas_cert 1506270411651053 3 [(2, 2), (2437, 1), (9241, 1), (16721239, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_10606270793 : Nat.Prime 10606270793 :=
  lucas_cert 10606270793 3 [(2, 3), (13, 1), (47, 1), (2169859, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_763651497097 : Nat.Prime 763651497097 :=
  lucas_cert 763651497097 5 [(2, 3), (3, 2), (10606270793, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_10606270793)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_904847604304246913 : Nat.Prime 904847604304246913 :=
  lucas_cert 904847604304246913 3 [(2, 7), (9257, 1), (763651497097, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact pr_763651497097)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_122821877 : Nat.Prime 122821877 :=
  lucas_cert 122821877 3 [(2, 2), (31, 1), (107, 1), (9257, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_131475647833 : Nat.Prime 131475647833 :=
  lucas_cert 131475647833 5 [(2, 3), (3, 1), (271, 1), (2179, 1), (9277, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_116346617 : Nat.Prime 116346617 :=
  lucas_cert 116346617 3 [(2, 3), (1567, 1), (9281, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_319855049 : Nat.Prime 319855049 :=
  lucas_cert 319855049 3 [(2, 3), (59, 1), (73, 1), (9283, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_953307548466761 : Nat.Prime 953307548466761 :=
  lucas_cert 953307548466761 7 [(2, 3), (5, 1), (37, 1), (47, 1), (443, 1), (3329, 1), (9293, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_727734309593 : Nat.Prime 727734309593 :=
  lucas_cert 727734309593 3 [(2, 3), (19, 1), (677, 1), (761, 1), (9293, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_23441546897 : Nat.Prime 23441546897 :=
  lucas_cert 23441546897 3 [(2, 4), (9337, 1), (156913, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_156173243612453 : Nat.Prime 156173243612453 :=
  lucas_cert 156173243612453 3 [(2, 2), (11, 1), (43, 1), (9341, 1), (8836741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_63634612421 : Nat.Prime 63634612421 :=
  lucas_cert 63634612421 3 [(2, 2), (5, 1), (29, 1), (9343, 1), (11743, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_331430273 : Nat.Prime 331430273 :=
  lucas_cert 331430273 3 [(2, 7), (71, 1), (36469, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_10605768737 : Nat.Prime 10605768737 :=
  lucas_cert 10605768737 3 [(2, 5), (331430273, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · norm_num
        · exact pr_331430273)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_12857129212469 : Nat.Prime 12857129212469 :=
  lucas_cert 12857129212469 3 [(2, 2), (31, 1), (821, 1), (9371, 1), (13477, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_294212753 : Nat.Prime 294212753 :=
  lucas_cert 294212753 3 [(2, 4), (37, 1), (53, 1), (9377, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem pr_826370810400389 : Nat.Prime 826370810400389 :=
  lucas_cert 826370810400389 3 [(2, 2), (11, 1), (373, 1), (647, 1), (8287, 1), (9391, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7433 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7433) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7433) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g177756321017244494979049 : 177756321017244494979049 ∈ P := S2 177756321017244494979049 pr_177756321017244494979049 (by norm_num) (hnz (by norm_num)) (R 177756321017244494979049 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g30661077572907206891828461249 : 30661077572907206891828461249 ∈ P := S2 30661077572907206891828461249 pr_30661077572907206891828461249 (by norm_num) (hnz (by norm_num)) (R 30661077572907206891828461249 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g177756321017244494979049 (by simp) (show 5 ^ 2 ∣ 177756321017244494979049 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g30661077572907206891828461249 (by simp) (show 5 ^ 4 ∣ 30661077572907206891828461249 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b2.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 7)).trans b2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7489 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7489) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7489) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1792611098411892534841217 : 1792611098411892534841217 ∈ P := S2 1792611098411892534841217 pr_1792611098411892534841217 (by norm_num) (hnz (by norm_num)) (R 1792611098411892534841217 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1325133617 : 1325133617 ∈ P := S2 1325133617 pr_1325133617 (by norm_num) (hnz (by norm_num)) (R 1325133617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1325133617 g1325133617 1792611098411892534841217 g1792611098411892534841217 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7499 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7499) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7499) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7358768701 : 7358768701 ∈ P := S2 7358768701 pr_7358768701 (by norm_num) (hnz (by norm_num)) (R 7358768701 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g2501281 : 2501281 ∈ P := S1 2501281 (by norm_num) (by norm_num) (hnz (by norm_num)) 7358768701 g7358768701 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g5766750562851000982437293761 : 5766750562851000982437293761 ∈ P := S2 5766750562851000982437293761 pr_5766750562851000982437293761 (by norm_num) (hnz (by norm_num)) (R 5766750562851000982437293761 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 5766750562851000982437293761 g5766750562851000982437293761 2501281 g2501281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7517 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7517) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7517) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g372175847916810649 : 372175847916810649 ∈ P := S2 372175847916810649 pr_372175847916810649 (by norm_num) (hnz (by norm_num)) (R 372175847916810649 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g2531 : 2531 ∈ P := S1 2531 (by norm_num) (by norm_num) (hnz (by norm_num)) 372175847916810649 g372175847916810649 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 372175847916810649 g372175847916810649 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 2531 g2531 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7529 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7529) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7529) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3068585706013 : 3068585706013 ∈ P := S2 3068585706013 pr_3068585706013 (by norm_num) (hnz (by norm_num)) (R 3068585706013 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 3068585706013 g3068585706013 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2569316905955985121 : 2569316905955985121 ∈ P := S2 2569316905955985121 pr_2569316905955985121 (by norm_num) (hnz (by norm_num)) (R 2569316905955985121 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2569316905955985121 g2569316905955985121 223 g223 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7591 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7591) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7591) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g133179518528264249 : 133179518528264249 ∈ P := S2 133179518528264249 pr_133179518528264249 (by norm_num) (hnz (by norm_num)) (R 133179518528264249 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 133179518528264249 g133179518528264249 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7691 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7691) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7691) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g235704169633 : 235704169633 ∈ P := S2 235704169633 pr_235704169633 (by norm_num) (hnz (by norm_num)) (R 235704169633 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1997492963 : 1997492963 ∈ P := S1 1997492963 pr_1997492963 (by norm_num) (hnz (by norm_num)) 235704169633 g235704169633 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 235704169633 g235704169633 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 1997492963 g1997492963 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7699 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7699) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7699) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g83884512582722597909 : 83884512582722597909 ∈ P := S2 83884512582722597909 pr_83884512582722597909 (by norm_num) (hnz (by norm_num)) (R 83884512582722597909 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 83884512582722597909 g83884512582722597909 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 83884512582722597909 g83884512582722597909 1013 g1013 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7757 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7757) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7757) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g173198297 : 173198297 ∈ P := S2 173198297 pr_173198297 (by norm_num) (hnz (by norm_num)) (R 173198297 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 173198297 g173198297 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7759 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7759) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7759) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g135606348416153 : 135606348416153 ∈ P := S2 135606348416153 pr_135606348416153 (by norm_num) (hnz (by norm_num)) (R 135606348416153 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g294407497 : 294407497 ∈ P := S2 294407497 pr_294407497 (by norm_num) (hnz (by norm_num)) (R 294407497 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 294407497 g294407497 135606348416153 g135606348416153 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7823 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7823) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7823) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12901344492426697841 : 12901344492426697841 ∈ P := S2 12901344492426697841 pr_12901344492426697841 (by norm_num) (hnz (by norm_num)) (R 12901344492426697841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g14740526082701 : 14740526082701 ∈ P := S2 14740526082701 pr_14740526082701 (by norm_num) (hnz (by norm_num)) (R 14740526082701 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14740526082701 g14740526082701 12901344492426697841 g12901344492426697841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7873 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7873) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7873) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26384897608780675717 : 26384897608780675717 ∈ P := S2 26384897608780675717 pr_26384897608780675717 (by norm_num) (hnz (by norm_num)) (R 26384897608780675717 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 26384897608780675717 g26384897608780675717 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 26384897608780675717 g26384897608780675717 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 307 g307 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7877) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7877) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g248566613 : 248566613 ∈ P := S2 248566613 pr_248566613 (by norm_num) (hnz (by norm_num)) (R 248566613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g41427769 : 41427769 ∈ P := S1 41427769 (by norm_num) (by norm_num) (hnz (by norm_num)) 248566613 g248566613 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g15287 : 15287 ∈ P := S1 15287 (by norm_num) (by norm_num) (hnz (by norm_num)) 41427769 g41427769 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 248566613 g248566613 15287 g15287 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7901 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7901) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7901) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g117137666077 : 117137666077 ∈ P := S2 117137666077 pr_117137666077 (by norm_num) (hnz (by norm_num)) (R 117137666077 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1434491 : 1434491 ∈ P := S1 1434491 (by norm_num) (by norm_num) (hnz (by norm_num)) 117137666077 g117137666077 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1434491 g1434491 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7949 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7949) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7949) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g496004976989 : 496004976989 ∈ P := S2 496004976989 pr_496004976989 (by norm_num) (hnz (by norm_num)) (R 496004976989 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 496004976989 g496004976989 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q7963 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7963) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 7963) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g66595762720206977 : 66595762720206977 ∈ P := S2 66595762720206977 pr_66595762720206977 (by norm_num) (hnz (by norm_num)) (R 66595762720206977 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g52014317 : 52014317 ∈ P := S2 52014317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52014317 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52014317 g52014317 66595762720206977 g66595762720206977 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8087) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8087) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g836557347848490947233 : 836557347848490947233 ∈ P := S2 836557347848490947233 pr_836557347848490947233 (by norm_num) (hnz (by norm_num)) (R 836557347848490947233 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g418278673924245473617 : 418278673924245473617 ∈ P := S1 418278673924245473617 pr_418278673924245473617 (by norm_num) (hnz (by norm_num)) 836557347848490947233 g836557347848490947233 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz (by norm_num)) 418278673924245473617 g418278673924245473617 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 418278673924245473617 g418278673924245473617 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 61 g61 743 g743 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8089 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8089) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8089) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47669303636627489145773 : 47669303636627489145773 ∈ P := S2 47669303636627489145773 pr_47669303636627489145773 (by norm_num) (hnz (by norm_num)) (R 47669303636627489145773 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47669303636627489145773 g47669303636627489145773 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8123 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8123) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8123) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g549196736077980131497 : 549196736077980131497 ∈ P := S2 549196736077980131497 pr_549196736077980131497 (by norm_num) (hnz (by norm_num)) (R 549196736077980131497 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 549196736077980131497 g549196736077980131497 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8171 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8171) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8171) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32244044745288737 : 32244044745288737 ∈ P := S2 32244044745288737 pr_32244044745288737 (by norm_num) (hnz (by norm_num)) (R 32244044745288737 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11807 : 11807 ∈ P := S1 11807 (by norm_num) (by norm_num) (hnz (by norm_num)) 32244044745288737 g32244044745288737 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11807 g11807 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8191 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8191) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8191) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2761094992526189749 : 2761094992526189749 ∈ P := S2 2761094992526189749 pr_2761094992526189749 (by norm_num) (hnz (by norm_num)) (R 2761094992526189749 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11044379970104759 : 11044379970104759 ∈ P := S1 11044379970104759 pr_11044379970104759 (by norm_num) (hnz (by norm_num)) 2761094992526189749 g2761094992526189749 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11044379970104759 g11044379970104759 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8219 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8219) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8219) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g45874601978360058089 : 45874601978360058089 ∈ P := S2 45874601978360058089 pr_45874601978360058089 (by norm_num) (hnz (by norm_num)) (R 45874601978360058089 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45874601978360058089 g45874601978360058089 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8221 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8221) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8221) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g410237173289 : 410237173289 ∈ P := S2 410237173289 pr_410237173289 (by norm_num) (hnz (by norm_num)) (R 410237173289 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 410237173289 g410237173289 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8231 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8231) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8231) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g85692776381 : 85692776381 ∈ P := S2 85692776381 pr_85692776381 (by norm_num) (hnz (by norm_num)) (R 85692776381 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 85692776381 g85692776381 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8291 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8291) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8291) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g643532197699583999921 : 643532197699583999921 ∈ P := S2 643532197699583999921 pr_643532197699583999921 (by norm_num) (hnz (by norm_num)) (R 643532197699583999921 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g18139716986603557133 : 18139716986603557133 ∈ P := S2 18139716986603557133 pr_18139716986603557133 (by norm_num) (hnz (by norm_num)) (R 18139716986603557133 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18139716986603557133 g18139716986603557133 643532197699583999921 g643532197699583999921 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8363 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8363) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8363) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1426928513 : 1426928513 ∈ P := S2 1426928513 pr_1426928513 (by norm_num) (hnz (by norm_num)) (R 1426928513 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g290798237 : 290798237 ∈ P := S2 290798237 pr_290798237 (by norm_num) (hnz (by norm_num)) (R 290798237 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 290798237 g290798237 1426928513 g1426928513 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8377 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8377) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8377) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g44524789031547953 : 44524789031547953 ∈ P := S2 44524789031547953 pr_44524789031547953 (by norm_num) (hnz (by norm_num)) (R 44524789031547953 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 44524789031547953 g44524789031547953 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8423) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8423) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g132411973539088193 : 132411973539088193 ∈ P := S2 132411973539088193 pr_132411973539088193 (by norm_num) (hnz (by norm_num)) (R 132411973539088193 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 132411973539088193 g132411973539088193 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8431 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8431) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8431) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11034867810881 : 11034867810881 ∈ P := S2 11034867810881 pr_11034867810881 (by norm_num) (hnz (by norm_num)) (R 11034867810881 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g124824125057 : 124824125057 ∈ P := S2 124824125057 pr_124824125057 (by norm_num) (hnz (by norm_num)) (R 124824125057 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 124824125057 g124824125057 11034867810881 g11034867810881 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8461 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8461) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8461) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3707708956793 : 3707708956793 ∈ P := S2 3707708956793 pr_3707708956793 (by norm_num) (hnz (by norm_num)) (R 3707708956793 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3707708956793 g3707708956793 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8513 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8513) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8513) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5634005557 : 5634005557 ∈ P := S2 5634005557 pr_5634005557 (by norm_num) (hnz (by norm_num)) (R 5634005557 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g2817002779 : 2817002779 ∈ P := S1 2817002779 pr_2817002779 (by norm_num) (hnz (by norm_num)) 5634005557 g5634005557 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g1021561 : 1021561 ∈ P := S2 1021561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1021561 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g6997 : 6997 ∈ P := S1 6997 (by norm_num) (by norm_num) (hnz (by norm_num)) 1021561 g1021561 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g3499 : 3499 ∈ P := S1 3499 (by norm_num) (by norm_num) (hnz (by norm_num)) 6997 g6997 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g2817002779 (by simp) (show 5 ^ 1 ∣ 2817002779 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g3499 (by simp) (show 5 ^ 3 ∣ 3499 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b2.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8527 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8527) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8527) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g94229624317943381895097 : 94229624317943381895097 ∈ P := S2 94229624317943381895097 pr_94229624317943381895097 (by norm_num) (hnz (by norm_num)) (R 94229624317943381895097 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g47114812158971690947549 : 47114812158971690947549 ∈ P := S1 47114812158971690947549 pr_47114812158971690947549 (by norm_num) (hnz (by norm_num)) 94229624317943381895097 g94229624317943381895097 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 47114812158971690947549 g47114812158971690947549 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8581 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8581) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8581) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g875641967592984077 : 875641967592984077 ∈ P := S2 875641967592984077 pr_875641967592984077 (by norm_num) (hnz (by norm_num)) (R 875641967592984077 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g24071 : 24071 ∈ P := S1 24071 (by norm_num) (by norm_num) (hnz (by norm_num)) 875641967592984077 g875641967592984077 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 875641967592984077 g875641967592984077 24071 g24071 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8599 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8599) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8599) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g412855189 : 412855189 ∈ P := S2 412855189 pr_412855189 (by norm_num) (hnz (by norm_num)) (R 412855189 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g3753229 : 3753229 ∈ P := S1 3753229 (by norm_num) (by norm_num) (hnz (by norm_num)) 412855189 g412855189 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g28871 : 28871 ∈ P := S1 28871 (by norm_num) (by norm_num) (hnz (by norm_num)) 3753229 g3753229 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 28871 g28871 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8623 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8623) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8623) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13158410716133 : 13158410716133 ∈ P := S2 13158410716133 pr_13158410716133 (by norm_num) (hnz (by norm_num)) (R 13158410716133 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13158410716133 g13158410716133 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8629 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8629) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8629) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3802109981 : 3802109981 ∈ P := S2 3802109981 pr_3802109981 (by norm_num) (hnz (by norm_num)) (R 3802109981 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g168714209 : 168714209 ∈ P := S2 168714209 pr_168714209 (by norm_num) (hnz (by norm_num)) (R 168714209 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 168714209 g168714209 3802109981 g3802109981 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8663) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8663) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g22728501874354141637 : 22728501874354141637 ∈ P := S2 22728501874354141637 pr_22728501874354141637 (by norm_num) (hnz (by norm_num)) (R 22728501874354141637 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22728501874354141637 g22728501874354141637 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8677 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8677) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8677) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4039892463793169 : 4039892463793169 ∈ P := S2 4039892463793169 pr_4039892463793169 (by norm_num) (hnz (by norm_num)) (R 4039892463793169 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 4039892463793169 g4039892463793169 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4039892463793169 g4039892463793169 23 g23 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8707 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8707) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8707) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3208933380027958613 : 3208933380027958613 ∈ P := S2 3208933380027958613 pr_3208933380027958613 (by norm_num) (hnz (by norm_num)) (R 3208933380027958613 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3208933380027958613 g3208933380027958613 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8747 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8747) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8747) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g577686869 : 577686869 ∈ P := S2 577686869 pr_577686869 (by norm_num) (hnz (by norm_num)) (R 577686869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 577686869 g577686869 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8761 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8761) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8761) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g724581098257 : 724581098257 ∈ P := S2 724581098257 pr_724581098257 (by norm_num) (hnz (by norm_num)) (R 724581098257 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g243638567 : 243638567 ∈ P := S1 243638567 pr_243638567 (by norm_num) (hnz (by norm_num)) 724581098257 g724581098257 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 243638567 g243638567 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8783 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8783) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8783) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6174771336101 : 6174771336101 ∈ P := S2 6174771336101 pr_6174771336101 (by norm_num) (hnz (by norm_num)) (R 6174771336101 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g54164660843 : 54164660843 ∈ P := S1 54164660843 pr_54164660843 (by norm_num) (hnz (by norm_num)) 6174771336101 g6174771336101 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6174771336101 g6174771336101 54164660843 g54164660843 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8803 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8803) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8803) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1786356992510462917 : 1786356992510462917 ∈ P := S2 1786356992510462917 pr_1786356992510462917 (by norm_num) (hnz (by norm_num)) (R 1786356992510462917 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1786356992510462917 g1786356992510462917 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8821) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8821) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6409578707621 : 6409578707621 ∈ P := S2 6409578707621 pr_6409578707621 (by norm_num) (hnz (by norm_num)) (R 6409578707621 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6409578707621 g6409578707621 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8831) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8831) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g48802190117 : 48802190117 ∈ P := S2 48802190117 pr_48802190117 (by norm_num) (hnz (by norm_num)) (R 48802190117 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 48802190117 g48802190117 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 48802190117 g48802190117 11 g11 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8837 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8837) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8837) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g86906946281 : 86906946281 ∈ P := S2 86906946281 pr_86906946281 (by norm_num) (hnz (by norm_num)) (R 86906946281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g2797440721 : 2797440721 ∈ P := S2 2797440721 pr_2797440721 (by norm_num) (hnz (by norm_num)) (R 2797440721 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 2797440721 g2797440721 86906946281 g86906946281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8839 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8839) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8839) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7155877621 : 7155877621 ∈ P := S2 7155877621 pr_7155877621 (by norm_num) (hnz (by norm_num)) (R 7155877621 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g264113 : 264113 ∈ P := S1 264113 (by norm_num) (by norm_num) (hnz (by norm_num)) 7155877621 g7155877621 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 264113 g264113 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8861 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8861) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8861) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g337781321 : 337781321 ∈ P := S2 337781321 pr_337781321 (by norm_num) (hnz (by norm_num)) (R 337781321 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 337781321 g337781321 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8863 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8863) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8863) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g319069 : 319069 ∈ P := S2 319069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 319069 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g31907 : 31907 ∈ P := S1 31907 (by norm_num) (by norm_num) (hnz (by norm_num)) 319069 g319069 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2659 : 2659 ∈ P := S1 2659 (by norm_num) (by norm_num) (hnz (by norm_num)) 31907 g31907 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2659 g2659 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel))⟩
  have b1 := bud5_cons b0 g319069 (by simp) (show 5 ^ 1 ∣ 319069 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b2 := bud5_cons b1 g2659 (by simp) (show 5 ^ 1 ∣ 2659 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b3 := bud5_cons b2 g79 (by simp) (show 5 ^ 1 ∣ 79 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have b4 := bud5_cons b3 g19 (by simp) (show 5 ^ 1 ∣ 19 + 1 from (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact budget_kernel5 hP h5 E b4.1 ((pow_dvd_pow 5 (by norm_num : 5 ≤ 5)).trans b4.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8867) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8867) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3020237918945477 : 3020237918945477 ∈ P := S2 3020237918945477 pr_3020237918945477 (by norm_num) (hnz (by norm_num)) (R 3020237918945477 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3020237918945477 g3020237918945477 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8887 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8887) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8887) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2459237016617 : 2459237016617 ∈ P := S2 2459237016617 pr_2459237016617 (by norm_num) (hnz (by norm_num)) (R 2459237016617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2459237016617 g2459237016617 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8893 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8893) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8893) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35573 : 35573 ∈ P := S2 35573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35573 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 35573 g35573 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8923 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8923) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8923) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9991264236901 : 9991264236901 ∈ P := S2 9991264236901 pr_9991264236901 (by norm_num) (hnz (by norm_num)) (R 9991264236901 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g303491 : 303491 ∈ P := S1 303491 (by norm_num) (by norm_num) (hnz (by norm_num)) 9991264236901 g9991264236901 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g2083325298286602053 : 2083325298286602053 ∈ P := S2 2083325298286602053 pr_2083325298286602053 (by norm_num) (hnz (by norm_num)) (R 2083325298286602053 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2083325298286602053 g2083325298286602053 303491 g303491 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8929 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8929) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8929) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67189519881636845029 : 67189519881636845029 ∈ P := S2 67189519881636845029 pr_67189519881636845029 (by norm_num) (hnz (by norm_num)) (R 67189519881636845029 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g133803521 : 133803521 ∈ P := S1 133803521 pr_133803521 (by norm_num) (hnz (by norm_num)) 67189519881636845029 g67189519881636845029 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 133803521 g133803521 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8933 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8933) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8933) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54076594409 : 54076594409 ∈ P := S2 54076594409 pr_54076594409 (by norm_num) (hnz (by norm_num)) (R 54076594409 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54076594409 g54076594409 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8941 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8941) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8941) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15342757 : 15342757 ∈ P := S2 15342757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15342757 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 15342757 g15342757 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8951) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8951) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4120753969 : 4120753969 ∈ P := S2 4120753969 pr_4120753969 (by norm_num) (hnz (by norm_num)) (R 4120753969 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g412075397 : 412075397 ∈ P := S1 412075397 pr_412075397 (by norm_num) (hnz (by norm_num)) 4120753969 g4120753969 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 412075397 g412075397 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8963 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8963) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8963) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1559311037 : 1559311037 ∈ P := S2 1559311037 pr_1559311037 (by norm_num) (hnz (by norm_num)) (R 1559311037 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1559311037 g1559311037 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8969 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8969) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8969) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g842772803075223182549 : 842772803075223182549 ∈ P := S2 842772803075223182549 pr_842772803075223182549 (by norm_num) (hnz (by norm_num)) (R 842772803075223182549 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 842772803075223182549 g842772803075223182549 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8971 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8971) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8971) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g147270447881 : 147270447881 ∈ P := S2 147270447881 pr_147270447881 (by norm_num) (hnz (by norm_num)) (R 147270447881 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 147270447881 g147270447881 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q8999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8999) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 8999) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g71993 : 71993 ∈ P := S2 71993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71993 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 71993 g71993 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9001 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9001) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9001) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35938220693 : 35938220693 ∈ P := S2 35938220693 pr_35938220693 (by norm_num) (hnz (by norm_num)) (R 35938220693 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g18939832193 : 18939832193 ∈ P := S2 18939832193 pr_18939832193 (by norm_num) (hnz (by norm_num)) (R 18939832193 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18939832193 g18939832193 35938220693 g35938220693 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9007 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9007) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9007) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g98836738635281 : 98836738635281 ∈ P := S2 98836738635281 pr_98836738635281 (by norm_num) (hnz (by norm_num)) (R 98836738635281 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 98836738635281 g98836738635281 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9011) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9011) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g72089 : 72089 ∈ P := S2 72089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 72089 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 72089 g72089 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9013 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9013) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9013) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g648937 : 648937 ∈ P := S2 648937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 648937 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g324469 : 324469 ∈ P := S1 324469 (by norm_num) (by norm_num) (hnz (by norm_num)) 648937 g648937 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 324469 g324469 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9029 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9029) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9029) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g160898836330299469 : 160898836330299469 ∈ P := S2 160898836330299469 pr_160898836330299469 (by norm_num) (hnz (by norm_num)) (R 160898836330299469 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 160898836330299469 g160898836330299469 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9041 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9041) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9041) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g29826649126708277 : 29826649126708277 ∈ P := S2 29826649126708277 pr_29826649126708277 (by norm_num) (hnz (by norm_num)) (R 29826649126708277 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g382392937521901 : 382392937521901 ∈ P := S1 382392937521901 pr_382392937521901 (by norm_num) (hnz (by norm_num)) 29826649126708277 g29826649126708277 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 382392937521901 g382392937521901 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29826649126708277 g29826649126708277 113 g113 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9043 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9043) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9043) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16856153 : 16856153 ∈ P := S2 16856153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16856153 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16856153 g16856153 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9049 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9049) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9049) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g83952531853 : 83952531853 ∈ P := S2 83952531853 pr_83952531853 (by norm_num) (hnz (by norm_num)) (R 83952531853 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 83952531853 g83952531853 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g3049574870619113 : 3049574870619113 ∈ P := S2 3049574870619113 pr_3049574870619113 (by norm_num) (hnz (by norm_num)) (R 3049574870619113 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3049574870619113 g3049574870619113 47 g47 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9059 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9059) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9059) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g289889 : 289889 ∈ P := S2 289889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 289889 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 289889 g289889 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9067 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9067) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9067) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g36269 : 36269 ∈ P := S2 36269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36269 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 36269 g36269 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9091 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9091) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9091) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g155928833 : 155928833 ∈ P := S2 155928833 pr_155928833 (by norm_num) (hnz (by norm_num)) (R 155928833 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 155928833 g155928833 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9103 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9103) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9103) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4316933897 : 4316933897 ∈ P := S2 4316933897 pr_4316933897 (by norm_num) (hnz (by norm_num)) (R 4316933897 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4316933897 g4316933897 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9109) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9109) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6525199203946518312707275277 : 6525199203946518312707275277 ∈ P := S2 6525199203946518312707275277 pr_6525199203946518312707275277 (by norm_num) (hnz (by norm_num)) (R 6525199203946518312707275277 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6525199203946518312707275277 g6525199203946518312707275277 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9127 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9127) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9127) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g78675496163525342749150829 : 78675496163525342749150829 ∈ P := S2 78675496163525342749150829 pr_78675496163525342749150829 (by norm_num) (hnz (by norm_num)) (R 78675496163525342749150829 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g12741293 : 12741293 ∈ P := S2 12741293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12741293 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12741293 g12741293 78675496163525342749150829 g78675496163525342749150829 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9133 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9133) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9133) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g109597 : 109597 ∈ P := S2 109597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109597 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g54799 : 54799 ∈ P := S1 54799 (by norm_num) (by norm_num) (hnz (by norm_num)) 109597 g109597 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g247796557 : 247796557 ∈ P := S2 247796557 pr_247796557 (by norm_num) (hnz (by norm_num)) (R 247796557 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 247796557 g247796557 54799 g54799 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9137 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9137) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9137) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9283193 : 9283193 ∈ P := S2 9283193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9283193 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9283193 g9283193 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9151 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9151) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9151) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g695477 : 695477 ∈ P := S2 695477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 695477 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g146417 : 146417 ∈ P := S2 146417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 146417 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 146417 g146417 695477 g695477 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9157 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9157) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9157) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g36629 : 36629 ∈ P := S2 36629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36629 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 36629 g36629 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9161 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9161) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9161) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6925717 : 6925717 ∈ P := S2 6925717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6925717 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g653 : 653 ∈ P := S1 653 (by norm_num) (by norm_num) (hnz (by norm_num)) 6925717 g6925717 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g137225566936788442337 : 137225566936788442337 ∈ P := S2 137225566936788442337 pr_137225566936788442337 (by norm_num) (hnz (by norm_num)) (R 137225566936788442337 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 137225566936788442337 g137225566936788442337 653 g653 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9173 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9173) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9173) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g733841 : 733841 ∈ P := S2 733841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 733841 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 733841 g733841 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9181 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9181) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9181) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g134226221 : 134226221 ∈ P := S2 134226221 pr_134226221 (by norm_num) (hnz (by norm_num)) (R 134226221 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 134226221 g134226221 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9187 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9187) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9187) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g36749 : 36749 ∈ P := S2 36749 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36749 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 36749 g36749 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9199 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9199) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9199) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g169432393900280317 : 169432393900280317 ∈ P := S2 169432393900280317 pr_169432393900280317 (by norm_num) (hnz (by norm_num)) (R 169432393900280317 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 169432393900280317 g169432393900280317 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9203 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9203) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9203) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52309853 : 52309853 ∈ P := S2 52309853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52309853 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52309853 g52309853 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9209 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9209) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9209) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g73673 : 73673 ∈ P := S2 73673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 73673 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 73673 g73673 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9221 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9221) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9221) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2641927153 : 2641927153 ∈ P := S2 2641927153 pr_2641927153 (by norm_num) (hnz (by norm_num)) (R 2641927153 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g57433199 : 57433199 ∈ P := S1 57433199 (by norm_num) (by norm_num) (hnz (by norm_num)) 2641927153 g2641927153 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2641927153 g2641927153 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 57433199 g57433199 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9227 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9227) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9227) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26428231757 : 26428231757 ∈ P := S2 26428231757 pr_26428231757 (by norm_num) (hnz (by norm_num)) (R 26428231757 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g2659 : 2659 ∈ P := S1 2659 (by norm_num) (by norm_num) (hnz (by norm_num)) 26428231757 g26428231757 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 26428231757 g26428231757 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 2659 g2659 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9239 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9239) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9239) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4490845776454712813 : 4490845776454712813 ∈ P := S2 4490845776454712813 pr_4490845776454712813 (by norm_num) (hnz (by norm_num)) (R 4490845776454712813 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4490845776454712813 g4490845776454712813 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9241 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9241) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9241) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g40586473 : 40586473 ∈ P := S2 40586473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40586473 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 40586473 g40586473 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g1506270411651053 : 1506270411651053 ∈ P := S2 1506270411651053 pr_1506270411651053 (by norm_num) (hnz (by norm_num)) (R 1506270411651053 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1506270411651053 g1506270411651053 41 g41 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9257 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9257) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9257) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g904847604304246913 : 904847604304246913 ∈ P := S2 904847604304246913 pr_904847604304246913 (by norm_num) (hnz (by norm_num)) (R 904847604304246913 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g122821877 : 122821877 ∈ P := S2 122821877 pr_122821877 (by norm_num) (hnz (by norm_num)) (R 122821877 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 122821877 g122821877 904847604304246913 g904847604304246913 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9277 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9277) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9277) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g131475647833 : 131475647833 ∈ P := S2 131475647833 pr_131475647833 (by norm_num) (hnz (by norm_num)) (R 131475647833 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g36749 : 36749 ∈ P := S1 36749 (by norm_num) (by norm_num) (hnz (by norm_num)) 131475647833 g131475647833 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g26699 : 26699 ∈ P := S1 26699 (by norm_num) (by norm_num) (hnz (by norm_num)) 131475647833 g131475647833 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26699 g26699 36749 g36749 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9281 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9281) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9281) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g116346617 : 116346617 ∈ P := S2 116346617 pr_116346617 (by norm_num) (hnz (by norm_num)) (R 116346617 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 116346617 g116346617 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9283 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9283) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9283) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g319855049 : 319855049 ∈ P := S2 319855049 pr_319855049 (by norm_num) (hnz (by norm_num)) (R 319855049 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 319855049 g319855049 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9293 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9293) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9293) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g953307548466761 : 953307548466761 ∈ P := S2 953307548466761 pr_953307548466761 (by norm_num) (hnz (by norm_num)) (R 953307548466761 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g727734309593 : 727734309593 ∈ P := S2 727734309593 pr_727734309593 (by norm_num) (hnz (by norm_num)) (R 727734309593 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 727734309593 g727734309593 953307548466761 g953307548466761 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9311 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9311) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9311) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5102429 : 5102429 ∈ P := S2 5102429 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5102429 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g74489 : 74489 ∈ P := S2 74489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74489 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 74489 g74489 5102429 g5102429 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9319 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9319) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9319) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37277 : 37277 ∈ P := S2 37277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37277 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37277 g37277 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9323 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9323) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9323) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13947209 : 13947209 ∈ P := S2 13947209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13947209 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13947209 g13947209 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9337 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9337) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9337) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23441546897 : 23441546897 ∈ P := S2 23441546897 pr_23441546897 (by norm_num) (hnz (by norm_num)) (R 23441546897 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23441546897 g23441546897 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9341 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9341) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9341) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g156173243612453 : 156173243612453 ∈ P := S2 156173243612453 pr_156173243612453 (by norm_num) (hnz (by norm_num)) (R 156173243612453 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 156173243612453 g156173243612453 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9343 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9343) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9343) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g63634612421 : 63634612421 ∈ P := S2 63634612421 pr_63634612421 (by norm_num) (hnz (by norm_num)) (R 63634612421 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g10605768737 : 10605768737 ∈ P := S1 10605768737 pr_10605768737 (by norm_num) (hnz (by norm_num)) 63634612421 g63634612421 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 63634612421 g63634612421 10605768737 g10605768737 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9349 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9349) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9349) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3290849 : 3290849 ∈ P := S2 3290849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3290849 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3290849 g3290849 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9371 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9371) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9371) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12857129212469 : 12857129212469 ∈ P := S2 12857129212469 pr_12857129212469 (by norm_num) (hnz (by norm_num)) (R 12857129212469 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g43031633 : 43031633 ∈ P := S2 43031633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43031633 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 43031633 g43031633 12857129212469 g12857129212469 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9377 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9377) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9377) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g294212753 : 294212753 ∈ P := S2 294212753 pr_294212753 (by norm_num) (hnz (by norm_num)) (R 294212753 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 294212753 g294212753 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9391 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9391) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9391) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g826370810400389 : 826370810400389 ∈ P := S2 826370810400389 pr_826370810400389 (by norm_num) (hnz (by norm_num)) (R 826370810400389 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g262949 : 262949 ∈ P := S2 262949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 262949 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 262949 g262949 826370810400389 g826370810400389 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem k_q9397 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9397) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2 * 9397) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2292869 : 2292869 ∈ P := S2 2292869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2292869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g37589 : 37589 ∈ P := S2 37589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37589 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37589 g37589 2292869 g2292869 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([7433, 7489, 7499, 7517, 7529, 7591, 7691, 7699, 7757, 7759, 7823, 7873] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q7433 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7489 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7499 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7517 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7529 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7591 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7691 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7699 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7757 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7759 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7823 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7873 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q7877 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7901 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7949 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q7963 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8087 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8089 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8123 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8171 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8191 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8219 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8221 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8231 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8581, 8599, 8623, 8629] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q8291 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8363 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8377 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8423 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8431 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8461 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8513 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8527 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8581 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8599 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8623 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8629 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839, 8861] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q8663 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8677 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8707 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8747 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8761 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8783 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8803 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8821 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8831 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8837 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8839 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8861 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q8863 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8867 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8887 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8893 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8923 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8929 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8933 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8941 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8951 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8963 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8969 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q8971 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q8999 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9001 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9007 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9011 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9013 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9029 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9041 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9043 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9049 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9059 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9067 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9091 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q9103 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9109 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9127 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9133 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9137 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9151 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9157 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9161 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9173 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9181 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9187 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9199 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q9203 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9209 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9221 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9227 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9239 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9241 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9257 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9277 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9281 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9283 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9293 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9311 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_q9319 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9323 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9337 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9341 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9343 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9349 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9371 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9377 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9391 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))
  · exact k_q9397 hP hzP E (tpd (mod_of_dvd_two_mod_four hqa (by norm_num) hpar))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([7433, 7489, 7499, 7517, 7529, 7591, 7691, 7699, 7757, 7759, 7823, 7873, 7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231, 8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8581, 8599, 8623, 8629, 8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([7433, 7489, 7499, 7517, 7529, 7591, 7691, 7699, 7757, 7759, 7823, 7873] : List ℕ) ++ ([7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231] : List ℕ) ++ ([8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8581, 8599, 8623, 8629] : List ℕ) ++ ([8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839, 8861] : List ℕ) ++ ([8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971] : List ℕ) ++ ([8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091] : List ℕ) ++ ([9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199] : List ℕ) ++ ([9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311] : List ℕ) ++ ([9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with (((((((c0 | c1) | c2) | c3) | c4) | c5) | c6) | c7) | c8
  · exact gbc_0 hP hzP E hpar q c0 hqa
  · exact gbc_1 hP hzP E hpar q c1 hqa
  · exact gbc_2 hP hzP E hpar q c2 hqa
  · exact gbc_3 hP hzP E hpar q c3 hqa
  · exact gbc_4 hP hzP E hpar q c4 hqa
  · exact gbc_5 hP hzP E hpar q c5 hqa
  · exact gbc_6 hP hzP E hpar q c6 hqa
  · exact gbc_7 hP hzP E hpar q c7 hqa
  · exact gbc_8 hP hzP E hpar q c8 hqa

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

theorem gb_v0 : (List.range' 7401 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ).elem k || ([7433, 7489, 7499, 7517, 7529, 7591, 7691, 7699, 7757, 7759, 7823, 7873, 7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231, 8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8581, 8599, 8623, 8629, 8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v1 : (List.range' 7801 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ).elem k || ([7433, 7489, 7499, 7517, 7529, 7591, 7691, 7699, 7757, 7759, 7823, 7873, 7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231, 8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8581, 8599, 8623, 8629, 8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v2 : (List.range' 8201 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ).elem k || ([7433, 7489, 7499, 7517, 7529, 7591, 7691, 7699, 7757, 7759, 7823, 7873, 7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231, 8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8581, 8599, 8623, 8629, 8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v3 : (List.range' 8601 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ).elem k || ([7433, 7489, 7499, 7517, 7529, 7591, 7691, 7699, 7757, 7759, 7823, 7873, 7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231, 8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8581, 8599, 8623, 8629, 8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397] : List ℕ).elem k) = true := by decide +kernel

theorem gb_v4 : (List.range' 9001 400).all (fun k => (List.range' 2 92).any (fun f => k % f == 0) ||
    ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ).elem k || ([7433, 7489, 7499, 7517, 7529, 7591, 7691, 7699, 7757, 7759, 7823, 7873, 7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231, 8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8581, 8599, 8623, 8629, 8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397] : List ℕ).elem k) = true := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 hgt => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  have hcov : ∀ q, q.Prime → 7400 < q → q ≤ 9400 → q ∈ ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ) ∨ q ∈ ([7433, 7489, 7499, 7517, 7529, 7591, 7691, 7699, 7757, 7759, 7823, 7873, 7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231, 8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8581, 8599, 8623, 8629, 8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 7801
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 8201
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 8601
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    by_cases b3 : q < 9001
    · exact gb_cov gb_v3 q hq (by omega) (by omega) b3
    exact gb_cov gb_v4 q hq (by omega) (by omega) (by omega)
  have hK : ∀ q, q.Prime → 7 ≤ q → q ≤ 9400 → q ∉ ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq h7 hY hR hqa
    by_cases hX : q ≤ 7400
    · exact hgt q hq h7 hX hqa
    · rcases hcov q hq (by omega) hY with hr | hk
      · exact hR hr
      · exact gb_killS hP hzP E hpar q hk hqa
  by_cases hy : ∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 9400 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hiff he hpar x4 x5 x6 x7 x8 hK hy 
    omega
  · have := h2 n h hiff he hpar x4 x5 x6 x7 x8 (fun q hq h7 hY hd => hy ⟨q, hq, h7, hY, hd⟩) 
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1
