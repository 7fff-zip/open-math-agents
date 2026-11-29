import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Exclude the seventeen indices surviving the parent sieve. Since both 3 and q
 divide the binary exponent, the prime roots below divide 2^(6*q)+1. Following
 divisors of p+1 forces a repeated ordinary prime in the unitary balance. -/

namespace SeventeenIndices

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

-- Lucas certificate format from the team's sole-five sieve.
private theorem lucas_cert (p a : ℕ) (fs : List (ℕ × ℕ))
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

private theorem prime_49459577 : Nat.Prime 49459577 :=
  lucas_cert 49459577 3 [(2, 3), (1061, 1), (5827, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_13371103 : Nat.Prime 13371103 :=
  lucas_cert 13371103 3 [(2, 1), (3, 3), (247613, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_53484413 : Nat.Prime 53484413 :=
  lucas_cert 53484413 2 [(2, 2), (13371103, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · norm_num
        · exact prime_13371103)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_1283625913 : Nat.Prime 1283625913 :=
  lucas_cert 1283625913 5 [(2, 3), (3, 1), (53484413, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_53484413)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_110366155999741 : Nat.Prime 110366155999741 :=
  lucas_cert 110366155999741 10 [(2, 2), (3, 1), (5, 1), (1433, 1), (1283625913, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact prime_1283625913)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_136992911173 : Nat.Prime 136992911173 :=
  lucas_cert 136992911173 6 [(2, 2), (3, 1), (13, 1), (67, 1), (1723, 1), (7607, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_4162689217 : Nat.Prime 4162689217 :=
  lucas_cert 4162689217 13 [(2, 6), (3, 2), (7, 1), (593, 1), (1741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_248496682129 : Nat.Prime 248496682129 :=
  lucas_cert 248496682129 7 [(2, 4), (3, 1), (37, 1), (89, 1), (827, 1), (1901, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_45092093 : Nat.Prime 45092093 :=
  lucas_cert 45092093 3 [(2, 2), (17, 2), (19, 1), (2053, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_169664753 : Nat.Prime 169664753 :=
  lucas_cert 169664753 3 [(2, 4), (2087, 1), (5081, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_37098812857 : Nat.Prime 37098812857 :=
  lucas_cert 37098812857 5 [(2, 3), (3, 1), (7, 1), (2129, 1), (103723, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_18549406429 : Nat.Prime 18549406429 :=
  lucas_cert 18549406429 6 [(2, 2), (3, 1), (7, 1), (2129, 1), (103723, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_8289324853 : Nat.Prime 8289324853 :=
  lucas_cert 8289324853 5 [(2, 2), (3, 1), (29, 1), (449, 1), (53051, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_1974544095881427344059729 : Nat.Prime 1974544095881427344059729 :=
  lucas_cert 1974544095881427344059729 7 [(2, 4), (3, 1), (2267, 1), (2381, 1), (919381, 1), (8289324853, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact prime_8289324853)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_10003945456513 : Nat.Prime 10003945456513 :=
  lucas_cert 10003945456513 5 [(2, 7), (3, 2), (7, 1), (31, 1), (59, 1), (263, 1), (2579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_25669713977 : Nat.Prime 25669713977 :=
  lucas_cert 25669713977 3 [(2, 3), (241, 1), (2699, 1), (4933, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_346636009 : Nat.Prime 346636009 :=
  lucas_cert 346636009 7 [(2, 3), (3, 2), (1697, 1), (2837, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_164097961 : Nat.Prime 164097961 :=
  lucas_cert 164097961 19 [(2, 3), (3, 1), (5, 1), (13, 1), (37, 1), (2843, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_100371133477 : Nat.Prime 100371133477 :=
  lucas_cert 100371133477 5 [(2, 2), (3, 5), (3217, 1), (32099, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_860772989 : Nat.Prime 860772989 :=
  lucas_cert 860772989 3 [(2, 2), (3257, 1), (66071, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_126354146533 : Nat.Prime 126354146533 :=
  lucas_cert 126354146533 5 [(2, 2), (3, 1), (41, 1), (43, 1), (1777, 1), (3361, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_139423082437 : Nat.Prime 139423082437 :=
  lucas_cert 139423082437 6 [(2, 2), (3, 3), (11, 1), (587, 1), (199931, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_2509615483867 : Nat.Prime 2509615483867 :=
  lucas_cert 2509615483867 3 [(2, 1), (3, 2), (139423082437, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_139423082437)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

private theorem prime_662682348938885191909 : Nat.Prime 662682348938885191909 :=
  lucas_cert 662682348938885191909 6 [(2, 2), (3, 1), (43, 1), (151, 1), (3389, 1), (2509615483867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact prime_2509615483867)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem excludeIndices : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn core he ha _ _ known _ _ _ _ sieve witness
  obtain ⟨q, hq, lo, hi, hd⟩ := witness
  have mem : q ∈ ([1061, 1433, 1723, 1741, 1901, 2053, 2087, 2129, 2267, 2579, 2699, 2837, 2843, 3217, 3257, 3361, 3389] : List ℕ) := by
    by_contra h
    exact sieve q hq lo hi h hd
  obtain ⟨ordinary, _, balance⟩ := setup hn core
  rw [he] at balance
  obtain ⟨child, root, unique, disjoint, _, square, _, _⟩ := facts ordinary (hK5 4) balance
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  have away {r : ℕ} (h : r ≠ 5) : r ∉ ({5} : Finset ℕ) := by simpa using h
  have both : 3*q ∣ padicValNat 2 n := by
    have hcop : Nat.Coprime 3 q := (Nat.coprime_primes (by decide) hq).mpr (by omega)
    exact hcop.mul_dvd_of_dvd_of_dvd (by omega) hd
  have oddq : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  have period := mod_of_dvd_two_mod_four both (show (3*q)%2=1 by omega) (show padicValNat 2 n % 4 = 2 by omega)
  have divides : 2^(6*q)+1 ∣ 2^padicValNat 2 n+1 := by
    simpa only [← Nat.mul_assoc] using tpd period
  -- Split the power into blocks so each numerical exponent is small.
  have blocks : (2:ℕ)^(6*q) = (2^128)^((6*q)/128) * 2^((6*q)%128) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have start (r : ℕ) (hr : r.Prime) (h : 5 < r)
      (d : r ∣ (2^128)^((6*q)/128) * 2^((6*q)%128) + 1) : r ∈ P :=
    root r hr (by omega) (away (by omega)) ((blocks ▸ d : r ∣ 2^(6*q)+1).trans divides)
  have step (r : ℕ) (hr : r.Prime) (h : 5 < r) {p : ℕ} (hp : p ∈ P) (d : r ∣ p+1) : r ∈ P :=
    child r hr (by omega) (away (by omega)) p hp d
  have member {p : ℕ} (hp : p.Prime) (h : 5 < p) (d : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨hp, d, hn.2.ne'⟩⟩, away (by omega)⟩
  have m13 : 13 ∈ P := member (by decide) (by decide) (known 13 (by decide))
  have m157 : 157 ∈ P := member (by norm_num) (by decide) (known 157 (by decide))
  have seven {p : ℕ} (hp : p ∈ P) (ne : p ≠ 13) (d : 7 ∣ p+1) : False :=
    ne (unique 7 (by decide) (by decide) (away (by decide)) p hp 13 m13 d (by decide))
  have seventyNine {p : ℕ} (hp : p ∈ P) (ne : p ≠ 157) (d : 79 ∣ p+1) : False :=
    ne (unique 79 (by decide) (by decide) (away (by decide)) p hp 157 m157 d (by decide))
  have thirteen {p : ℕ} (hp : p ∈ P) (d : 13 ∣ p+1) : False :=
    disjoint 13 (by decide) (by decide) (away (by decide))
      ((show 13 ∣ 2^6+1 by decide).trans (tpd (d := 6) ha)) p hp d
  have twice (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) (h5 : r ≠ 5) {p : ℕ} (hp : p ∈ P) (d : r*r ∣ p+1) : False :=
    square r hr h2 (away h5) p hp d
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 1061
    have h0 := start 49459577 prime_49459577 (by decide) (by decide)
    exact seven h0 (by decide) (by decide)
  · -- q = 1433
    have h0 := start 110366155999741 prime_110366155999741 (by decide) (by decide)
    exact twice 19 (by decide) (by decide) (by decide) h0 (by decide)
  · -- q = 1723
    have h0 := start 136992911173 prime_136992911173 (by decide) (by decide)
    exact seven h0 (by decide) (by decide)
  · -- q = 1741
    have h0 := start 4162689217 prime_4162689217 (by decide) (by decide)
    have h1 := step 53 (by norm_num) (by decide) h0 (by decide)
    exact twice 3 (by decide) (by decide) (by decide) h1 (by decide)
  · -- q = 1901
    have h0 := start 248496682129 prime_248496682129 (by decide) (by decide)
    have h1 := step 17 (by norm_num) (by decide) h0 (by decide)
    exact twice 3 (by decide) (by decide) (by decide) h1 (by decide)
  · -- q = 2053
    have h0 := start 45092093 prime_45092093 (by decide) (by decide)
    exact seventyNine h0 (by decide) (by decide)
  · -- q = 2087
    have h0 := start 169664753 prime_169664753 (by decide) (by decide)
    exact twice 7 (by decide) (by decide) (by decide) h0 (by decide)
  · -- q = 2129
    have h0 := start 37098812857 prime_37098812857 (by decide) (by decide)
    have h1 := step 18549406429 prime_18549406429 (by decide) h0 (by decide)
    have h2 := step 167 (by norm_num) (by decide) h1 (by decide)
    exact seven h2 (by decide) (by decide)
  · -- q = 2267
    have h0 := start 1974544095881427344059729 prime_1974544095881427344059729 (by decide) (by decide)
    exact seven h0 (by decide) (by decide)
  · -- q = 2579
    have h0 := start 10003945456513 prime_10003945456513 (by decide) (by decide)
    have h1 := step 2729 (by norm_num) (by decide) h0 (by decide)
    exact thirteen h1 (by decide)
  · -- q = 2699
    have h0 := start 25669713977 prime_25669713977 (by decide) (by decide)
    exact twice 3 (by decide) (by decide) (by decide) h0 (by decide)
  · -- q = 2837
    have h0 := start 346636009 prime_346636009 (by decide) (by decide)
    exact seven h0 (by decide) (by decide)
  · -- q = 2843
    have h0 := start 164097961 prime_164097961 (by decide) (by decide)
    exact twice 7 (by decide) (by decide) (by decide) h0 (by decide)
  · -- q = 3217
    have h0 := start 100371133477 prime_100371133477 (by decide) (by decide)
    exact seven h0 (by decide) (by decide)
  · -- q = 3257
    have h0 := start 860772989 prime_860772989 (by decide) (by decide)
    exact seven h0 (by decide) (by decide)
  · -- q = 3361
    have h0 := start 126354146533 prime_126354146533 (by decide) (by decide)
    exact seven h0 (by decide) (by decide)
  · -- q = 3389
    have h0 := start 662682348938885191909 prime_662682348938885191909 (by decide) (by decide)
    exact seven h0 (by decide) (by decide)

end SeventeenIndices

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := SeventeenIndices.excludeIndices
