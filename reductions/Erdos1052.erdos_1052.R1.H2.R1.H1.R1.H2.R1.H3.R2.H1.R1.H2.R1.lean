import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1
-- Credit: @7fff-zip

/-!
# Exponent-divisor congruence and Proth-prime 2-adic valuation sieve for `z = 5, 4 ∣ e`

In `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1.H2` (`4 ∣ e` for
`e = n.factorization 5`, `a = padicValNat 2 n`, and `clean : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1`),
we prove:
1. `Odd a`, `a % 6 = 1`, and **every** prime divisor `d ∣ a` satisfies `d % 6 = 1` (using `2 ^ 6 ≡ 1 (mod 9)`,
   which forces `((2 ^ d + 1) / 3) % 3 = 2` whenever `d % 6 = 5`, producing a prime `q ∣ 2 ^ a + 1` with
   `q ∉ {2, 5}` and `3 ∣ q + 1`).
2. Small `1 mod 6` binary-exponent sieve: `d = 7` is excluded by `a % 14 ≠ 7` with `Odd a`, and every
   `d ∈ {13, 19, 31, 37, 43, 61, 67, 73}` is excluded via Lucas-certified divisors of `2 ^ d + 1`.
   Handling `a = 1` directly (`1 ≤ max 1 ...`), every prime divisor `d ∣ a` satisfies `d % 6 = 1 ∧ 79 ≤ d`,
   hence `79 ≤ a`.
3. Proth-prime 2-adic valuation sieve on `e`: beyond `e % 8 = 4` (`H1`, where `313 ∣ 1 + 5 ^ 4 ∣ 1 + 5 ^ e`
   forces the chain `{79, 157, 313} ⊆ n.primeFactors` and `¬ 313 ∣ q + 1` on simple primes) and
   `v₂(e) ∈ {3, 4, 5}` (already excluded by `d ∈ {8, 16, 32}`), we eliminate all 11 valuation classes
   `v₂(e) ∈ {6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19}` via certified Proth primes of `1 + 5 ^ (2 ^ v)`,
   splitting the remaining space into `H1` (`e % 8 = 4`), `H2` (`e % 2048 = 1024`), `H3` (`e % 8192 = 4096`),
   and `H4` (`e % 32768 = 16384 ∨ 1048576 ∣ e`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 20000 in
private theorem prime_7 : Nat.Prime 7 := by decide
set_option maxRecDepth 20000 in
private theorem prime_11 : Nat.Prime 11 := by decide
set_option maxRecDepth 20000 in
private theorem prime_47 : Nat.Prime 47 := by decide
set_option maxRecDepth 20000 in
private theorem prime_59 : Nat.Prime 59 := by decide
set_option maxRecDepth 20000 in
private theorem prime_79 : Nat.Prime 79 := by decide
set_option maxRecDepth 20000 in
private theorem prime_83 : Nat.Prime 83 := by decide
set_option maxRecDepth 20000 in
private theorem prime_157 : Nat.Prime 157 := by decide
set_option maxRecDepth 20000 in
private theorem prime_257 : Nat.Prime 257 := by decide
set_option maxRecDepth 20000 in
private theorem prime_313 : Nat.Prime 313 := by decide
set_option maxRecDepth 20000 in
private theorem prime_521 : Nat.Prime 521 := by decide
set_option maxRecDepth 20000 in
private theorem prime_683 : Nat.Prime 683 := by decide
set_option maxRecDepth 20000 in
private theorem prime_769 : Nat.Prime 769 := by decide
set_option maxRecDepth 20000 in
private theorem prime_2 : Nat.Prime 2 := by decide
set_option maxRecDepth 20000 in
private theorem prime_3 : Nat.Prime 3 := by decide
set_option maxRecDepth 20000 in
private theorem prime_37 : Nat.Prime 37 := by decide
set_option maxRecDepth 20000 in
private theorem prime_1777 : Nat.Prime 1777 := by
  refine prime_of_cert 1777 5 [2, 2, 2, 2, 3, 37] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_37
set_option maxRecDepth 20000 in
private theorem prime_5 : Nat.Prime 5 := by decide
set_option maxRecDepth 20000 in
private theorem prime_13 : Nat.Prime 13 := by decide
set_option maxRecDepth 20000 in
private theorem prime_2731 : Nat.Prime 2731 := by
  refine prime_of_cert 2731 3 [2, 3, 5, 7, 13] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
set_option maxRecDepth 20000 in
private theorem prime_19 : Nat.Prime 19 := by decide
set_option maxRecDepth 20000 in
private theorem prime_19457 : Nat.Prime 19457 := by
  refine prime_of_cert 19457 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
set_option maxRecDepth 20000 in
private theorem prime_17 : Nat.Prime 17 := by decide
set_option maxRecDepth 20000 in
private theorem prime_43691 : Nat.Prime 43691 := by
  refine prime_of_cert 43691 6 [2, 5, 17, 257] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_257
set_option maxRecDepth 20000 in
private theorem prime_65537 : Nat.Prime 65537 := by
  refine prime_of_cert 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
set_option maxRecDepth 20000 in
private theorem prime_163841 : Nat.Prime 163841 := by
  refine prime_of_cert 163841 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
set_option maxRecDepth 20000 in
private theorem prime_73 : Nat.Prime 73 := by decide
set_option maxRecDepth 20000 in
private theorem prime_174763 : Nat.Prime 174763 := by
  refine prime_of_cert 174763 17 [2, 3, 3, 7, 19, 73] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_73
set_option maxRecDepth 20000 in
private theorem prime_786433 : Nat.Prime 786433 := by
  refine prime_of_cert 786433 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
set_option maxRecDepth 20000 in
private theorem prime_367 : Nat.Prime 367 := by decide
set_option maxRecDepth 20000 in
private theorem prime_1503233 : Nat.Prime 1503233 := by
  refine prime_of_cert 1503233 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 367] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_367
set_option maxRecDepth 20000 in
private theorem prime_1655809 : Nat.Prime 1655809 := by
  refine prime_of_cert 1655809 31 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 11] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_11
set_option maxRecDepth 20000 in
private theorem prime_7340033 : Nat.Prime 7340033 := by
  refine prime_of_cert 7340033 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
set_option maxRecDepth 20000 in
private theorem prime_14155777 : Nat.Prime 14155777 := by
  refine prime_of_cert 14155777 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
set_option maxRecDepth 20000 in
private theorem prime_101 : Nat.Prime 101 := by decide
set_option maxRecDepth 20000 in
private theorem prime_39714817 : Nat.Prime 39714817 := by
  refine prime_of_cert 39714817 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 101] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_101
set_option maxRecDepth 20000 in
private theorem prime_31 : Nat.Prime 31 := by decide
set_option maxRecDepth 20000 in
private theorem prime_151 : Nat.Prime 151 := by decide
set_option maxRecDepth 20000 in
private theorem prime_331 : Nat.Prime 331 := by decide
set_option maxRecDepth 20000 in
private theorem prime_715827883 : Nat.Prime 715827883 := by
  refine prime_of_cert 715827883 5 [2, 3, 7, 11, 31, 151, 331] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_31
  · exact prime_151
  · exact prime_331
set_option maxRecDepth 20000 in
private theorem prime_653 : Nat.Prime 653 := by decide
set_option maxRecDepth 20000 in
private theorem prime_20897 : Nat.Prime 20897 := by
  refine prime_of_cert 20897 3 [2, 2, 2, 2, 2, 653] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_653
set_option maxRecDepth 20000 in
private theorem prime_1824726041 : Nat.Prime 1824726041 := by
  refine prime_of_cert 1824726041 3 [2, 2, 2, 5, 37, 59, 20897] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_59
  · exact prime_20897
set_option maxRecDepth 20000 in
private theorem prime_43 : Nat.Prime 43 := by decide
set_option maxRecDepth 20000 in
private theorem prime_127 : Nat.Prime 127 := by decide
set_option maxRecDepth 20000 in
private theorem prime_337 : Nat.Prime 337 := by decide
set_option maxRecDepth 20000 in
private theorem prime_5419 : Nat.Prime 5419 := by
  refine prime_of_cert 5419 3 [2, 3, 3, 7, 43] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_43
set_option maxRecDepth 20000 in
private theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  refine prime_of_cert 2932031007403 3 [2, 3, 7, 7, 43, 127, 337, 5419] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_43
  · exact prime_127
  · exact prime_337
  · exact prime_5419
set_option maxRecDepth 20000 in
private theorem prime_67 : Nat.Prime 67 := by decide
set_option maxRecDepth 20000 in
private theorem prime_23 : Nat.Prime 23 := by decide
set_option maxRecDepth 20000 in
private theorem prime_89 : Nat.Prime 89 := by decide
set_option maxRecDepth 20000 in
private theorem prime_991 : Nat.Prime 991 := by decide
set_option maxRecDepth 20000 in
private theorem prime_1058389 : Nat.Prime 1058389 := by
  refine prime_of_cert 1058389 2 [2, 2, 3, 89, 991] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_89
  · exact prime_991
set_option maxRecDepth 20000 in
private theorem prime_2385608807 : Nat.Prime 2385608807 := by
  refine prime_of_cert 2385608807 5 [2, 7, 7, 23, 1058389] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_23
  · exact prime_1058389
set_option maxRecDepth 20000 in
private theorem prime_6713103182899 : Nat.Prime 6713103182899 := by
  refine prime_of_cert 6713103182899 19 [2, 3, 7, 67, 2385608807] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_67
  · exact prime_2385608807
set_option maxRecDepth 20000 in
private theorem prime_97 : Nat.Prime 97 := by decide
set_option maxRecDepth 20000 in
private theorem prime_1553 : Nat.Prime 1553 := by
  refine prime_of_cert 1553 3 [2, 2, 2, 2, 97] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_97
set_option maxRecDepth 20000 in
private theorem prime_29 : Nat.Prime 29 := by decide
set_option maxRecDepth 20000 in
private theorem prime_7019 : Nat.Prime 7019 := by
  refine prime_of_cert 7019 2 [2, 11, 11, 29] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_29
set_option maxRecDepth 20000 in
private theorem prime_20846431 : Nat.Prime 20846431 := by
  refine prime_of_cert 20846431 3 [2, 3, 3, 3, 5, 11, 7019] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_7019
set_option maxRecDepth 20000 in
private theorem prime_194247044059 : Nat.Prime 194247044059 := by
  refine prime_of_cert 194247044059 10 [2, 3, 1553, 20846431] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1553
  · exact prime_20846431
set_option maxRecDepth 20000 in
private theorem prime_448979509685267657 : Nat.Prime 448979509685267657 := by
  refine prime_of_cert 448979509685267657 3 [2, 2, 2, 59, 59, 83, 194247044059] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_59
  · exact prime_59
  · exact prime_83
  · exact prime_194247044059
set_option maxRecDepth 20000 in
private theorem prime_41 : Nat.Prime 41 := by decide
set_option maxRecDepth 20000 in
private theorem prime_61 : Nat.Prime 61 := by decide
set_option maxRecDepth 20000 in
private theorem prime_1321 : Nat.Prime 1321 := by
  refine prime_of_cert 1321 13 [2, 2, 2, 3, 5, 11] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
set_option maxRecDepth 20000 in
private theorem prime_768614336404564651 : Nat.Prime 768614336404564651 := by
  refine prime_of_cert 768614336404564651 3 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_31
  · exact prime_41
  · exact prime_61
  · exact prime_151
  · exact prime_331
  · exact prime_1321
set_option maxRecDepth 20000 in
private theorem prime_811 : Nat.Prime 811 := by decide
set_option maxRecDepth 20000 in
private theorem prime_12377 : Nat.Prime 12377 := by
  refine prime_of_cert 12377 6 [2, 2, 2, 7, 13, 17] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_17
set_option maxRecDepth 20000 in
private theorem prime_643 : Nat.Prime 643 := by decide
set_option maxRecDepth 20000 in
private theorem prime_2647 : Nat.Prime 2647 := by
  refine prime_of_cert 2647 3 [2, 3, 3, 3, 7, 7] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
set_option maxRecDepth 20000 in
private theorem prime_408485041 : Nat.Prime 408485041 := by
  refine prime_of_cert 408485041 14 [2, 2, 2, 2, 3, 5, 643, 2647] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_643
  · exact prime_2647
set_option maxRecDepth 20000 in
private theorem prime_1795918038741070627 : Nat.Prime 1795918038741070627 := by
  refine prime_of_cert 1795918038741070627 3 [2, 3, 73, 811, 12377, 408485041] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_811
  · exact prime_12377
  · exact prime_408485041

private theorem exists_prime_dvd_mod3_eq_two : ∀ M : ℕ, M % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 3 = 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    have hM1 : M ≠ 1 := by omega
    let p := M.minFac
    have hp : p.Prime := Nat.minFac_prime hM1
    have hpM : p ∣ M := Nat.minFac_dvd M
    rcases hpM with ⟨k, hk⟩
    have hpm : p % 3 = 1 ∨ p % 3 = 2 := by
      have hnot3 : ¬ 3 ∣ p := by
        rintro ⟨j, hj⟩
        have : M % 3 = 0 := by rw [hk, hj, mul_assoc]; omega
        omega
      omega
    rcases hpm with hp1 | hp2
    · have hk3 : k % 3 = 2 := by
        have hmod : M % 3 = (p % 3 * (k % 3)) % 3 := by
          conv_lhs => rw [hk]
          rw [Nat.mul_mod]
        rw [hp1] at hmod
        omega
      have hklt : k < M := by
        have hp2le := hp.two_le
        have hkpos : 0 < k := by omega
        nlinarith
      obtain ⟨q, hq, hqk, hq2⟩ := ih k hklt hk3
      exact ⟨q, hq, hqk.trans ⟨p, by rw [mul_comm, ← hk]⟩, hq2⟩
    · exact ⟨p, hp, ⟨k, hk⟩, hp2⟩

private theorem two_pow_odd_mod_five : ∀ k : ℕ, 2 ^ (2 * k + 1) % 5 = 2 ∨ 2 ^ (2 * k + 1) % 5 = 3 := by
  intro k
  induction k with
  | zero => left; decide
  | succ j ih =>
    have hstep : 2 ^ (2 * (j + 1) + 1) = 2 ^ (2 * j + 1) * 4 := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
      norm_num
    rw [hstep, Nat.mul_mod]
    rcases ih with h | h <;> omega

private theorem two_pow_add_one_dvd_of_odd {a d : ℕ} (haOdd : Odd a) (hda : d ∣ a) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨t, ht⟩ := hda
  have ht_odd : Odd t := by
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
    obtain ⟨u, hu⟩ := haOdd
    have : a % 2 = 0 := by rw [ht, ← two_mul, ← mul_assoc, mul_comm d 2, mul_assoc]; omega
    omega
  have hpow : (2 ^ d) ^ t + 1 ^ t = 2 ^ a + 1 := by
    rw [one_pow, ← pow_mul, ← ht]
  rw [← hpow]
  exact ht_odd.nat_add_dvd_pow_add_pow (2 ^ d) 1

private theorem prime_dvd_a_mod6_eq_one {a : ℕ} {P : Finset ℕ}
    (haOdd : Odd a) (ha6 : a % 6 = 1)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (d : ℕ) (hd : d.Prime) (hda : d ∣ a) : d % 6 = 1 := by
  have hd2 : d ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hda
    obtain ⟨u, hu⟩ := haOdd
    omega
  have hd3 : d ≠ 3 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hda
    omega
  have hd_cases : d % 6 = 1 ∨ d % 6 = 5 := by
    have hnot2 : ¬ 2 ∣ d := fun h => hd2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hd).mp h).symm
    have hnot3 : ¬ 3 ∣ d := fun h => hd3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp h).symm
    omega
  rcases hd_cases with h1 | h5
  · exact h1
  · exfalso
    have hmod9 : (2 ^ d + 1) % 9 = 6 := by
      rw [show d = 6 * (d / 6) + 5 by omega, pow_add, pow_mul]
      norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    have h3dvd : 3 ∣ 2 ^ d + 1 := by omega
    let M := (2 ^ d + 1) / 3
    have hM_eq : 3 * M = 2 ^ d + 1 := Nat.mul_div_cancel' h3dvd
    have hM3 : M % 3 = 2 := by omega
    obtain ⟨q, hq, hqM, hq2⟩ := exists_prime_dvd_mod3_eq_two M hM3
    have hqd : q ∣ 2 ^ d + 1 := hqM.trans ⟨3, by rw [← hM_eq, mul_comm]⟩
    have hqa : q ∣ 2 ^ a + 1 := hqd.trans (two_pow_add_one_dvd_of_odd haOdd hda)
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      have hpos : 0 < d := by omega
      have hev : (2 ^ d + 1) % 2 = 1 := by
        rw [show d = (d - 1) + 1 by omega, pow_succ]
        omega
      obtain ⟨k, hk⟩ := hqd
      omega
    have hq_ne5 : q ∉ ({5} : Finset ℕ) := by
      intro hmem
      have hq5 : q = 5 := Finset.mem_singleton.mp hmem
      subst hq5
      have hd_odd : d = 2 * (d / 2) + 1 := by omega
      have h5mod := two_pow_odd_mod_five (d / 2)
      rw [← hd_odd] at h5mod
      obtain ⟨k, hk⟩ := hqd
      rcases h5mod with hm | hm <;> omega
    have hqP : q ∈ P := s2 q hq hq_ne2 hq_ne5 hqa
    exact cleanP q hqP (by omega)

private def pow2Mod (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | k + 1 => (2 * pow2Mod q k) % q

private theorem pow2Mod_eq (q d : ℕ) : pow2Mod q d = 2 ^ d % q := by
  induction d with
  | zero => simp [pow2Mod]
  | succ k ih => simp [pow2Mod, ih, pow_succ', Nat.mul_mod]

private theorem dvd_two_pow_add_one {q d : ℕ} (h : (pow2Mod q d + 1) % q = 0) :
    q ∣ 2 ^ d + 1 := by
  rw [pow2Mod_eq, Nat.mod_add_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem obs_a_chain {a d q r : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hdiv : (pow2Mod q d + 1) % q = 0) (hrq : r ∣ q + 1) (h3r : 3 ∣ r + 1) : ¬ d ∣ a := by
  intro hda
  have hqa : q ∣ 2 ^ a + 1 := (dvd_two_pow_add_one hdiv).trans (two_pow_add_one_dvd_of_odd haOdd hda)
  have hqP : q ∈ P := s2 q hq hq2 (fun h => hq5 (Finset.mem_singleton.mp h)) hqa
  have hrP : r ∈ P := s1 r hr hr2 (fun h => hr5 (Finset.mem_singleton.mp h)) q hqP hrq
  exact cleanP r hrP h3r

private theorem obs_a_seven {a d q : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (h13P : 13 ∈ P)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq13 : q ≠ 13)
    (hdiv : (pow2Mod q d + 1) % q = 0) (h7q : 7 ∣ q + 1) : ¬ d ∣ a := by
  intro hda
  have hqa : q ∣ 2 ^ a + 1 := (dvd_two_pow_add_one hdiv).trans (two_pow_add_one_dvd_of_odd haOdd hda)
  have hqP : q ∈ P := s2 q hq hq2 (fun h => hq5 (Finset.mem_singleton.mp h)) hqa
  exact hq13 (s3 7 (by decide) (by decide) (by decide) q hqP 13 h13P h7q (by decide))

set_option maxRecDepth 20000 in
private theorem not_dvd_a_13 {a : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 13 ∣ a :=
  obs_a_chain (q := 2731) (r := 683) haOdd s1 s2 cleanP prime_2731 (by decide) (by decide)
    prime_683 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_19 {a : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 19 ∣ a :=
  obs_a_chain (q := 174763) (r := 43691) haOdd s1 s2 cleanP prime_174763 (by decide) (by decide)
    prime_43691 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_31 {a : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 31 ∣ a :=
  obs_a_chain (q := 715827883) (r := 59) haOdd s1 s2 cleanP prime_715827883 (by decide) (by decide)
    prime_59 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_37 {a : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (h13P : 13 ∈ P) : ¬ 37 ∣ a :=
  obs_a_seven (q := 1777) haOdd s2 s3 h13P prime_1777 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_43 {a : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 43 ∣ a :=
  obs_a_chain (q := 2932031007403) (r := 83) haOdd s1 s2 cleanP prime_2932031007403 (by decide) (by decide)
    prime_83 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_61 {a : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 61 ∣ a :=
  obs_a_chain (q := 768614336404564651) (r := 1824726041) haOdd s1 s2 cleanP prime_768614336404564651 (by decide) (by decide)
    prime_1824726041 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_67 {a : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 67 ∣ a :=
  obs_a_chain (q := 6713103182899) (r := 521) haOdd s1 s2 cleanP prime_6713103182899 (by decide) (by decide)
    prime_521 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_73 {a : ℕ} {P : Finset ℕ} (haOdd : Odd a)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 73 ∣ a :=
  obs_a_chain (q := 1795918038741070627) (r := 448979509685267657) haOdd s1 s2 cleanP prime_1795918038741070627 (by decide) (by decide)
    prime_448979509685267657 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem primes_1mod6_lt_79 :
    ∀ i : Fin 79, (i : ℕ).Prime → (i : ℕ) % 6 = 1 →
      (i : ℕ) = 7 ∨ (i : ℕ) = 13 ∨ (i : ℕ) = 19 ∨ (i : ℕ) = 31 ∨ (i : ℕ) = 37 ∨
      (i : ℕ) = 43 ∨ (i : ℕ) = 61 ∨ (i : ℕ) = 67 ∨ (i : ℕ) = 73 := by
  decide

private theorem not_dvd_a_7 {a : ℕ} (haOdd : Odd a) (h14 : a % 14 ≠ 7) : ¬ 7 ∣ a := by
  rintro ⟨k, rfl⟩
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨u, hu⟩ := haOdd
    omega
  · omega

private def sq5Mod (p : ℕ) : ℕ → ℕ
  | 0 => 5 % p
  | k + 1 => (sq5Mod p k * sq5Mod p k) % p

private theorem sq5Mod_eq (p v : ℕ) : sq5Mod p v = 5 ^ (2 ^ v) % p := by
  induction v with
  | zero => simp [sq5Mod]
  | succ k ih =>
    simp [sq5Mod, ih, pow_succ, pow_mul, Nat.mul_mod]

private theorem dvd_one_add_five_pow_two_pow {p v : ℕ} (h : (1 + sq5Mod p v) % p = 0) :
    p ∣ 1 + 5 ^ (2 ^ v) := by
  rw [sq5Mod_eq, Nat.add_mod_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem five_pow_two_pow_dvd {e v : ℕ} (hev : e % 2 ^ (v + 1) = 2 ^ v) :
    1 + 5 ^ (2 ^ v) ∣ 1 + 5 ^ e := by
  let q := e / 2 ^ (v + 1)
  have he_eq : e = 2 ^ v * (2 * q + 1) := by
    have hdiv : e = 2 ^ (v + 1) * q + e % 2 ^ (v + 1) := (Nat.div_add_mod e (2 ^ (v + 1))).symm
    have h2 : 2 ^ (v + 1) = 2 ^ v * 2 := pow_succ 2 v
    rw [hev, h2] at hdiv
    linarith
  have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
  have hpow : (5 ^ (2 ^ v)) ^ (2 * q + 1) + 1 ^ (2 * q + 1) = 5 ^ e + 1 := by
    rw [one_pow, ← pow_mul, ← he_eq]
  rw [add_comm (1 : ℕ) (5 ^ (2 ^ v)), add_comm (1 : ℕ) (5 ^ e), ← hpow]
  exact hodd.nat_add_dvd_pow_add_pow (5 ^ (2 ^ v)) 1

private theorem obs_e_mod3 {e v p : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hdiv : (1 + sq5Mod p v) % p = 0) (h3p : 3 ∣ p + 1) : e % 2 ^ (v + 1) ≠ 2 ^ v := by
  intro hev
  have hpe : p ∣ 1 + 5 ^ e := (dvd_one_add_five_pow_two_pow hdiv).trans (five_pow_two_pow_dvd hev)
  have hpP : p ∈ P := s7 p hp hp2 (fun h => hp5 (Finset.mem_singleton.mp h)) hpe
  exact cleanP p hpP h3p

private theorem obs_e_seven {e v p : ℕ} {P : Finset ℕ}
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ q ∈ P, ∀ q' ∈ P, c ∣ q + 1 → c ∣ q' + 1 → q = q')
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (h13P : 13 ∈ P)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp13 : p ≠ 13)
    (hdiv : (1 + sq5Mod p v) % p = 0) (h7p : 7 ∣ p + 1) : e % 2 ^ (v + 1) ≠ 2 ^ v := by
  intro hev
  have hpe : p ∣ 1 + 5 ^ e := (dvd_one_add_five_pow_two_pow hdiv).trans (five_pow_two_pow_dvd hev)
  have hpP : p ∈ P := s7 p hp hp2 (fun h => hp5 (Finset.mem_singleton.mp h)) hpe
  exact hp13 (s3 7 (by decide) (by decide) (by decide) p hpP 13 h13P h7p (by decide))

private theorem obs_e_chain {e v p r : ℕ} {P : Finset ℕ}
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ q ∈ P, c ∣ q + 1 → c ∈ P)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hdiv : (1 + sq5Mod p v) % p = 0) (hrp : r ∣ p + 1) (h3r : 3 ∣ r + 1) : e % 2 ^ (v + 1) ≠ 2 ^ v := by
  intro hev
  have hpe : p ∣ 1 + 5 ^ e := (dvd_one_add_five_pow_two_pow hdiv).trans (five_pow_two_pow_dvd hev)
  have hpP : p ∈ P := s7 p hp hp2 (fun h => hp5 (Finset.mem_singleton.mp h)) hpe
  have hrP : r ∈ P := s1 r hr hr2 (fun h => hr5 (Finset.mem_singleton.mp h)) p hpP hrp
  exact cleanP r hrP h3r

private theorem not_e_v6 {e : ℕ} {P : Finset ℕ}
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ q ∈ P, ∀ q' ∈ P, c ∣ q + 1 → c ∣ q' + 1 → q = q')
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (h13P : 13 ∈ P) : e % 128 ≠ 64 :=
  obs_e_seven (v := 6) (p := 769) s3 s7 h13P prime_769 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v7 {e : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1) : e % 256 ≠ 128 :=
  obs_e_mod3 (v := 7) (p := 257) s7 cleanP prime_257 (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v8 {e : ℕ} {P : Finset ℕ}
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ q ∈ P, c ∣ q + 1 → c ∈ P)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1) : e % 512 ≠ 256 :=
  obs_e_chain (v := 8) (p := 1655809) (r := 47) s1 s7 cleanP prime_1655809 (by decide) (by decide)
    prime_47 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v9 {e : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1) : e % 1024 ≠ 512 :=
  obs_e_mod3 (v := 9) (p := 19457) s7 cleanP prime_19457 (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v11 {e : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1) : e % 4096 ≠ 2048 :=
  obs_e_mod3 (v := 11) (p := 1503233) s7 cleanP prime_1503233 (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v13 {e : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1) : e % 16384 ≠ 8192 :=
  obs_e_mod3 (v := 13) (p := 163841) s7 cleanP prime_163841 (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v15 {e : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1) : e % 65536 ≠ 32768 :=
  obs_e_mod3 (v := 15) (p := 65537) s7 cleanP prime_65537 (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v16 {e : ℕ} {P : Finset ℕ}
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ q ∈ P, c ∣ q + 1 → c ∈ P)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1) : e % 131072 ≠ 65536 :=
  obs_e_chain (v := 16) (p := 39714817) (r := 11) s1 s7 cleanP prime_39714817 (by decide) (by decide)
    prime_11 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v17 {e : ℕ} {P : Finset ℕ}
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ q ∈ P, c ∣ q + 1 → c ∈ P)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1) : e % 262144 ≠ 131072 :=
  obs_e_chain (v := 17) (p := 786433) (r := 11) s1 s7 cleanP prime_786433 (by decide) (by decide)
    prime_11 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v18 {e : ℕ} {P : Finset ℕ}
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ q ∈ P, ∀ q' ∈ P, c ∣ q + 1 → c ∣ q' + 1 → q = q')
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (h13P : 13 ∈ P) : e % 524288 ≠ 262144 :=
  obs_e_seven (v := 18) (p := 14155777) s3 s7 h13P prime_14155777 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem not_e_v19 {e : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1) : e % 1048576 ≠ 524288 :=
  obs_e_mod3 (v := 19) (p := 7340033) s7 cleanP prime_7340033 (by decide) (by decide) (by decide) (by decide)

private theorem three_hundred_thirteen_dvd_of_mod8 {e : ℕ} (he8 : e % 8 = 4) :
    313 ∣ 1 + 5 ^ e := by
  have hdvd : 1 + 5 ^ (2 ^ 2) ∣ 1 + 5 ^ e := five_pow_two_pow_dvd (v := 2) he8
  exact (show 313 ∣ 1 + 5 ^ (2 ^ 2) by decide).trans hdvd

private theorem step_mod_double {e m : ℕ} (hpos : 0 < m) (hm : m ∣ e) (hne : e % (2 * m) ≠ m) :
    (2 * m) ∣ e := by
  obtain ⟨k, rfl⟩ := hm
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨j, by ring⟩
  · exfalso
    apply hne
    rw [show m * (2 * j + 1) = (2 * m) * j + m by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem e_valuation_cases {e : ℕ}
    (hd4 : 4 ∣ e)
    (h8 : e % 16 ≠ 8) (h16 : e % 32 ≠ 16) (h32 : e % 64 ≠ 32)
    (hv6 : e % 128 ≠ 64) (hv7 : e % 256 ≠ 128) (hv8 : e % 512 ≠ 256) (hv9 : e % 1024 ≠ 512)
    (hv11 : e % 4096 ≠ 2048) (hv13 : e % 16384 ≠ 8192) (hv15 : e % 65536 ≠ 32768)
    (hv16 : e % 131072 ≠ 65536) (hv17 : e % 262144 ≠ 131072)
    (hv18 : e % 524288 ≠ 262144) (hv19 : e % 1048576 ≠ 524288) :
    e % 8 = 4 ∨ e % 2048 = 1024 ∨ e % 8192 = 4096 ∨ (e % 32768 = 16384 ∨ 1048576 ∣ e) := by
  by_cases he8 : e % 8 = 4
  · exact Or.inl he8
  have hd8 : 8 ∣ e := step_mod_double (by decide) hd4 he8
  have hd16 : 16 ∣ e := step_mod_double (by decide) hd8 h8
  have hd32 : 32 ∣ e := step_mod_double (by decide) hd16 h16
  have hd64 : 64 ∣ e := step_mod_double (by decide) hd32 h32
  have hd128 : 128 ∣ e := step_mod_double (by decide) hd64 hv6
  have hd256 : 256 ∣ e := step_mod_double (by decide) hd128 hv7
  have hd512 : 512 ∣ e := step_mod_double (by decide) hd256 hv8
  have hd1024 : 1024 ∣ e := step_mod_double (by decide) hd512 hv9
  by_cases he2048 : e % 2048 = 1024
  · exact Or.inr (Or.inl he2048)
  have hd2048 : 2048 ∣ e := step_mod_double (by decide) hd1024 he2048
  have hd4096 : 4096 ∣ e := step_mod_double (by decide) hd2048 hv11
  by_cases he8192 : e % 8192 = 4096
  · exact Or.inr (Or.inr (Or.inl he8192))
  have hd8192 : 8192 ∣ e := step_mod_double (by decide) hd4096 he8192
  have hd16384 : 16384 ∣ e := step_mod_double (by decide) hd8192 hv13
  by_cases he32768 : e % 32768 = 16384
  · exact Or.inr (Or.inr (Or.inr (Or.inl he32768)))
  have hd32768 : 32768 ∣ e := step_mod_double (by decide) hd16384 he32768
  have hd65536 : 65536 ∣ e := step_mod_double (by decide) hd32768 hv15
  have hd131072 : 131072 ∣ e := step_mod_double (by decide) hd65536 hv16
  have hd262144 : 262144 ∣ e := step_mod_double (by decide) hd131072 hv17
  have hd524288 : 524288 ∣ e := step_mod_double (by decide) hd262144 hv18
  have hd1048576 : 1048576 ∣ e := step_mod_double (by decide) hd524288 hv19
  exact Or.inr (Or.inr (Or.inr (Or.inr hd1048576)))

private theorem not_mem_five {c : ℕ} (h : c ≠ 5) : c ∉ ({5} : Finset ℕ) :=
  fun hm => h (Finset.mem_singleton.mp hm)

private theorem odd_of_or_odd_four_dvd {a e : ℕ} (ho : Odd a ∨ Odd e) (hd4 : 4 ∣ e) : Odd a := by
  rcases ho with ha | ⟨u, hu⟩
  · exact ha
  · exfalso
    obtain ⟨k, hk⟩ := hd4
    omega

private theorem mod6_eq_one_of_odd {a : ℕ} (haOdd : Odd a) (h6 : a % 6 ≠ 3) (h6' : a % 6 ≠ 5) :
    a % 6 = 1 := by
  obtain ⟨u, hu⟩ := haOdd
  omega

private theorem a_ge_79_of_minFac {a : ℕ} (ha1 : ¬ a ≤ 1)
    (hd_props : ∀ d : ℕ, d.Prime → d ∣ a → d % 6 = 1 ∧ 79 ≤ d) : 79 ≤ a := by
  have hne1 : a ≠ 1 := by omega
  have hne0 : a ≠ 0 := by omega
  have hm_prime : a.minFac.Prime := Nat.minFac_prime hne1
  have hm_dvd : a.minFac ∣ a := Nat.minFac_dvd a
  exact (hd_props a.minFac hm_prime hm_dvd).2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hm_dvd)

private theorem filter_8_16_32 {e : ℕ}
    (hfilter : ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      e % (2 * d) ≠ d) :
    e % 16 ≠ 8 ∧ e % 32 ≠ 16 ∧ e % 64 ≠ 32 :=
  ⟨hfilter 8 (by simp), hfilter 16 (by simp), hfilter 32 (by simp)⟩

private theorem mem_13_of_core {S : Finset ℕ} (core : ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ S) :
    13 ∈ S :=
  core (by simp)

private theorem extend_core8 {S : Finset ℕ}
    (core : ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ S)
    (h79 : 79 ∈ S) (h157 : 157 ∈ S) (h313 : 313 ∈ S) :
    ({3, 7, 13, 19, 31, 79, 157, 313} : Finset ℕ) ⊆ S := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core (by simp)
  · exact core (by simp)
  · exact core (by simp)
  · exact core (by simp)
  · exact core (by simp)
  · exact h79
  · exact h157
  · exact h313

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    79 ≤ padicValNat 2 n →
    Odd (padicValNat 2 n) →
    padicValNat 2 n % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 6 = 1 ∧ 79 ≤ d) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    ({3, 7, 13, 19, 31, 79, 157, 313} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 313 ∣ q + 1) →
    n.factorization 5 % 8 = 4 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    79 ≤ padicValNat 2 n →
    Odd (padicValNat 2 n) →
    padicValNat 2 n % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 6 = 1 ∧ 79 ≤ d) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    n.factorization 5 % 2048 = 1024 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    79 ≤ padicValNat 2 n →
    Odd (padicValNat 2 n) →
    padicValNat 2 n % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 6 = 1 ∧ 79 ≤ d) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    n.factorization 5 % 8192 = 4096 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    79 ≤ padicValNat 2 n →
    Odd (padicValNat 2 n) →
    padicValNat 2 n % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 6 = 1 ∧ 79 ≤ d) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (n.factorization 5 % 32768 = 16384 ∨ 1048576 ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

section
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max 1 (max (max A1 A2) (max A3 A4)), ?_⟩
  intro n hn hrepeat he _ hfilter h6 h6' _ h14 _ ho core clean hd4
  by_cases ha1 : padicValNat 2 n ≤ 1
  · exact ha1.trans (Nat.le_max_left _ _)
  have haOdd : Odd (padicValNat 2 n) := odd_of_or_odd_four_dvd ho hd4
  have ha6 : padicValNat 2 n % 6 = 1 := mod6_eq_one_of_odd haOdd h6 h6'
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({5} : Finset ℕ))
  have memP (q : ℕ) : q ∈ P ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 := by
    simp [P, and_assoc, and_left_comm, and_comm]
  obtain ⟨hp, _, balance⟩ := setup hn hrepeat
  obtain ⟨s1, s2, s3, _, _, _, s7, s8⟩ := facts hp (hK5 (n.factorization 5)) balance
  have cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1 := by
    intro q hq
    exact clean q ((memP q).mp hq).1 ((memP q).mp hq).2.1 ((memP q).mp hq).2.2
  have h13P : 13 ∈ P := (memP 13).mpr ⟨mem_13_of_core core, by decide, by decide⟩
  have hd_props : ∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 6 = 1 ∧ 79 ≤ d := by
    intro d hd hda
    have hd6 : d % 6 = 1 := prime_dvd_a_mod6_eq_one haOdd ha6 s2 cleanP d hd hda
    refine ⟨hd6, ?_⟩
    by_contra! hlt
    rcases primes_1mod6_lt_79 ⟨d, hlt⟩ hd hd6 with h | h | h | h | h | h | h | h | h <;>
      change d = _ at h <;> subst h
    · exact not_dvd_a_7 haOdd h14 hda
    · exact not_dvd_a_13 haOdd s1 s2 cleanP hda
    · exact not_dvd_a_19 haOdd s1 s2 cleanP hda
    · exact not_dvd_a_31 haOdd s1 s2 cleanP hda
    · exact not_dvd_a_37 haOdd s2 s3 h13P hda
    · exact not_dvd_a_43 haOdd s1 s2 cleanP hda
    · exact not_dvd_a_61 haOdd s1 s2 cleanP hda
    · exact not_dvd_a_67 haOdd s1 s2 cleanP hda
    · exact not_dvd_a_73 haOdd s1 s2 cleanP hda
  have ha79 : 79 ≤ padicValNat 2 n := a_ge_79_of_minFac ha1 hd_props
  obtain ⟨h8, h16, h32⟩ := filter_8_16_32 hfilter
  have hsplit := e_valuation_cases hd4 h8 h16 h32
    (not_e_v6 s3 s7 h13P) (not_e_v7 s7 cleanP) (not_e_v8 s1 s7 cleanP) (not_e_v9 s7 cleanP)
    (not_e_v11 s7 cleanP) (not_e_v13 s7 cleanP) (not_e_v15 s7 cleanP)
    (not_e_v16 s1 s7 cleanP) (not_e_v17 s1 s7 cleanP)
    (not_e_v18 s3 s7 h13P) (not_e_v19 s7 cleanP)
  rcases hsplit with he8 | he10 | he12 | he14
  · have h313_dvd : 313 ∣ 1 + 5 ^ n.factorization 5 := three_hundred_thirteen_dvd_of_mod8 he8
    have h313P : 313 ∈ P := s7 313 prime_313 (by decide) (not_mem_five (by decide)) h313_dvd
    have h157P : 157 ∈ P := s1 157 prime_157 (by decide) (not_mem_five (by decide)) 313 h313P (by decide)
    have h79P : 79 ∈ P := s1 79 prime_79 (by decide) (not_mem_five (by decide)) 157 h157P (by decide)
    have core8 := extend_core8 core ((memP 79).mp h79P).1 ((memP 157).mp h157P).1 ((memP 313).mp h313P).1
    have no313 : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 313 ∣ q + 1 := by
      intro q hq h2 h5'
      exact s8 313 prime_313 (by decide) (not_mem_five (by decide)) h313_dvd q ((memP q).mpr ⟨hq, h2, h5'⟩)
    have hb := hA1 n hn hrepeat he hfilter ha79 haOdd ha6 hd_props clean core8 no313 he8
    exact hb.trans ((le_max_left A1 A2).trans ((le_max_left _ _).trans (Nat.le_max_right 1 _)))
  · have hb := hA2 n hn hrepeat he hfilter ha79 haOdd ha6 hd_props clean core he10
    exact hb.trans ((le_max_right A1 A2).trans ((le_max_left _ _).trans (Nat.le_max_right 1 _)))
  · have hb := hA3 n hn hrepeat he hfilter ha79 haOdd ha6 hd_props clean core he12
    exact hb.trans ((le_max_left A3 A4).trans ((le_max_right _ _).trans (Nat.le_max_right 1 _)))
  · have hb := hA4 n hn hrepeat he hfilter ha79 haOdd ha6 hd_props clean core he14
    exact hb.trans ((le_max_right A3 A4).trans ((le_max_right _ _).trans (Nat.le_max_right 1 _)))
end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1
