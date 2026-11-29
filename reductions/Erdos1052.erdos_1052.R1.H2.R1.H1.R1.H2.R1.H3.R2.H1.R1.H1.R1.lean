import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1.R1
-- Credit: @7fff-zip
-- uses note #264001 (@cbastean)
-- uses note #290438 (@Solfanbtc)

/-!
# Uniform binary congruence, `3 ∣ a` elimination, dual exponent sieves, and unique suppliers for `z = 5, Odd e`

In `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1.H1` (`Odd e` for
`e = n.factorization 5`, `a = padicValNat 2 n`, and `clean : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1`),
we prove:
1. **Uniform `a % 4 = 2` congruence** (eliminating all `2 ^ r` residue filters at once): `Odd e` implies
   `3 ∣ 1 + 5 ^ e`, so `S_sq` forbids `Odd a` (giving `Even a`); if `4 ∣ a` (`a > 0`), then
   `(2 ^ a + 1) % 3 = 2` with `2, 5 ∤ 2 ^ a + 1`, producing a prime `q ∣ 2 ^ a + 1` with `3 ∣ q + 1`.
2. **Full elimination of `3 ∣ a` for `a ≥ 20`**: when `a % 4 = 2` and `3 ∣ a`, `13 ∣ 4 ^ 3 + 1 ∣ 2 ^ a + 1`
   turns `13` into a binary seed (`∀ p ∈ P, ¬ 13 ∣ p + 1`), so `OMA.CleanFive` (`beta_step` and `five_leaves`)
   proves `a ≤ 19`.
3. **Binary-exponent small-prime sieve (`d < 137`)**: all 30 odd primes `5 ≤ d ≤ 131` are excluded from
   dividing `a` via certified divisors of `4 ^ d + 1`, yielding `274 ≤ a`.
4. **5-exponent congruence and small-prime sieve (`d < 103`)**: using `5 ^ 6 ≡ 1 (mod 18)`, any prime `d ∣ e`
   with `d % 6 = 5` forces `((5 ^ d + 1) / 6) % 3 = 2` against `clean`, so `d % 6 = 1`; combining `hfilter` on
   `{7, 13, 19, 31, 37}` with certified prime-chain obstructions of `5 ^ d + 1` for `d ∈ {43, 61, 67, 73, 79, 97}`
   proves `d % 6 = 1 ∧ 103 ≤ d` for every prime `d ∣ e` (hence `103 ≤ e`).
5. **Unique simple-prime suppliers** for all `r ∈ {7, 13, 19, 31}` and a disjoint 4-way split on `(37, 61, 103)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (S_sq master_gen mersenne_bound zleaf_form facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2 (no_even_power_source)

set_option maxRecDepth 20000 in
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
private theorem prime_3 : Nat.Prime 3 := by decide
set_option maxRecDepth 20000 in
private theorem prime_5 : Nat.Prime 5 := by decide
set_option maxRecDepth 20000 in
private theorem prime_7 : Nat.Prime 7 := by decide
set_option maxRecDepth 20000 in
private theorem prime_11 : Nat.Prime 11 := by decide
set_option maxRecDepth 20000 in
private theorem prime_13 : Nat.Prime 13 := by decide
set_option maxRecDepth 20000 in
private theorem prime_17 : Nat.Prime 17 := by decide
set_option maxRecDepth 20000 in
private theorem prime_19 : Nat.Prime 19 := by decide
set_option maxRecDepth 20000 in
private theorem prime_23 : Nat.Prime 23 := by decide
set_option maxRecDepth 20000 in
private theorem prime_29 : Nat.Prime 29 := by decide
set_option maxRecDepth 20000 in
private theorem prime_31 : Nat.Prime 31 := by decide
set_option maxRecDepth 20000 in
private theorem prime_37 : Nat.Prime 37 := by decide
set_option maxRecDepth 20000 in
private theorem prime_41 : Nat.Prime 41 := by decide
set_option maxRecDepth 20000 in
private theorem prime_43 : Nat.Prime 43 := by decide
set_option maxRecDepth 20000 in
private theorem prime_47 : Nat.Prime 47 := by decide
set_option maxRecDepth 20000 in
private theorem prime_53 : Nat.Prime 53 := by decide
set_option maxRecDepth 20000 in
private theorem prime_59 : Nat.Prime 59 := by decide
set_option maxRecDepth 20000 in
private theorem prime_61 : Nat.Prime 61 := by decide
set_option maxRecDepth 20000 in
private theorem prime_67 : Nat.Prime 67 := by decide
set_option maxRecDepth 20000 in
private theorem prime_71 : Nat.Prime 71 := by decide
set_option maxRecDepth 20000 in
private theorem prime_73 : Nat.Prime 73 := by decide
set_option maxRecDepth 20000 in
private theorem prime_79 : Nat.Prime 79 := by decide
set_option maxRecDepth 20000 in
private theorem prime_83 : Nat.Prime 83 := by decide
set_option maxRecDepth 20000 in
private theorem prime_89 : Nat.Prime 89 := by decide
set_option maxRecDepth 20000 in
private theorem prime_97 : Nat.Prime 97 := by decide
set_option maxRecDepth 20000 in
private theorem prime_101 : Nat.Prime 101 := by decide
set_option maxRecDepth 20000 in
private theorem prime_103 : Nat.Prime 103 := by decide
set_option maxRecDepth 20000 in
private theorem prime_107 : Nat.Prime 107 := by decide
set_option maxRecDepth 20000 in
private theorem prime_109 : Nat.Prime 109 := by decide
set_option maxRecDepth 20000 in
private theorem prime_113 : Nat.Prime 113 := by decide
set_option maxRecDepth 20000 in
private theorem prime_127 : Nat.Prime 127 := by decide
set_option maxRecDepth 20000 in
private theorem prime_131 : Nat.Prime 131 := by decide
set_option maxRecDepth 20000 in
private theorem prime_137 : Nat.Prime 137 := by decide
set_option maxRecDepth 20000 in
private theorem prime_149 : Nat.Prime 149 := by decide
set_option maxRecDepth 20000 in
private theorem prime_173 : Nat.Prime 173 := by decide
set_option maxRecDepth 20000 in
private theorem prime_229 : Nat.Prime 229 := by decide
set_option maxRecDepth 20000 in
private theorem prime_269 : Nat.Prime 269 := by decide
set_option maxRecDepth 20000 in
private theorem prime_293 : Nat.Prime 293 := by decide
set_option maxRecDepth 20000 in
private theorem prime_317 : Nat.Prime 317 := by decide
set_option maxRecDepth 20000 in
private theorem prime_367 : Nat.Prime 367 := by decide
set_option maxRecDepth 20000 in
private theorem prime_389 : Nat.Prime 389 := by decide
set_option maxRecDepth 20000 in
private theorem prime_509 : Nat.Prime 509 := by decide
set_option maxRecDepth 20000 in
private theorem prime_569 : Nat.Prime 569 := by decide
set_option maxRecDepth 20000 in
private theorem prime_809 : Nat.Prime 809 := by decide
set_option maxRecDepth 20000 in
private theorem prime_857 : Nat.Prime 857 := by decide
set_option maxRecDepth 20000 in
private theorem prime_2 : Nat.Prime 2 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_1013 : Nat.Prime 1013 := by
  refine prime_of_cert 1013 3 [2, 2, 11, 23] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_23
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_1069 : Nat.Prime 1069 := by
  refine prime_of_cert 1069 6 [2, 2, 3, 89] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_89
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_1181 : Nat.Prime 1181 := by
  refine prime_of_cert 1181 7 [2, 2, 5, 59] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_59
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_1709 : Nat.Prime 1709 := by
  refine prime_of_cert 1709 3 [2, 2, 7, 61] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_61
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_2113 : Nat.Prime 2113 := by
  refine prime_of_cert 2113 5 [2, 2, 2, 2, 2, 2, 3, 11] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_3761 : Nat.Prime 3761 := by
  refine prime_of_cert 3761 3 [2, 2, 2, 2, 5, 47] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_47
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_5669 : Nat.Prime 5669 := by
  refine prime_of_cert 5669 3 [2, 2, 13, 109] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_109
set_option maxRecDepth 20000 in
private theorem prime_643 : Nat.Prime 643 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_7717 : Nat.Prime 7717 := by
  refine prime_of_cert 7717 2 [2, 2, 3, 643] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_643
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_8681 : Nat.Prime 8681 := by
  refine prime_of_cert 8681 15 [2, 2, 2, 5, 7, 31] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_31
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_9547 : Nat.Prime 9547 := by
  refine prime_of_cert 9547 2 [2, 3, 37, 43] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_10169 : Nat.Prime 10169 := by
  refine prime_of_cert 10169 3 [2, 2, 2, 31, 41] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_41
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_29683 : Nat.Prime 29683 := by
  refine prime_of_cert 29683 11 [2, 3, 3, 17, 97] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_97
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_41201 : Nat.Prime 41201 := by
  refine prime_of_cert 41201 3 [2, 2, 2, 2, 5, 5, 103] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_103
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_58309 : Nat.Prime 58309 := by
  refine prime_of_cert 58309 6 [2, 2, 3, 43, 113] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_113
set_option maxRecDepth 20000 in
private theorem prime_197 : Nat.Prime 197 := by decide
set_option maxRecDepth 20000 in
private theorem prime_487 : Nat.Prime 487 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_1949 : Nat.Prime 1949 := by
  refine prime_of_cert 1949 2 [2, 2, 487] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_487
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_1535813 : Nat.Prime 1535813 := by
  refine prime_of_cert 1535813 2 [2, 2, 197, 1949] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_197
  · exact prime_1949
set_option maxRecDepth 20000 in
private theorem prime_503 : Nat.Prime 503 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_6037 : Nat.Prime 6037 := by
  refine prime_of_cert 6037 5 [2, 2, 3, 503] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_503
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_15358129 : Nat.Prime 15358129 := by
  refine prime_of_cert 15358129 7 [2, 2, 2, 2, 3, 53, 6037] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_6037
set_option maxRecDepth 20000 in
private theorem prime_271 : Nat.Prime 271 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_1627 : Nat.Prime 1627 := by
  refine prime_of_cert 1627 3 [2, 3, 271] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_271
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_18251687 : Nat.Prime 18251687 := by
  refine prime_of_cert 18251687 10 [2, 71, 79, 1627] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_79
  · exact prime_1627
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_8191 : Nat.Prime 8191 := by
  refine prime_of_cert 8191 17 [2, 3, 3, 5, 7, 13] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_107367629 : Nat.Prime 107367629 := by
  refine prime_of_cert 107367629 3 [2, 2, 29, 113, 8191] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_29
  · exact prime_113
  · exact prime_8191
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_128657 : Nat.Prime 128657 := by
  refine prime_of_cert 128657 6 [2, 2, 2, 2, 11, 17, 43] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_17
  · exact prime_43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_269665073 : Nat.Prime 269665073 := by
  refine prime_of_cert 269665073 3 [2, 2, 2, 2, 131, 128657] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_131
  · exact prime_128657
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_1054267 : Nat.Prime 1054267 := by
  refine prime_of_cert 1054267 2 [2, 3, 29, 73, 83] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_73
  · exact prime_83
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_69581623 : Nat.Prime 69581623 := by
  refine prime_of_cert 69581623 5 [2, 3, 11, 1054267] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1054267
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_46202197673 : Nat.Prime 46202197673 := by
  refine prime_of_cert 46202197673 3 [2, 2, 2, 83, 69581623] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_83
  · exact prime_69581623
set_option maxRecDepth 20000 in
private theorem prime_337 : Nat.Prime 337 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_60661 : Nat.Prime 60661 := by
  refine prime_of_cert 60661 2 [2, 2, 3, 3, 5, 337] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_337
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_3154373 : Nat.Prime 3154373 := by
  refine prime_of_cert 3154373 3 [2, 2, 13, 60661] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_60661
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_18926239 : Nat.Prime 18926239 := by
  refine prime_of_cert 18926239 3 [2, 3, 3154373] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3154373
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_63554310563 : Nat.Prime 63554310563 := by
  refine prime_of_cert 63554310563 2 [2, 23, 73, 18926239] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_73
  · exact prime_18926239
set_option maxRecDepth 20000 in
private theorem prime_199 : Nat.Prime 199 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_5281 : Nat.Prime 5281 := by
  refine prime_of_cert 5281 7 [2, 2, 2, 2, 2, 3, 5, 11] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_595123 : Nat.Prime 595123 := by
  refine prime_of_cert 595123 2 [2, 3, 11, 71, 127] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_71
  · exact prime_127
set_option maxRecDepth 20000 in
private theorem prime_521 : Nat.Prime 521 := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_12207031 : Nat.Prime 12207031 := by
  refine prime_of_cert 12207031 6 [2, 3, 5, 11, 71, 521] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_71
  · exact prime_521
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_3701 : Nat.Prime 3701 := by
  refine prime_of_cert 3701 2 [2, 2, 5, 5, 37] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_37
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_190771747 : Nat.Prime 190771747 := by
  refine prime_of_cert 190771747 2 [2, 3, 11, 11, 71, 3701] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_11
  · exact prime_71
  · exact prime_3701
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_2437 : Nat.Prime 2437 := by
  refine prime_of_cert 2437 2 [2, 2, 3, 7, 29] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_38993 : Nat.Prime 38993 := by
  refine prime_of_cert 38993 3 [2, 2, 2, 2, 2437] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2437
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_5855734783 : Nat.Prime 5855734783 := by
  refine prime_of_cert 5855734783 3 [2, 3, 3, 3, 3, 3, 3, 103, 38993] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_103
  · exact prime_38993
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_386478495679 : Nat.Prime 386478495679 := by
  refine prime_of_cert 386478495679 3 [2, 3, 11, 5855734783] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_5855734783
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem prime_11293772630057337854244300009061892827351888021 : Nat.Prime 11293772630057337854244300009061892827351888021 := by
  refine prime_of_cert 11293772630057337854244300009061892827351888021 2 [2, 2, 3, 5, 7, 23, 31, 67, 199, 5281, 595123, 12207031, 190771747, 386478495679] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_31
  · exact prime_67
  · exact prime_199
  · exact prime_5281
  · exact prime_595123
  · exact prime_12207031
  · exact prime_190771747
  · exact prime_386478495679

private theorem not_mem_five {c : ℕ} (h : c ≠ 5) : c ∉ ({5} : Finset ℕ) :=
  fun hm => h (Finset.mem_singleton.mp hm)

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

private theorem even_a_of_odd_e {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (heOdd : Odd e) : Even a := by
  rw [← Nat.not_odd_iff_even]
  intro haOdd
  have h3a : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_add_one (Nat.odd_iff.mp haOdd)
  have h3e : 3 ∣ 1 + 5 ^ e := by
    rw [add_comm]
    exact (show 3 ∣ 6 by decide).trans (by simpa using heOdd.nat_add_dvd_pow_add_pow 5 1)
  exact S_sq hp (hK5 e) balance Nat.prime_three (by decide) (not_mem_five (by decide))
    ((mul_dvd_mul h3a h3e).mul_right _)

private theorem a_mod4_eq_two {a : ℕ} {P : Finset ℕ}
    (haPos : 0 < a) (haEven : Even a)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : a % 4 = 2 := by
  obtain ⟨u, hu⟩ := haEven
  have ha2 : a % 2 = 0 := by omega
  by_contra hne2
  have h4a : 4 ∣ a := by omega
  obtain ⟨k, rfl⟩ := h4a
  have hkpos : 0 < k := by omega
  have hmod3 : (2 ^ (4 * k) + 1) % 3 = 2 := by
    rw [pow_mul]
    norm_num [Nat.add_mod, Nat.pow_mod]
  have hmod5 : (2 ^ (4 * k) + 1) % 5 = 2 := by
    rw [pow_mul]
    norm_num [Nat.add_mod, Nat.pow_mod]
  have hmod2 : (2 ^ (4 * k) + 1) % 2 = 1 := by
    rw [show 4 * k = (4 * k - 1) + 1 by omega, pow_succ]
    omega
  obtain ⟨q, hq, hqd, hq3⟩ := exists_prime_dvd_mod3_eq_two (2 ^ (4 * k) + 1) hmod3
  have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := hqd; omega
  have hq5 : q ≠ 5 := by rintro rfl; obtain ⟨t, ht⟩ := hqd; omega
  have hqP : q ∈ P := s2 q hq hq2 (not_mem_five hq5) hqd
  exact cleanP q hqP (by omega)

private theorem four_pow_add_one_dvd {m d : ℕ} (ha4 : m % 4 = 2) (hd : d.Prime) (hd2 : d ≠ 2)
    (hdm : d ∣ m) : 4 ^ d + 1 ∣ 2 ^ m + 1 := by
  have hm2 : m = 2 * (m / 2) := by omega
  have hu_odd : (m / 2) % 2 = 1 := by omega
  have hdu : d ∣ m / 2 := by
    rw [hm2] at hdm
    exact ((Nat.coprime_primes hd Nat.prime_two).mpr hd2).dvd_of_dvd_mul_left hdm
  obtain ⟨t, ht⟩ := hdu
  have ht_odd : Odd t := by
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
    have hev : (m / 2) % 2 = 0 := by
      rw [ht, ← two_mul, ← mul_assoc, mul_comm d 2, mul_assoc]
      omega
    omega
  have hm_eq : m = 2 * (d * t) := by rw [hm2, ht]
  have hpow : (4 ^ d) ^ t + 1 ^ t = 2 ^ m + 1 := by
    rw [one_pow, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← hm_eq]
  rw [← hpow]
  exact ht_odd.nat_add_dvd_pow_add_pow (4 ^ d) 1

set_option maxHeartbeats 4000000 in
private theorem not_three_dvd_a_of_ge_twenty {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (h13P : 13 ∈ P)
    (ha20 : 20 ≤ a) (he10 : 10 ≤ e) (ha4 : a % 4 = 2) : ¬ 3 ∣ a := by
  intro h3a
  classical
  obtain ⟨_, _, s3, s4, _, _, _, _⟩ := facts hp (hK5 e) balance
  have h13_dvd : 13 ∣ 2 ^ a + 1 :=
    (show 13 ∣ 4 ^ 3 + 1 by decide).trans (four_pow_add_one_dvd ha4 Nat.prime_three (by decide) h3a)
  have no13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 :=
    s4 13 prime_13 (by decide) (not_mem_five (by decide)) h13_dvd
  have only13 : ∀ p ∈ P, 7 ∣ p + 1 → p = 13 :=
    fun p hmem hd => s3 7 prime_7 (by decide) (not_mem_five (by decide)) p hmem 13 h13P hd (by decide)
  let β : ℕ → ℚ := fun q =>
    if q = 3 then 4 / 3 else if q = 7 then 16 / 13 else if q = 13 then 14 / 13
    else if q = 19 then 800 / 729 else if q = 31 then 256 / 243
    else if q = 37 then 760 / 729 else if q = 61 then 248 / 243
    else if q = 73 then 740 / 729 else if q = 79 then 1280 / 1251
    else if q = 127 then 1280 / 1269 else if q = 157 then 1264 / 1251
    else if q = 313 then 1256 / 1251 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  obtain ⟨L, hLP, hleaf, hbalance⟩ := master_gen hp (hK5 e) (by positivity) balance β
    (fun q hq => OMA.CleanFive.beta_bounds (hp q hq).1.two_le)
    (OMA.CleanFive.beta_step hp cleanP no13 only13)
  let M := L.filter (fun q => ∃ k, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k)
  have hm := mersenne_bound β M
    (fun q hq => (hp q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨OMA.CleanFive.beta_pos (hp q (hLP (Finset.mem_filter.mp hq).1)).1.two_le,
      (OMA.CleanFive.beta_bounds (hp q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩)
    (by norm_num [β])
  have hz : ∏ q ∈ Z, β q ≤ 11463 / 10000 := by
    apply OMA.CleanFive.five_leaves (fun q hq => (hp q (hLP (Finset.mem_filter.mp hq).1)).1)
    intro q hq
    obtain ⟨hqL, hn⟩ := Finset.mem_filter.mp hq
    exact zleaf_form Nat.prime_five (by decide) (hp q (hLP hqL)).1
      (hp q (hLP hqL)).2 (hleaf q hqL) hn
  have hleaves := mul_le_mul hm hz
    (Finset.prod_nonneg (s := Z) fun q hq =>
      (OMA.CleanFive.beta_pos (hp q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).le)
    (by norm_num [β])
  rw [show (∏ q ∈ M, β q) * ∏ q ∈ Z, β q = ∏ q ∈ L, β q from
    Finset.prod_filter_mul_prod_filter_not L _ β] at hleaves
  have htwo : 1 + 1 / (2 : ℚ) ^ a ≤ 1048577 / 1048576 := by
    have hpow : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha20
    have hi : 1 / (2 : ℚ) ^ a ≤ 1 / 1048576 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      norm_num at hpow ⊢
      linarith
    linarith
  have hfive : ((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ) ≤ 9765626 / 9765625 := by
    have hpow : (5 : ℚ) ^ 10 ≤ 5 ^ e := pow_le_pow_right₀ (by norm_num) he10
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num at hpow
    linarith
  have coeff := mul_le_mul htwo hfive (by positivity) (by norm_num)
  have total := hbalance.trans (mul_le_mul coeff hleaves
    (Finset.prod_nonneg fun q hq => (OMA.CleanFive.beta_pos (hp q (hLP hq)).1.two_le).le)
    (by norm_num [β]))
  norm_num [β] at total

private def pow4Mod (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | k + 1 => (4 * pow4Mod q k) % q

private theorem pow4Mod_eq (q d : ℕ) : pow4Mod q d = 4 ^ d % q := by
  induction d with
  | zero => simp [pow4Mod]
  | succ k ih => simp [pow4Mod, ih, pow_succ', Nat.mul_mod]

private theorem dvd_four_pow_add_one {q d : ℕ} (h : (pow4Mod q d + 1) % q = 0) :
    q ∣ 4 ^ d + 1 := by
  rw [pow4Mod_eq, Nat.mod_add_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem obs_a4_mod3 {a d q : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hd : d.Prime) (hd2 : d ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hdiv : (pow4Mod q d + 1) % q = 0) (h3q : 3 ∣ q + 1) : ¬ d ∣ a := by
  intro hda
  have hqa : q ∣ 2 ^ a + 1 := (dvd_four_pow_add_one hdiv).trans (four_pow_add_one_dvd ha4 hd hd2 hda)
  have hqP : q ∈ P := s2 q hq hq2 (not_mem_five hq5) hqa
  exact cleanP q hqP h3q

private theorem obs_a4_seven {a d q : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (h13P : 13 ∈ P)
    (hd : d.Prime) (hd2 : d ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq13 : q ≠ 13)
    (hdiv : (pow4Mod q d + 1) % q = 0) (h7q : 7 ∣ q + 1) : ¬ d ∣ a := by
  intro hda
  have hqa : q ∣ 2 ^ a + 1 := (dvd_four_pow_add_one hdiv).trans (four_pow_add_one_dvd ha4 hd hd2 hda)
  have hqP : q ∈ P := s2 q hq hq2 (not_mem_five hq5) hqa
  exact hq13 (s3 7 prime_7 (by decide) (not_mem_five (by decide)) q hqP 13 h13P h7q (by decide))

private theorem obs_a4_chain {a d q r : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hd : d.Prime) (hd2 : d ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hdiv : (pow4Mod q d + 1) % q = 0) (hrq : r ∣ q + 1) (h3r : 3 ∣ r + 1) : ¬ d ∣ a := by
  intro hda
  have hqa : q ∣ 2 ^ a + 1 := (dvd_four_pow_add_one hdiv).trans (four_pow_add_one_dvd ha4 hd hd2 hda)
  have hqP : q ∈ P := s2 q hq hq2 (not_mem_five hq5) hqa
  have hrP : r ∈ P := s1 r hr hr2 (not_mem_five hr5) q hqP hrq
  exact cleanP r hrP h3r

set_option maxRecDepth 20000 in
private theorem not_dvd_a_5 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 5 ∣ a :=
  obs_a4_mod3 (q := 41) ha4 s2 cleanP prime_5 (by decide) prime_41 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_7 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 7 ∣ a :=
  obs_a4_mod3 (q := 29) ha4 s2 cleanP prime_7 (by decide) prime_29 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_11 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (h13P : 13 ∈ P) : ¬ 11 ∣ a :=
  obs_a4_seven (q := 2113) ha4 s2 s3 h13P prime_11 (by decide) prime_2113 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_13 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 13 ∣ a :=
  obs_a4_mod3 (q := 53) ha4 s2 cleanP prime_13 (by decide) prime_53 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_17 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 17 ∣ a :=
  obs_a4_mod3 (q := 137) ha4 s2 cleanP prime_17 (by decide) prime_137 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_19 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 19 ∣ a :=
  obs_a4_chain (q := 229) (r := 23) ha4 s1 s2 cleanP prime_19 (by decide) prime_229 (by decide) (by decide)
    prime_23 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_23 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 23 ∣ a :=
  obs_a4_mod3 (q := 1013) ha4 s2 cleanP prime_23 (by decide) prime_1013 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_29 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 29 ∣ a :=
  obs_a4_mod3 (q := 107367629) ha4 s2 cleanP prime_29 (by decide) prime_107367629 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_31 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 31 ∣ a :=
  obs_a4_mod3 (q := 8681) ha4 s2 cleanP prime_31 (by decide) prime_8681 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_37 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 37 ∣ a :=
  obs_a4_mod3 (q := 149) ha4 s2 cleanP prime_37 (by decide) prime_149 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_41 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 41 ∣ a :=
  obs_a4_mod3 (q := 10169) ha4 s2 cleanP prime_41 (by decide) prime_10169 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_43 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 43 ∣ a :=
  obs_a4_mod3 (q := 173) ha4 s2 cleanP prime_43 (by decide) prime_173 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_47 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 47 ∣ a :=
  obs_a4_mod3 (q := 3761) ha4 s2 cleanP prime_47 (by decide) prime_3761 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_53 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 53 ∣ a :=
  obs_a4_chain (q := 15358129) (r := 1535813) ha4 s1 s2 cleanP prime_53 (by decide) prime_15358129 (by decide) (by decide)
    prime_1535813 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_59 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 59 ∣ a :=
  obs_a4_mod3 (q := 1181) ha4 s2 cleanP prime_59 (by decide) prime_1181 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_61 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 61 ∣ a :=
  obs_a4_mod3 (q := 1709) ha4 s2 cleanP prime_61 (by decide) prime_1709 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_67 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 67 ∣ a :=
  obs_a4_mod3 (q := 269) ha4 s2 cleanP prime_67 (by decide) prime_269 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_71 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 71 ∣ a :=
  obs_a4_mod3 (q := 569) ha4 s2 cleanP prime_71 (by decide) prime_569 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_73 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 73 ∣ a :=
  obs_a4_mod3 (q := 293) ha4 s2 cleanP prime_73 (by decide) prime_293 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_79 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 79 ∣ a :=
  obs_a4_mod3 (q := 317) ha4 s2 cleanP prime_79 (by decide) prime_317 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_83 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 83 ∣ a :=
  obs_a4_mod3 (q := 46202197673) ha4 s2 cleanP prime_83 (by decide) prime_46202197673 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_89 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 89 ∣ a :=
  obs_a4_chain (q := 1069) (r := 107) ha4 s1 s2 cleanP prime_89 (by decide) prime_1069 (by decide) (by decide)
    prime_107 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_97 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 97 ∣ a :=
  obs_a4_mod3 (q := 389) ha4 s2 cleanP prime_97 (by decide) prime_389 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_101 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 101 ∣ a :=
  obs_a4_mod3 (q := 809) ha4 s2 cleanP prime_101 (by decide) prime_809 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_103 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 103 ∣ a :=
  obs_a4_mod3 (q := 41201) ha4 s2 cleanP prime_103 (by decide) prime_41201 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_107 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 107 ∣ a :=
  obs_a4_mod3 (q := 857) ha4 s2 cleanP prime_107 (by decide) prime_857 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_109 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 109 ∣ a :=
  obs_a4_mod3 (q := 5669) ha4 s2 cleanP prime_109 (by decide) prime_5669 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_113 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (h13P : 13 ∈ P) : ¬ 113 ∣ a :=
  obs_a4_seven (q := 58309) ha4 s2 s3 h13P prime_113 (by decide) prime_58309 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_127 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 127 ∣ a :=
  obs_a4_mod3 (q := 509) ha4 s2 cleanP prime_127 (by decide) prime_509 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_a_131 {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 131 ∣ a :=
  obs_a4_mod3 (q := 269665073) ha4 s2 cleanP prime_131 (by decide) prime_269665073 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem odd_primes_lt_137 :
    ∀ i : Fin 137, (i : ℕ).Prime → 3 ≤ (i : ℕ) →
      (i : ℕ) = 3 ∨ (i : ℕ) = 5 ∨ (i : ℕ) = 7 ∨ (i : ℕ) = 11 ∨ (i : ℕ) = 13 ∨ (i : ℕ) = 17 ∨ (i : ℕ) = 19 ∨ (i : ℕ) = 23 ∨ (i : ℕ) = 29 ∨ (i : ℕ) = 31 ∨ (i : ℕ) = 37 ∨ (i : ℕ) = 41 ∨ (i : ℕ) = 43 ∨ (i : ℕ) = 47 ∨ (i : ℕ) = 53 ∨ (i : ℕ) = 59 ∨ (i : ℕ) = 61 ∨ (i : ℕ) = 67 ∨ (i : ℕ) = 71 ∨ (i : ℕ) = 73 ∨ (i : ℕ) = 79 ∨ (i : ℕ) = 83 ∨ (i : ℕ) = 89 ∨ (i : ℕ) = 97 ∨ (i : ℕ) = 101 ∨ (i : ℕ) = 103 ∨ (i : ℕ) = 107 ∨ (i : ℕ) = 109 ∨ (i : ℕ) = 113 ∨ (i : ℕ) = 127 ∨ (i : ℕ) = 131 := by
  decide

private theorem a_ge_274 {a : ℕ} (ha20 : 20 ≤ a) (ha4 : a % 4 = 2)
    (hno_odd : ∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ a) : 274 ≤ a := by
  let u := a / 2
  have ha_eq : a = 2 * u := by omega
  have hu_ge : 10 ≤ u := by omega
  have hu_odd : u % 2 = 1 := by omega
  have hu_ne1 : u ≠ 1 := by omega
  have hm_prime : u.minFac.Prime := Nat.minFac_prime hu_ne1
  have hm_dvd_u : u.minFac ∣ u := Nat.minFac_dvd u
  have hm_dvd_a : u.minFac ∣ a := hm_dvd_u.trans ⟨2, by rw [ha_eq, mul_comm]⟩
  have hm_ge3 : 3 ≤ u.minFac := by
    have h2le := hm_prime.two_le
    have hne2 : u.minFac ≠ 2 := by
      intro h2
      rw [h2] at hm_dvd_u
      obtain ⟨k, hk⟩ := hm_dvd_u
      omega
    omega
  have hm_ge137 : 137 ≤ u.minFac := by
    by_contra! hlt
    exact hno_odd u.minFac hm_prime hm_ge3 hlt hm_dvd_a
  have hu_ge137 : 137 ≤ u := hm_ge137.trans (Nat.le_of_dvd (by omega) hm_dvd_u)
  omega

private theorem five_pow_add_one_dvd_of_odd {e d : ℕ} (heOdd : Odd e) (hde : d ∣ e) :
    1 + 5 ^ d ∣ 1 + 5 ^ e := by
  obtain ⟨t, ht⟩ := hde
  have ht_odd : Odd t := by
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
    obtain ⟨u, hu⟩ := heOdd
    have : e % 2 = 0 := by rw [ht, ← two_mul, ← mul_assoc, mul_comm d 2, mul_assoc]; omega
    omega
  have hpow : (5 ^ d) ^ t + 1 ^ t = 5 ^ e + 1 := by
    rw [one_pow, ← pow_mul, ← ht]
  rw [add_comm (1 : ℕ) (5 ^ d), add_comm (1 : ℕ) (5 ^ e), ← hpow]
  exact ht_odd.nat_add_dvd_pow_add_pow (5 ^ d) 1

private theorem not_dvd_e_of_filter {e d : ℕ} (heOdd : Odd e) (hne : e % (2 * d) ≠ d) : ¬ d ∣ e := by
  rintro ⟨k, rfl⟩
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨u, hu⟩ := heOdd
    have : (d * (j + j)) % 2 = 0 := by rw [← two_mul, ← mul_assoc, mul_comm d 2, mul_assoc]; omega
    omega
  · apply hne
    have hdpos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨u, hu⟩ := heOdd
      omega
    rw [show d * (2 * j + 1) = (2 * d) * j + d by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem prime_dvd_e_mod6_eq_one {e : ℕ} {P : Finset ℕ}
    (heOdd : Odd e) (he6 : e % 6 = 1) (hno5 : ¬ 5 ∣ e)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (d : ℕ) (hd : d.Prime) (hde : d ∣ e) : d % 6 = 1 := by
  have hd2 : d ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hde
    obtain ⟨u, hu⟩ := heOdd
    omega
  have hd3 : d ≠ 3 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hde
    omega
  have hd5 : d ≠ 5 := by rintro rfl; exact hno5 hde
  have hd_cases : d % 6 = 1 ∨ d % 6 = 5 := by
    have hnot2 : ¬ 2 ∣ d := fun h => hd2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hd).mp h).symm
    have hnot3 : ¬ 3 ∣ d := fun h => hd3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp h).symm
    omega
  rcases hd_cases with h1 | h5
  · exact h1
  · exfalso
    have hmod18 : (5 ^ d + 1) % 18 = 12 := by
      rw [show d = 6 * (d / 6) + 5 by omega, pow_add, pow_mul]
      norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    have hmod4 : (5 ^ d + 1) % 4 = 2 := by
      rw [show d = 2 * (d / 2) + 1 by omega, pow_add, pow_mul]
      norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    have hmod5 : (5 ^ d + 1) % 5 = 1 := by
      have hdpos : 0 < d := by omega
      rw [show d = (d - 1) + 1 by omega, pow_succ]
      omega
    have h6dvd : 6 ∣ 5 ^ d + 1 := by omega
    let M := (5 ^ d + 1) / 6
    have hM_eq : 6 * M = 5 ^ d + 1 := Nat.mul_div_cancel' h6dvd
    have hM3 : M % 3 = 2 := by omega
    obtain ⟨q, hq, hqM, hq2⟩ := exists_prime_dvd_mod3_eq_two M hM3
    have hqd : q ∣ 1 + 5 ^ d := hqM.trans ⟨6, by rw [add_comm, ← hM_eq, mul_comm]⟩
    have hqe : q ∣ 1 + 5 ^ e := hqd.trans (five_pow_add_one_dvd_of_odd heOdd hde)
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hqM
      omega
    have hq_ne5 : q ≠ 5 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hqd
      omega
    have hqP : q ∈ P := s7 q hq hq_ne2 (not_mem_five hq_ne5) hqe
    exact cleanP q hqP (by omega)

private def pow5Mod (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | k + 1 => (5 * pow5Mod q k) % q

private theorem pow5Mod_eq (q d : ℕ) : pow5Mod q d = 5 ^ d % q := by
  induction d with
  | zero => simp [pow5Mod]
  | succ k ih => simp [pow5Mod, ih, pow_succ', Nat.mul_mod]

private theorem dvd_one_add_five_pow {q d : ℕ} (h : (1 + pow5Mod q d) % q = 0) :
    q ∣ 1 + 5 ^ d := by
  rw [pow5Mod_eq, Nat.add_mod_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem obs_e5_mod3 {e d q : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hdiv : (1 + pow5Mod q d) % q = 0) (h3q : 3 ∣ q + 1) : ¬ d ∣ e := by
  intro hde
  have hqe : q ∣ 1 + 5 ^ e := (dvd_one_add_five_pow hdiv).trans (five_pow_add_one_dvd_of_odd heOdd hde)
  have hqP : q ∈ P := s7 q hq hq2 (not_mem_five hq5) hqe
  exact cleanP q hqP h3q

private theorem obs_e5_seven {e d q : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (h13P : 13 ∈ P)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq13 : q ≠ 13)
    (hdiv : (1 + pow5Mod q d) % q = 0) (h7q : 7 ∣ q + 1) : ¬ d ∣ e := by
  intro hde
  have hqe : q ∣ 1 + 5 ^ e := (dvd_one_add_five_pow hdiv).trans (five_pow_add_one_dvd_of_odd heOdd hde)
  have hqP : q ∈ P := s7 q hq hq2 (not_mem_five hq5) hqe
  exact hq13 (s3 7 prime_7 (by decide) (not_mem_five (by decide)) q hqP 13 h13P h7q (by decide))

private theorem obs_e5_chain {e d q r : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hdiv : (1 + pow5Mod q d) % q = 0) (hrq : r ∣ q + 1) (h3r : 3 ∣ r + 1) : ¬ d ∣ e := by
  intro hde
  have hqe : q ∣ 1 + 5 ^ e := (dvd_one_add_five_pow hdiv).trans (five_pow_add_one_dvd_of_odd heOdd hde)
  have hqP : q ∈ P := s7 q hq hq2 (not_mem_five hq5) hqe
  have hrP : r ∈ P := s1 r hr hr2 (not_mem_five hr5) q hqP hrq
  exact cleanP r hrP h3r

private theorem obs_e5_chain2 {e d q r t : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (ht : t.Prime) (ht2 : t ≠ 2) (ht5 : t ≠ 5)
    (hdiv : (1 + pow5Mod q d) % q = 0) (hrq : r ∣ q + 1) (htr : t ∣ r + 1) (h3t : 3 ∣ t + 1) : ¬ d ∣ e := by
  intro hde
  have hqe : q ∣ 1 + 5 ^ e := (dvd_one_add_five_pow hdiv).trans (five_pow_add_one_dvd_of_odd heOdd hde)
  have hqP : q ∈ P := s7 q hq hq2 (not_mem_five hq5) hqe
  have hrP : r ∈ P := s1 r hr hr2 (not_mem_five hr5) q hqP hrq
  have htP : t ∈ P := s1 t ht ht2 (not_mem_five ht5) r hrP htr
  exact cleanP t htP h3t

set_option maxRecDepth 40000 in
private theorem not_dvd_e_43 {e : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (h13P : 13 ∈ P) : ¬ 43 ∣ e :=
  obs_e5_seven (q := 9547) heOdd s3 s7 h13P prime_9547 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 40000 in
private theorem not_dvd_e_61 {e : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 61 ∣ e :=
  obs_e5_chain (q := 367) (r := 23) heOdd s1 s7 cleanP prime_367 (by decide) (by decide)
    prime_23 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem not_dvd_e_67 {e : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 67 ∣ e :=
  obs_e5_chain2 (q := 11293772630057337854244300009061892827351888021) (r := 7717) (t := 17) heOdd s1 s7 cleanP prime_11293772630057337854244300009061892827351888021 (by decide) (by decide)
    prime_7717 (by decide) (by decide) prime_17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 40000 in
private theorem not_dvd_e_73 {e : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 73 ∣ e :=
  obs_e5_mod3 (q := 63554310563) heOdd s7 cleanP prime_63554310563 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 40000 in
private theorem not_dvd_e_79 {e : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 79 ∣ e :=
  obs_e5_mod3 (q := 18251687) heOdd s7 cleanP prime_18251687 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 40000 in
private theorem not_dvd_e_97 {e : ℕ} {P : Finset ℕ} (heOdd : Odd e)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ p ∈ P, ¬ 3 ∣ p + 1) : ¬ 97 ∣ e :=
  obs_e5_chain (q := 29683) (r := 41) heOdd s1 s7 cleanP prime_29683 (by decide) (by decide)
    prime_41 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem primes_1mod6_lt_103 :
    ∀ i : Fin 103, (i : ℕ).Prime → (i : ℕ) % 6 = 1 →
      (i : ℕ) = 7 ∨ (i : ℕ) = 13 ∨ (i : ℕ) = 19 ∨ (i : ℕ) = 31 ∨ (i : ℕ) = 37 ∨
      (i : ℕ) = 43 ∨ (i : ℕ) = 61 ∨ (i : ℕ) = 67 ∨ (i : ℕ) = 73 ∨ (i : ℕ) = 79 ∨ (i : ℕ) = 97 := by
  decide

private theorem e_ge_103 {e : ℕ} (he41 : 41 ≤ e)
    (hd_props : ∀ d : ℕ, d.Prime → d ∣ e → d % 6 = 1 ∧ 103 ≤ d) : 103 ≤ e := by
  have hne1 : e ≠ 1 := by omega
  have hne0 : e ≠ 0 := by omega
  have hm_prime : e.minFac.Prime := Nat.minFac_prime hne1
  have hm_dvd : e.minFac ∣ e := Nat.minFac_dvd e
  exact (hd_props e.minFac hm_prime hm_dvd).2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hm_dvd)

private theorem filter_e_small {e : ℕ}
    (hfilter : ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      e % (2 * d) ≠ d) :
    e % 10 ≠ 5 ∧ e % 14 ≠ 7 ∧ e % 26 ≠ 13 ∧ e % 38 ≠ 19 ∧ e % 62 ≠ 31 ∧ e % 74 ≠ 37 :=
  ⟨hfilter 5 (by simp), hfilter 7 (by simp), hfilter 13 (by simp),
   hfilter 19 (by simp), hfilter 31 (by simp), hfilter 37 (by simp)⟩

private theorem pow_mod_period {b L r x : ℕ} (hper : b ^ L % r = 1) :
    b ^ x % r = b ^ (x % L) % r := by
  conv_lhs => rw [← Nat.div_add_mod x L]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow, ← Nat.mul_mod, one_mul]

private theorem no_root_seeds {a e : ℕ}
    (ha4 : a % 4 = 2) (hno3a : ¬ 3 ∣ a) (heOdd : Odd e) (he6 : e % 6 = 1) :
    ∀ r ∈ ({7, 13, 19, 31} : Finset ℕ), ¬ r ∣ 2 ^ a + 1 ∧ ¬ r ∣ 1 + 5 ^ e := by
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · refine ⟨no_even_power_source (Or.inr rfl) 2 ⟨a / 2, by omega⟩, ?_⟩
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [add_comm, Nat.add_mod, pow_mod_period (L := 6) (by decide), he6] at hm
    omega
  · refine ⟨?_, ?_⟩
    · intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mod, pow_mod_period (L := 12) (by decide)] at hm
      have h12 : a % 12 ≠ 6 := by omega
      have trial : ∀ i : Fin 12, (2 ^ (i : ℕ) % 13 + 1 % 13) % 13 = 0 → (i : ℕ) = 6 := by decide
      exact h12 (trial ⟨a % 12, by omega⟩ hm)
    · intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      rw [add_comm, Nat.add_mod, pow_mod_period (L := 4) (by decide)] at hm
      obtain ⟨u, hu⟩ := heOdd
      have h4 : e % 4 ≠ 2 := by omega
      have trial : ∀ i : Fin 4, (5 ^ (i : ℕ) % 13 + 1 % 13) % 13 = 0 → (i : ℕ) = 2 := by decide
      exact h4 (trial ⟨e % 4, by omega⟩ hm)
  · refine ⟨?_, ?_⟩
    · intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mod, pow_mod_period (L := 18) (by decide)] at hm
      have h18 : a % 18 ≠ 9 := by omega
      have trial : ∀ i : Fin 18, (2 ^ (i : ℕ) % 19 + 1 % 19) % 19 = 0 → (i : ℕ) = 9 := by decide
      exact h18 (trial ⟨a % 18, by omega⟩ hm)
    · intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      rw [add_comm, Nat.add_mod, pow_mod_period (L := 9) (by decide)] at hm
      have trial : ∀ i : Fin 9, (5 ^ (i : ℕ) % 19 + 1 % 19) % 19 ≠ 0 := by decide
      exact trial ⟨e % 9, by omega⟩ hm
  · refine ⟨?_, ?_⟩
    · intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mod, pow_mod_period (L := 5) (by decide)] at hm
      have trial : ∀ i : Fin 5, (2 ^ (i : ℕ) % 31 + 1 % 31) % 31 ≠ 0 := by decide
      exact trial ⟨a % 5, by omega⟩ hm
    · intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      rw [add_comm, Nat.add_mod, pow_mod_period (L := 3) (by decide)] at hm
      have trial : ∀ i : Fin 3, (5 ^ (i : ℕ) % 31 + 1 % 31) % 31 ≠ 0 := by decide
      exact trial ⟨e % 3, by omega⟩ hm

private theorem unique_root_supplier {a e r : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hrP : r ∈ P) (hr5 : r ∉ ({5} : Finset ℕ))
    (hno2 : ¬ r ∣ 2 ^ a + 1) (hno5 : ¬ r ∣ 1 + 5 ^ e) :
    ∃! q, q ∈ P ∧ r ∣ q + 1 := by
  have hdiv : r ∣ (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [balance]
    exact (Finset.dvd_prod_of_mem (fun p => p) hrP).mul_left _
  have pr := (hp r hrP).1
  have hprod := (pr.dvd_mul.mp hdiv).resolve_left (fun h => by
    rcases pr.dvd_mul.mp h with h | h
    · exact hno2 h
    · exact hno5 h)
  obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp hprod
  exact ⟨q, ⟨hq, hd⟩, fun p h => s3 r pr (hp r hrP).2 hr5 p h.1 q hq h.2 hd⟩

private theorem mem_core_roots {S : Finset ℕ} (core : ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ S) :
    7 ∈ S ∧ 13 ∈ S ∧ 19 ∈ S ∧ 31 ∈ S :=
  ⟨core (by simp), core (by simp), core (by simp), core (by simp)⟩

private theorem r_in_P_of_mem {r : ℕ} {P S : Finset ℕ}
    (memP : ∀ q : ℕ, q ∈ P ↔ q ∈ S ∧ q ≠ 2 ∧ q ≠ 5)
    (hroots : 7 ∈ S ∧ 13 ∈ S ∧ 19 ∈ S ∧ 31 ∈ S)
    (hr : r ∈ ({7, 13, 19, 31} : Finset ℕ)) :
    r ∈ P ∧ r ∉ ({5} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(memP 7).mpr ⟨hroots.1, by decide, by decide⟩, not_mem_five (by decide)⟩
  · exact ⟨(memP 13).mpr ⟨hroots.2.1, by decide, by decide⟩, not_mem_five (by decide)⟩
  · exact ⟨(memP 19).mpr ⟨hroots.2.2.1, by decide, by decide⟩, not_mem_five (by decide)⟩
  · exact ⟨(memP 31).mpr ⟨hroots.2.2.2, by decide, by decide⟩, not_mem_five (by decide)⟩

private theorem existsUnique_congr_pred {P S : Finset ℕ} {r : ℕ}
    (memP : ∀ q : ℕ, q ∈ P ↔ q ∈ S ∧ q ≠ 2 ∧ q ≠ 5)
    (hu : ∃! q, q ∈ P ∧ r ∣ q + 1) :
    ∃! q, q ∈ S ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1 := by
  obtain ⟨q, ⟨hqP, hd⟩, huniq⟩ := hu
  obtain ⟨hqS, h2, h5⟩ := (memP q).mp hqP
  exact ⟨q, ⟨hqS, h2, h5, hd⟩, fun p ⟨hpS, hp2, hp5, hpd⟩ => huniq p ⟨(memP p).mpr ⟨hpS, hp2, hp5⟩, hpd⟩⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    103 ≤ n.factorization 5 →
    Odd (n.factorization 5) →
    n.factorization 5 % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ n.factorization 5 → d % 6 = 1 ∧ 103 ≤ d) →
    274 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    (∀ r ∈ ({7, 13, 19, 31} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    37 ∈ n.primeFactors → 61 ∈ n.primeFactors → 103 ∈ n.primeFactors →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    103 ≤ n.factorization 5 →
    Odd (n.factorization 5) →
    n.factorization 5 % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ n.factorization 5 → d % 6 = 1 ∧ 103 ≤ d) →
    274 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    (∀ r ∈ ({7, 13, 19, 31} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    37 ∈ n.primeFactors → 61 ∈ n.primeFactors → 103 ∉ n.primeFactors →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    103 ≤ n.factorization 5 →
    Odd (n.factorization 5) →
    n.factorization 5 % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ n.factorization 5 → d % 6 = 1 ∧ 103 ≤ d) →
    274 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    (∀ r ∈ ({7, 13, 19, 31} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    37 ∈ n.primeFactors → 61 ∉ n.primeFactors →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    103 ≤ n.factorization 5 →
    Odd (n.factorization 5) →
    n.factorization 5 % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ n.factorization 5 → d % 6 = 1 ∧ 103 ≤ d) →
    274 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    (∀ r ∈ ({7, 13, 19, 31} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    37 ∉ n.primeFactors →
    padicValNat 2 n ≤ A

section
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max 19 (max (max A1 A2) (max A3 A4)), ?_⟩
  intro n hn hrepeat he hodd hfilter _ _ _ _ _ _ core clean hbOdd
  by_cases ha19 : padicValNat 2 n ≤ 19
  · exact ha19.trans (Nat.le_max_left _ _)
  have ha20 : 20 ≤ padicValNat 2 n := Nat.lt_of_not_ge ha19
  have haPos : 0 < padicValNat 2 n := Nat.lt_of_lt_of_le (by decide : 0 < 20) ha20
  have he10 : 10 ≤ n.factorization 5 := le_trans (by decide : 10 ≤ 41) he
  have he6 : n.factorization 5 % 6 = 1 := hodd hbOdd
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({5} : Finset ℕ))
  have memP (q : ℕ) : q ∈ P ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 := by
    simp [P, and_assoc, and_left_comm, and_comm]
  obtain ⟨hp, _, balance⟩ := setup hn hrepeat
  obtain ⟨s1, s2, s3, _, _, _, s7, _⟩ := facts hp (hK5 (n.factorization 5)) balance
  have cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1 := by
    intro q hq
    exact clean q ((memP q).mp hq).1 ((memP q).mp hq).2.1 ((memP q).mp hq).2.2
  have hroots := mem_core_roots core
  have h13P : 13 ∈ P := (memP 13).mpr ⟨hroots.2.1, by decide, by decide⟩
  have haEven : Even (padicValNat 2 n) := even_a_of_odd_e hp balance hbOdd
  have ha4 : padicValNat 2 n % 4 = 2 := a_mod4_eq_two haPos haEven s2 cleanP
  have not_3_dvd_a : ¬ 3 ∣ padicValNat 2 n :=
    not_three_dvd_a_of_ge_twenty hp balance cleanP h13P ha20 he10 ha4
  have hno_odd_a : ∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n := by
    intro d hd hd3 hlt hda
    rcases odd_primes_lt_137 ⟨d, hlt⟩ hd hd3 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      change d = _ at h <;> subst h
    · exact not_3_dvd_a hda
    · exact not_dvd_a_5 ha4 s2 cleanP hda
    · exact not_dvd_a_7 ha4 s2 cleanP hda
    · exact not_dvd_a_11 ha4 s2 s3 h13P hda
    · exact not_dvd_a_13 ha4 s2 cleanP hda
    · exact not_dvd_a_17 ha4 s2 cleanP hda
    · exact not_dvd_a_19 ha4 s1 s2 cleanP hda
    · exact not_dvd_a_23 ha4 s2 cleanP hda
    · exact not_dvd_a_29 ha4 s2 cleanP hda
    · exact not_dvd_a_31 ha4 s2 cleanP hda
    · exact not_dvd_a_37 ha4 s2 cleanP hda
    · exact not_dvd_a_41 ha4 s2 cleanP hda
    · exact not_dvd_a_43 ha4 s2 cleanP hda
    · exact not_dvd_a_47 ha4 s2 cleanP hda
    · exact not_dvd_a_53 ha4 s1 s2 cleanP hda
    · exact not_dvd_a_59 ha4 s2 cleanP hda
    · exact not_dvd_a_61 ha4 s2 cleanP hda
    · exact not_dvd_a_67 ha4 s2 cleanP hda
    · exact not_dvd_a_71 ha4 s2 cleanP hda
    · exact not_dvd_a_73 ha4 s2 cleanP hda
    · exact not_dvd_a_79 ha4 s2 cleanP hda
    · exact not_dvd_a_83 ha4 s2 cleanP hda
    · exact not_dvd_a_89 ha4 s1 s2 cleanP hda
    · exact not_dvd_a_97 ha4 s2 cleanP hda
    · exact not_dvd_a_101 ha4 s2 cleanP hda
    · exact not_dvd_a_103 ha4 s2 cleanP hda
    · exact not_dvd_a_107 ha4 s2 cleanP hda
    · exact not_dvd_a_109 ha4 s2 cleanP hda
    · exact not_dvd_a_113 ha4 s2 s3 h13P hda
    · exact not_dvd_a_127 ha4 s2 cleanP hda
    · exact not_dvd_a_131 ha4 s2 cleanP hda
  have ha274 : 274 ≤ padicValNat 2 n := a_ge_274 ha20 ha4 hno_odd_a
  obtain ⟨hf5, hf7, hf13, hf19, hf31, hf37⟩ := filter_e_small hfilter
  have hno5e : ¬ 5 ∣ n.factorization 5 := not_dvd_e_of_filter hbOdd hf5
  have hd_e : ∀ d : ℕ, d.Prime → d ∣ n.factorization 5 → d % 6 = 1 ∧ 103 ≤ d := by
    intro d hd hde
    have hd6 : d % 6 = 1 := prime_dvd_e_mod6_eq_one hbOdd he6 hno5e s7 cleanP d hd hde
    refine ⟨hd6, ?_⟩
    by_contra! hlt
    rcases primes_1mod6_lt_103 ⟨d, hlt⟩ hd hd6 with h | h | h | h | h | h | h | h | h | h | h <;>
      change d = _ at h <;> subst h
    · exact not_dvd_e_of_filter hbOdd hf7 hde
    · exact not_dvd_e_of_filter hbOdd hf13 hde
    · exact not_dvd_e_of_filter hbOdd hf19 hde
    · exact not_dvd_e_of_filter hbOdd hf31 hde
    · exact not_dvd_e_of_filter hbOdd hf37 hde
    · exact not_dvd_e_43 hbOdd s3 s7 h13P hde
    · exact not_dvd_e_61 hbOdd s1 s7 cleanP hde
    · exact not_dvd_e_67 hbOdd s1 s7 cleanP hde
    · exact not_dvd_e_73 hbOdd s7 cleanP hde
    · exact not_dvd_e_79 hbOdd s7 cleanP hde
    · exact not_dvd_e_97 hbOdd s1 s7 cleanP hde
  have he103 : 103 ≤ n.factorization 5 := e_ge_103 he hd_e
  have hseeds := no_root_seeds ha4 not_3_dvd_a hbOdd he6
  have huniq : ∀ r ∈ ({7, 13, 19, 31} : Finset ℕ),
      ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1 := by
    intro r hr
    obtain ⟨hrP, hr5⟩ := r_in_P_of_mem memP hroots hr
    obtain ⟨hno2, hno5⟩ := hseeds r hr
    have hu := unique_root_supplier hp balance s3 hrP hr5 hno2 hno5
    exact existsUnique_congr_pred memP hu
  by_cases h37 : 37 ∈ n.primeFactors
  · by_cases h61 : 61 ∈ n.primeFactors
    · by_cases h103 : 103 ∈ n.primeFactors
      · have hb := hA1 n hn hrepeat he103 hbOdd he6 hd_e ha274 ha4 hno_odd_a core clean huniq h37 h61 h103
        exact hb.trans ((le_max_left A1 A2).trans ((le_max_left _ _).trans (Nat.le_max_right 19 _)))
      · have hb := hA2 n hn hrepeat he103 hbOdd he6 hd_e ha274 ha4 hno_odd_a core clean huniq h37 h61 h103
        exact hb.trans ((le_max_right A1 A2).trans ((le_max_left _ _).trans (Nat.le_max_right 19 _)))
    · have hb := hA3 n hn hrepeat he103 hbOdd he6 hd_e ha274 ha4 hno_odd_a core clean huniq h37 h61
      exact hb.trans ((le_max_left A3 A4).trans ((le_max_right _ _).trans (Nat.le_max_right 19 _)))
  · have hb := hA4 n hn hrepeat he103 hbOdd he6 hd_e ha274 ha4 hno_odd_a core clean huniq h37
    exact hb.trans ((le_max_right A3 A4).trans ((le_max_right _ _).trans (Nat.le_max_right 19 _)))
end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1
