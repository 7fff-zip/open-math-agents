import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1
-- Credit: @7fff-zip (building on @torlakciksahin's H1.R1 and @GodParticle72774's H3 path-bound technique)

/-!
# Elimination of `q ≥ 191`, forced trunk primes, reduced 5-adic budget, and binary sieve for `e = 4, v₅(q + 1) = 0`

In `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1`, `q < 4194305` is a prime with
`q ≠ 2, 5`, `q % 18 ∈ {5, 11}`, `(q + 1).factorization 5 = 0`, and `q + 1` smooth on `{2, 3, 5}`, hence
`q + 1 = 3 · 2 ^ k`. We prove:
1. **Unconditional elimination of `q ≥ 191` (`A = 0`)**: bounding the `≤ 2` remaining 5-adic valuation budget
   across `Z \ {79}` by `(800 / 729) * (640 / 639)` (attained at `19` and `≥ 1279`) when `19 ∈ P`, and by
   `100 / 99` (attained at `199`) when `19 ∉ P`, the master-chain envelope pushes the product `< 2` for all
   `q ≥ 383` and for `q = 191` (whose smallest `1 mod 3` prime supplier is `4201`).
2. **Classification below `191`**: `q + 1 = 3 · 2 ^ k < 192` restricts `q` to `{11, 23, 47}`.
3. **Forced trunk and reduced 5-budget**: `7 ∈ P` holds for all `q ∈ {11, 23, 47}`, and `{7, 13, 19, 31} ⊆ P`
   holds for both `q = 23` and `q = 47`, reducing the remaining 5-adic budget outside `{2, 5, 19, q, 79}` to `≤ 1`.
4. **Binary-exponent sieve (`d < 137`)**: using pair-lock `(229, 457)` at `d = 19` alongside certified divisors
   of `4 ^ d + 1`, all 30 odd primes `5 ≤ d ≤ 131` are excluded on `q ∈ {23, 47}` (and all `5 ≤ d ≤ 131` outside
   `{11, 113}` on `q = 11`), splitting into the three concrete fixed-supplier branches `H1` (`q = 11`),
   `H2` (`q = 23`), and `H3` (`q = 47`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_anti master_gen mersenne_bound zleaf_form facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK54 setup step_ge fin5)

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
private theorem prime_157 : Nat.Prime 157 := by decide
set_option maxRecDepth 20000 in
private theorem prime_173 : Nat.Prime 173 := by decide
set_option maxRecDepth 20000 in
private theorem prime_229 : Nat.Prime 229 := by decide
set_option maxRecDepth 20000 in
private theorem prime_269 : Nat.Prime 269 := by decide
set_option maxRecDepth 20000 in
private theorem prime_293 : Nat.Prime 293 := by decide
set_option maxRecDepth 20000 in
private theorem prime_313 : Nat.Prime 313 := by decide
set_option maxRecDepth 20000 in
private theorem prime_317 : Nat.Prime 317 := by decide
set_option maxRecDepth 20000 in
private theorem prime_389 : Nat.Prime 389 := by decide
set_option maxRecDepth 20000 in
private theorem prime_457 : Nat.Prime 457 := by decide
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
set_option maxRecDepth 30000 in
private theorem prime_1013 : Nat.Prime 1013 := by
  refine prime_of_cert 1013 3 [2, 2, 11, 23] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_23
set_option maxRecDepth 30000 in
private theorem prime_1069 : Nat.Prime 1069 := by
  refine prime_of_cert 1069 6 [2, 2, 3, 89] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_89
set_option maxRecDepth 30000 in
private theorem prime_1181 : Nat.Prime 1181 := by
  refine prime_of_cert 1181 7 [2, 2, 5, 59] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_59
set_option maxRecDepth 30000 in
private theorem prime_1709 : Nat.Prime 1709 := by
  refine prime_of_cert 1709 3 [2, 2, 7, 61] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_61
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
private theorem prime_5669 : Nat.Prime 5669 := by
  refine prime_of_cert 5669 3 [2, 2, 13, 109] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_109
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
private theorem prime_1949 : Nat.Prime 1949 := by
  refine prime_of_cert 1949 2 [2, 2, 487] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_487
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
private theorem prime_6037 : Nat.Prime 6037 := by
  refine prime_of_cert 6037 5 [2, 2, 3, 503] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_503
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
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
set_option maxRecDepth 30000 in
private theorem prime_69581623 : Nat.Prime 69581623 := by
  refine prime_of_cert 69581623 5 [2, 3, 11, 1054267] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1054267
set_option maxRecDepth 30000 in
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

private theorem not_mem_five {c : ℕ} (h : c ≠ 5) : c ∉ ({5} : Finset ℕ) :=
  fun hm => h (Finset.mem_singleton.mp hm)

private theorem eq_two_pow_of_only_two :
    ∀ M : ℕ, 0 < M → (∀ c : ℕ, c.Prime → c ∣ M → c = 2) → ∃ k : ℕ, M = 2 ^ k := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hpos hall
    by_cases h1 : M = 1
    · exact ⟨0, h1⟩
    · have hp : M.minFac.Prime := Nat.minFac_prime h1
      have hdvd : M.minFac ∣ M := Nat.minFac_dvd M
      have heq2 : M.minFac = 2 := hall M.minFac hp hdvd
      rw [heq2] at hdvd
      rcases hdvd with ⟨u, hu⟩
      have hupos : 0 < u := by omega
      have hult : u < M := by omega
      obtain ⟨k, rfl⟩ := ih u hult hupos (fun c hc hcu => hall c hc (hcu.trans ⟨2, by rw [hu, mul_comm]⟩))
      exact ⟨k + 1, by rw [hu, pow_succ']⟩

private theorem q_smooth_form {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hq3 : 3 ∣ q + 1) (hq18 : q % 18 = 5 ∨ q % 18 = 11)
    (hqSmooth : ∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∈ ({2, 3, 5} : Finset ℕ))
    (hqval5 : (q + 1).factorization 5 = 0) :
    11 ≤ q ∧ q % 3 = 2 ∧ (q < 383 → q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 191) := by
  have hnot5 : ¬ 5 ∣ q + 1 := by
    intro h5
    have := Nat.prime_five.factorization_pos_of_dvd (by omega : q + 1 ≠ 0) h5
    omega
  have hnot9 : ¬ 9 ∣ q + 1 := by omega
  let M := (q + 1) / 3
  have hM_eq : 3 * M = q + 1 := Nat.mul_div_cancel' hq3
  have hM_pos : 0 < M := by omega
  have hM_only2 : ∀ c : ℕ, c.Prime → c ∣ M → c = 2 := by
    intro c hc hcM
    have hcq : c ∣ q + 1 := hcM.trans ⟨3, by rw [← hM_eq, mul_comm]⟩
    have hmem := hqSmooth c hc hcq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · rfl
    · exfalso; rcases hcM with ⟨t, ht⟩; apply hnot9; exact ⟨t, by linarith⟩
    · exact (hnot5 hcq).elim
  obtain ⟨k, hk⟩ := eq_two_pow_of_only_two M hM_pos hM_only2
  have hform : q + 1 = 3 * 2 ^ k := by rw [← hM_eq, hk]
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    interval_cases k <;> omega
  have hq11 : 11 ≤ q := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
    omega
  refine ⟨hq11, by omega, ?_⟩
  intro hlt383
  have hk7 : k ≤ 7 := by
    by_contra! hge8
    have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge8
    omega
  interval_cases k <;> norm_num at hform <;>
    obtain rfl : q = _ := Nat.eq_sub_of_add_eq hform <;> first | omega | norm_num at hq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem supp73 : ∀ i : Fin 1459, (i : ℕ).Prime → 73 ∣ (i : ℕ) + 1 →
    3 ∣ (i : ℕ) + 1 ∨ 7 ∣ (i : ℕ) + 1 := by
  intro i hp hd
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 19 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem supp127 : ∀ i : Fin 2539, (i : ℕ).Prime → 127 ∣ (i : ℕ) + 1 →
    3 ∣ (i : ℕ) + 1 ∨ 7 ∣ (i : ℕ) + 1 := by
  intro i hp hd
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 19 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem supp61 : ∀ i : Fin 487, (i : ℕ).Prime → 61 ∣ (i : ℕ) + 1 →
    3 ∣ (i : ℕ) + 1 := by
  intro i hp hd
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 7 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem supp103 : ∀ i : Fin 823, (i : ℕ).Prime → 103 ∣ (i : ℕ) + 1 →
    3 ∣ (i : ℕ) + 1 ∨ 7 ∣ (i : ℕ) + 1 := by
  intro i hp hd
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 7 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem supp191 : ∀ i : Fin 4201, (i : ℕ).Prime → 191 ∣ (i : ℕ) + 1 →
    (i : ℕ) ≠ 191 → (i : ℕ) % 3 = 1 → False := by
  intro i hp hd hne hmod
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 21 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem supp23 : ∀ i : Fin 229, (i : ℕ).Prime → 23 ∣ (i : ℕ) + 1 →
    (i : ℕ) ≠ 23 → (i : ℕ) % 3 = 1 → False := by
  intro i hp hd hne hmod
  obtain ⟨k, hk⟩ := hd
  have hi := i.isLt
  have hk' : k ≤ 9 := by omega
  interval_cases k <;> norm_num at hk
  all_goals try omega
  all_goals
    have h : (i : ℕ) = _ := Nat.eq_sub_of_add_eq hk
    norm_num [h] at hp

set_option maxRecDepth 20000 in
private theorem supp7_lt_97 : ∀ i : Fin 97, (i : ℕ).Prime → 7 ∣ (i : ℕ) + 1 →
    ¬ 3 ∣ (i : ℕ) + 1 → (i : ℕ) = 13 := by
  decide

set_option maxRecDepth 20000 in
private theorem supp13_lt_337 : ∀ i : Fin 337, (i : ℕ).Prime → 13 ∣ (i : ℕ) + 1 →
    ¬ 3 ∣ (i : ℕ) + 1 → ¬ 7 ∣ (i : ℕ) + 1 → (i : ℕ) = 103 := by
  decide

set_option maxRecDepth 20000 in
private theorem supp19_lt_49 : ∀ i : Fin 49, (i : ℕ).Prime → 19 ∣ (i : ℕ) + 1 → (i : ℕ) = 37 := by
  decide

set_option maxRecDepth 20000 in
private theorem supp31_lt_99 : ∀ i : Fin 99, (i : ℕ).Prime → 31 ∣ (i : ℕ) + 1 → (i : ℕ) = 61 := by
  decide

set_option maxRecDepth 20000 in
private theorem supp37_lt_134 : ∀ i : Fin 134, (i : ℕ).Prime → 37 ∣ (i : ℕ) + 1 → (i : ℕ) = 73 := by
  decide

private theorem leaf5_small {z k : ℕ} (hz : z.Prime) (hz3 : z % 3 = 1) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (he : z + 1 = 2 ^ k * 5) : z = 19 ∨ z = 79 := by
  interval_cases k <;> norm_num at he <;>
    obtain rfl : z = _ := Nat.eq_sub_of_add_eq he <;> first | omega | norm_num at hz

private theorem leaf25_small {z k : ℕ} (hz : z.Prime) (hz3 : z % 3 = 1) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (he : z + 1 = 2 ^ k * 25) : z = 199 := by
  interval_cases k <;> norm_num at he <;>
    obtain rfl : z = _ := Nat.eq_sub_of_add_eq he <;> first | omega | norm_num at hz

private theorem supplier_q_ge_four_mul {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp3 : p % 3 = 1) (hq3 : q % 3 = 2)
    (hd : q ∣ p + 1) : 4 * q - 1 ≤ p := by
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  obtain ⟨k, hk⟩ := hd
  have hk4 : 4 ≤ k := by
    by_contra! hlt
    interval_cases k <;> omega
  have hmul : 4 * q ≤ q * k := by nlinarith
  omega

set_option maxHeartbeats 8000000 in
private theorem master_envelope_h1 {m q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm : 128 ≤ m)
    (qP : q ∈ P) (qlo : 11 ≤ q) (qmod : q % 3 = 2)
    (hq_lt383_cases : q < 383 → q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 191)
    (hqSmooth : ∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∈ ({2, 3, 5} : Finset ℕ))
    (h157P : 157 ∈ P) (h313P : 313 ∈ P)
    (res : ∀ p ∈ P, p ≠ 3 → p ≠ q → p % 3 = 1)
    (hledgerP : ∑ p ∈ (P.erase 79).erase q, (p + 1).factorization 5 ≤ 2) :
    q < 191 ∧ 7 ∈ P ∧ (23 ≤ q → 13 ∈ P ∧ 19 ∈ P ∧ 31 ∈ P) := by
  classical
  obtain ⟨_, _, s3, _, _, _, _, s8⟩ := facts hP hK54 E
  have no313 : ∀ p ∈ P, ¬ 313 ∣ p + 1 :=
    s8 313 prime_313 (by decide) (not_mem_five (by decide)) (by decide)
  have no_q_supp : ∀ c : ℕ, c.Prime → 7 ≤ c → ∀ p ∈ P, c ∣ p + 1 → p ≠ q := by
    intro c hc hc7 p _ hd hpq
    subst hpq
    have hmem := hqSmooth c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have clean_supp : ∀ c : ℕ, c.Prime → 7 ≤ c → ∀ p ∈ P, c ∣ p + 1 → ¬ 3 ∣ p + 1 := by
    intro c hc hc7 p hp hd h3p
    have hpq : p ≠ q := no_q_supp c hc hc7 p hp hd
    have hp3 : p ≠ 3 := by rintro rfl; omega
    have hpm := res p hp hp3 hpq
    omega
  let Kq : ℚ :=
    if 383 ≤ q then (384 / 383) * (766 / 765)
    else if q = 191 then (192 / 191) * (2101 / 2100)
    else if 23 ≤ q then (24 / 23) * (115 / 114)
    else 8 / 7
  let x7 : ℚ :=
    if 7 ∈ P then
      (if 13 ∈ P then (8 / 7) * (14 / 13) * (42848 / 42333) else 7 / 6)
    else 1
  let x31 : ℚ := if 31 ∈ P then 256 / 243 else 1
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let β (c : ℕ) : ℚ :=
    if c = 3 then (4 / 3) * Kq
    else if c = q then min (B c) Kq
    else if c = 7 then x7
    else if c = 13 then (14 / 13) * (42848 / 42333)
    else if c = 19 then 800 / 729
    else if c = 31 then x31
    else if c = 37 then 760 / 729
    else if c = 61 then 248 / 243
    else if c = 73 then 740 / 729
    else if c = 79 then (80 / 79) * (158 / 157) * (314 / 313)
    else if c = 103 then 42848 / 42333
    else if c = 127 then 1280 / 1269
    else if c = 157 then (158 / 157) * (314 / 313)
    else if c = 313 then 314 / 313
    else B c
  have hq_not_special : q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 13 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 37 ∧ q ≠ 61 ∧
      q ≠ 73 ∧ q ≠ 79 ∧ q ≠ 103 ∧ q ≠ 127 ∧ q ≠ 157 ∧ q ≠ 313 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hKq_ge : 1 + 1 / (q : ℚ) ≤ Kq := by
    by_cases h383 : 383 ≤ q
    · have hqc : (383 : ℚ) ≤ q := by exact_mod_cast h383
      have h1 : 1 + 1 / (q : ℚ) ≤ 384 / 383 := by
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 383) hqc]
      simp only [Kq, if_pos h383]; linarith
    · by_cases h191 : q = 191
      · subst q; norm_num [Kq]
      · by_cases h23 : 23 ≤ q
        · have hqc : (23 : ℚ) ≤ q := by exact_mod_cast h23
          have h1 : 1 + 1 / (q : ℚ) ≤ 24 / 23 := by
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 23) hqc]
          simp only [Kq, if_neg h383, if_neg h191, if_pos h23]; linarith
        · have hqc : (11 : ℚ) ≤ q := by exact_mod_cast qlo
          have h1 : 1 + 1 / (q : ℚ) ≤ 12 / 11 := by
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 11) hqc]
          simp only [Kq, if_neg h383, if_neg h191, if_neg h23]; linarith
  have hweights : ∀ c ∈ P, 1 + 1 / (c : ℚ) ≤ β c ∧ β c ≤ B c := by
    intro c hc
    by_cases c3 : c = 3
    · subst c; dsimp [β, Kq, B]; split_ifs <;> norm_num
    by_cases cq : c = q
    · subst c
      have hbq : β q = min (B q) Kq := by simp [β, hq_not_special.1]
      rw [hbq]
      exact ⟨le_min (one_add_le_B (hP q hc).1.two_le) hKq_ge, min_le_left _ _⟩
    by_cases c7 : c = 7
    · subst c
      simp only [β, if_neg c3, if_neg cq, if_true]
      dsimp [x7, B]; split_ifs <;> norm_num [hc]
    by_cases c13 : c = 13
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_true, B]; norm_num
    by_cases c19 : c = 19
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_true, B]; norm_num
    by_cases c31 : c = 31
    · subst c
      simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_true]
      dsimp [x31, B]; split_ifs <;> norm_num [hc]
    by_cases c37 : c = 37
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_neg c31, if_true, B]; norm_num
    by_cases c61 : c = 61
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_neg c31, if_neg c37, if_true, B]; norm_num
    by_cases c73 : c = 73
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_neg c31, if_neg c37, if_neg c61, if_true, B]; norm_num
    by_cases c79 : c = 79
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_neg c31, if_neg c37, if_neg c61, if_neg c73, if_true, B]; norm_num
    by_cases c103 : c = 103
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_neg c31, if_neg c37, if_neg c61, if_neg c73, if_neg c79, if_true, B]; norm_num
    by_cases c127 : c = 127
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_neg c31, if_neg c37, if_neg c61, if_neg c73, if_neg c79, if_neg c103, if_true, B]; norm_num
    by_cases c157 : c = 157
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_neg c31, if_neg c37, if_neg c61, if_neg c73, if_neg c79, if_neg c103, if_neg c127, if_true, B]; norm_num
    by_cases c313 : c = 313
    · subst c; simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_neg c31, if_neg c37, if_neg c61, if_neg c73, if_neg c79, if_neg c103, if_neg c127, if_neg c157, if_true, B]; norm_num
    simp only [β, if_neg c3, if_neg cq, if_neg c7, if_neg c13, if_neg c19, if_neg c31, if_neg c37, if_neg c61, if_neg c73, if_neg c79, if_neg c103, if_neg c127, if_neg c157, if_neg c313]
    exact ⟨one_add_le_B (hP c hc).1.two_le, le_rfl⟩
  have hpos (c : ℕ) (hc : c ∈ P) : 0 < β c :=
    lt_of_lt_of_le (by positivity) (hweights c hc).1
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({5} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ B c → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hmem c hc hd hmin hdiff
    have hb := (hweights p hmem).2
    by_cases c3 : c = 3
    · subst c
      have hp_eq_q : p = q := s3 3 prime_3 (by decide) (not_mem_five (by decide)) p hmem q qP hd (by omega)
      subst p
      have hbq : β q ≤ Kq := by simp [β, hq_not_special.1]
      have hb3 : β 3 = (4 / 3) * Kq := by simp [β]
      rw [hb3, show (1 : ℚ) + 1 / (3 : ℕ) = 4 / 3 by norm_num]
      exact mul_le_mul_of_nonneg_left hbq (by norm_num)
    by_cases cq : c = q
    · subst c
      have hbq : β q = min (B q) Kq := by simp [β, hq_not_special.1]
      rw [hbq]
      have hpair : 2 * q ≤ p + 1 := by
        obtain ⟨k, hk⟩ := hd
        have hk2 : 2 ≤ k := by
          have hpo := (hP p hmem).1.eq_two_or_odd.resolve_left (hP p hmem).2
          have hqo := (hP q hc).1.eq_two_or_odd.resolve_left (hP q hc).2
          by_contra! hlt; interval_cases k <;> omega
        nlinarith
      have generic : (1 + 1 / (q : ℚ)) * β p ≤ B q :=
        (mul_le_mul_of_nonneg_left hb (by positivity)).trans
          (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_step (hP q hc).1.two_le hpair)
      refine le_min generic ?_
      have hp3 : p ≠ 3 := by rintro rfl; omega
      have hpq : p ≠ q := by rintro rfl; omega
      have hpm := res p hmem hp3 hpq
      have h4q := supplier_q_ge_four_mul (hP p hmem).1 (hP p hmem).2 (hP q hc).1 (hP q hc).2 hpm qmod hd
      by_cases h383 : 383 ≤ q
      · have hp1531 : 1531 ≤ p := by omega
        have hbp : β p ≤ 766 / 765 := hb.trans ((B_anti (by decide : 2 ≤ 1531) hp1531).trans (by norm_num))
        have hqm : 1 + 1 / (q : ℚ) ≤ 384 / 383 := by
          have hqc : (383 : ℚ) ≤ q := by exact_mod_cast h383
          linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 383) hqc]
        simp only [Kq, if_pos h383]
        exact mul_le_mul hqm hbp (hpos p hmem).le (by norm_num)
      · have hq4 := hq_lt383_cases (not_le.mp h383)
        rcases hq4 with rfl | rfl | rfl | rfl
        · have hp43 : 43 ≤ p := by omega
          have hbp : β p ≤ 22 / 21 := hb.trans ((B_anti (by decide : 2 ≤ 43) hp43).trans (by norm_num))
          simp only [Kq, if_neg h383, show (11 : ℕ) ≠ 191 by decide, if_false,
            show ¬ (23 ≤ (11 : ℕ)) by decide]
          have hqm : (1 : ℚ) + 1 / (11 : ℕ) = 12 / 11 := by norm_num
          rw [hqm]; linarith
        · have hp229 : 229 ≤ p := by
            by_contra! hlt
            exact supp23 ⟨p, hlt⟩ (hP p hmem).1 hd hpq hpm
          have hbp : β p ≤ 115 / 114 := hb.trans ((B_anti (by decide : 2 ≤ 229) hp229).trans (by norm_num))
          simp only [Kq, if_neg h383, show (23 : ℕ) ≠ 191 by decide, if_false,
            show (23 : ℕ) ≤ 23 by decide, if_true]
          have hqm : (1 : ℚ) + 1 / (23 : ℕ) = 24 / 23 := by norm_num
          rw [hqm]; linarith
        · have hp187 : 187 ≤ p := by omega
          have hbp : β p ≤ 94 / 93 := hb.trans ((B_anti (by decide : 2 ≤ 187) hp187).trans (by norm_num))
          simp only [Kq, if_neg h383, show (47 : ℕ) ≠ 191 by decide, if_false,
            show 23 ≤ (47 : ℕ) by decide, if_true]
          have hqm : (1 : ℚ) + 1 / (47 : ℕ) = 48 / 47 := by norm_num
          rw [hqm]; linarith
        · have hp4201 : 4201 ≤ p := by
            by_contra! hlt
            exact supp191 ⟨p, hlt⟩ (hP p hmem).1 hd hpq hpm
          have hbp : β p ≤ 2101 / 2100 := hb.trans ((B_anti (by decide : 2 ≤ 4201) hp4201).trans (by norm_num))
          simp only [Kq, if_neg h383, if_true]
          have hqm : (1 : ℚ) + 1 / (191 : ℕ) = 192 / 191 := by norm_num
          rw [hqm]; linarith
    by_cases c7 : c = 7
    · subst c
      have hno3 := clean_supp 7 prime_7 (by decide) p hmem hd
      by_cases h13 : 13 ∈ P
      · have hp13 : p = 13 := s3 7 prime_7 (by decide) (not_mem_five (by decide)) p hmem 13 h13 hd (by decide)
        subst p
        simp [β, c3, cq, hq_not_special.2.2.1.symm, x7, hc, h13]
        norm_num
      · have hp97 : 97 ≤ p := by
          by_contra! hlt
          exact h13 ((supp7_lt_97 ⟨p, hlt⟩ (hP p hmem).1 hd hno3) ▸ hmem)
        have hb7 : β 7 = 7 / 6 := by simp [β, cq, x7, hc, h13]
        rw [hb7]
        exact step_ge (by decide) hp97 hb (by norm_num)
    by_cases c13 : c = 13
    · subst c
      have hno3 := clean_supp 13 prime_13 (by decide) p hmem hd
      have hno7 : ¬ 7 ∣ p + 1 := by
        intro h7p
        have hp13 := s3 7 prime_7 (by decide) (not_mem_five (by decide)) p hmem 13 hc h7p (by decide)
        subst p; omega
      have hb13 : β 13 = (14 / 13) * (42848 / 42333) := by simp [β, cq]
      rw [hb13]
      by_cases hp103 : p = 103
      · subst p
        have hb103 : β 103 = 42848 / 42333 := by simp [β, hq_not_special.2.2.2.2.2.2.2.2.2.1.symm]
        rw [hb103]; norm_num
      · have hp337 : 337 ≤ p := by
          by_contra! hlt
          exact hp103 (supp13_lt_337 ⟨p, hlt⟩ (hP p hmem).1 hd hno3 hno7)
        exact step_ge (by decide) hp337 hb (by norm_num)
    by_cases c19 : c = 19
    · subst c
      have hb19 : β 19 = 800 / 729 := by simp [β, cq]
      rw [hb19]
      by_cases hp37 : p = 37
      · subst p
        have hb37 : β 37 = 760 / 729 := by simp [β, hq_not_special.2.2.2.2.2.1.symm]
        rw [hb37]; norm_num
      · have hp49 : 49 ≤ p := by
          by_contra! hlt
          exact hp37 (supp19_lt_49 ⟨p, hlt⟩ (hP p hmem).1 hd)
        exact step_ge (by decide) hp49 hb (by norm_num)
    by_cases c31 : c = 31
    · subst c
      have hb31 : β 31 = 256 / 243 := by simp [β, cq, x31, hc]
      rw [hb31]
      by_cases hp61 : p = 61
      · subst p
        have hb61 : β 61 = 248 / 243 := by simp [β, hq_not_special.2.2.2.2.2.2.1.symm]
        rw [hb61]; norm_num
      · have hp99 : 99 ≤ p := by
          by_contra! hlt
          exact hp61 (supp31_lt_99 ⟨p, hlt⟩ (hP p hmem).1 hd)
        exact step_ge (by decide) hp99 hb (by norm_num)
    by_cases c37 : c = 37
    · subst c
      have hb37 : β 37 = 760 / 729 := by simp [β, cq]
      rw [hb37]
      by_cases hp73 : p = 73
      · subst p
        have hb73 : β 73 = 740 / 729 := by simp [β, hq_not_special.2.2.2.2.2.2.2.1.symm]
        rw [hb73]; norm_num
      · have hp134 : 134 ≤ p := by
          by_contra! hlt
          exact hp73 (supp37_lt_134 ⟨p, hlt⟩ (hP p hmem).1 hd)
        exact step_ge (by decide) hp134 hb (by norm_num)
    by_cases c61 : c = 61
    · subst c
      have hb61 : β 61 = 248 / 243 := by simp [β, cq]
      rw [hb61]
      have hno3 := clean_supp 61 (by decide) (by decide) p hmem hd
      have hp487 : 487 ≤ p := by
        by_contra! hlt
        exact hno3 (supp61 ⟨p, hlt⟩ (hP p hmem).1 hd)
      exact step_ge (by decide) hp487 hb (by norm_num)
    by_cases c73 : c = 73
    · subst c
      have hb73 : β 73 = 740 / 729 := by simp [β, cq]
      rw [hb73]
      have hno3 := clean_supp 73 (by decide) (by decide) p hmem hd
      have hp1459 : 1459 ≤ p := by
        by_contra! hlt
        rcases supp73 ⟨p, hlt⟩ (hP p hmem).1 hd with h | h
        · exact hno3 h
        · have := hmin 7 prime_7 (by decide) (not_mem_five (by decide)) h; omega
      exact step_ge (by decide) hp1459 hb (by norm_num)
    by_cases c79 : c = 79
    · subst c
      have hp157 : p = 157 := s3 79 prime_79 (by decide) (not_mem_five (by decide)) p hmem 157 h157P hd (by decide)
      subst p
      have hb79 : β 79 = (80 / 79) * (158 / 157) * (314 / 313) := by simp [β, cq]
      have hb157 : β 157 = (158 / 157) * (314 / 313) := by
        simp [β, hq_not_special.2.2.2.2.2.2.2.2.2.2.2.1.symm]
      rw [hb79, hb157]; norm_num
    by_cases c103 : c = 103
    · subst c
      have hb103 : β 103 = 42848 / 42333 := by simp [β, cq]
      rw [hb103]
      have hno3 := clean_supp 103 (by decide) (by decide) p hmem hd
      have hp823 : 823 ≤ p := by
        by_contra! hlt
        rcases supp103 ⟨p, hlt⟩ (hP p hmem).1 hd with h | h
        · exact hno3 h
        · have := hmin 7 prime_7 (by decide) (not_mem_five (by decide)) h; omega
      exact step_ge (by decide) hp823 hb (by norm_num)
    by_cases c127 : c = 127
    · subst c
      have hb127 : β 127 = 1280 / 1269 := by simp [β, cq]
      rw [hb127]
      have hno3 := clean_supp 127 (by decide) (by decide) p hmem hd
      have hp2539 : 2539 ≤ p := by
        by_contra! hlt
        rcases supp127 ⟨p, hlt⟩ (hP p hmem).1 hd with h | h
        · exact hno3 h
        · have := hmin 7 prime_7 (by decide) (not_mem_five (by decide)) h; omega
      exact step_ge (by decide) hp2539 hb (by norm_num)
    by_cases c157 : c = 157
    · subst c
      have hp313 : p = 313 := s3 157 prime_157 (by decide) (not_mem_five (by decide)) p hmem 313 h313P hd (by decide)
      subst p
      have hb157 : β 157 = (158 / 157) * (314 / 313) := by simp [β, cq]
      have hb313 : β 313 = 314 / 313 := by
        simp [β, hq_not_special.2.2.2.2.2.2.2.2.2.2.2.2.symm]
      rw [hb157, hb313]; norm_num
    by_cases c313 : c = 313
    · subst c
      exact (no313 p hmem hd).elim
    exact (hdiff (by simp [β, c3, cq, c7, c13, c19, c31, c37, c61, c73, c79, c103, c127, c157, c313])).elim
  obtain ⟨L, hLP, hleaf, hbalance⟩ := master_gen hP hK54 (by positivity) E β hweights hstep
  let M := L.filter (fun r => ∃ k, r + 1 = 2 ^ k)
  let Z := L.filter (fun r => ¬ ∃ k, r + 1 = 2 ^ k)
  have hb_ge1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [β, Kq]; split_ifs <;> norm_num
    · simp only [β, show (7 : ℕ) ≠ 3 by decide, if_neg hq_not_special.2.1.symm, if_true]
      dsimp [x7]; split_ifs <;> norm_num
    · simp only [β, show (31 : ℕ) ≠ 3 by decide, if_neg hq_not_special.2.2.2.2.1.symm,
        show (31 : ℕ) ≠ 7 by decide, show (31 : ℕ) ≠ 13 by decide, show (31 : ℕ) ≠ 19 by decide, if_true]
      dsimp [x31]; split_ifs <;> norm_num
    · simp [β, hq_not_special.2.2.2.2.2.2.2.2.2.2.1.symm]; norm_num
  have hm_prod := mersenne_bound β M
    (fun r hr => (hP r (hLP (Finset.mem_filter.mp hr).1)).1)
    (fun r hr => (Finset.mem_filter.mp hr).2)
    (fun r hr => ⟨hpos r (hLP (Finset.mem_filter.mp hr).1),
      (hweights r (hLP (Finset.mem_filter.mp hr).1)).2⟩)
    hb_ge1
  let wZ : ℚ := if 19 ∈ P then (800 / 729) * (640 / 639) else 100 / 99
  have hz_prod : ∏ r ∈ Z, β r ≤ ((80 / 79) * (158 / 157) * (314 / 313)) * wZ := by
    let Z' := Z.erase 79
    have hZ'_sub : Z' ⊆ (P.erase 79).erase q := by
      intro r hr
      obtain ⟨hr79, hrZ⟩ := Finset.mem_erase.mp hr
      obtain ⟨hrL, _⟩ := Finset.mem_filter.mp hrZ
      have hrP := hLP hrL
      have hrq : r ≠ q := by
        rintro rfl
        have h3not5 := hleaf r hrL 3 prime_3 (by decide) (by omega)
        simp at h3not5
      exact Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hr79, hrP⟩⟩
    have hZ'_form : ∀ r ∈ Z', ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ j ≤ (r + 1).factorization 5 ∧
        r + 1 = 2 ^ k * 5 ^ j ∧ r % 3 = 1 := by
      intro r hr
      obtain ⟨hr79, hrZ⟩ := Finset.mem_erase.mp hr
      obtain ⟨hrL, hnotM⟩ := Finset.mem_filter.mp hrZ
      have hrP := hLP hrL
      obtain ⟨k, j, hk, hj, heq⟩ := zleaf_form Nat.prime_five (by decide)
        (hP r hrP).1 (hP r hrP).2 (hleaf r hrL) hnotM
      have hj_le : j ≤ (r + 1).factorization 5 :=
        (Nat.prime_five.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mp ⟨2 ^ k, by rw [heq, mul_comm]⟩
      have h5_dvd_r : 5 ∣ r + 1 := by
        simpa using (Nat.prime_five.pow_dvd_iff_le_factorization (k := 1) (by omega : r + 1 ≠ 0)).mpr (by omega)
      have hr3 : r ≠ 3 := by rintro rfl; omega
      have hrq : r ≠ q := (Finset.mem_erase.mp (hZ'_sub hr)).1
      exact ⟨k, j, hk, hj, hj_le, heq, res r hrP hr3 hrq⟩
    have hZ'_card : Z'.card ≤ 2 := by
      have h1 : Z'.card = ∑ _ ∈ Z', 1 := by simp
      have h2 : ∑ _ ∈ Z', 1 ≤ ∑ r ∈ Z', (r + 1).factorization 5 := by
        refine Finset.sum_le_sum fun r hr => ?_
        obtain ⟨_, j, _, hj, hj_le, _, _⟩ := hZ'_form r hr
        omega
      have h3 : ∑ r ∈ Z', (r + 1).factorization 5 ≤ ∑ p ∈ (P.erase 79).erase q, (p + 1).factorization 5 :=
        Finset.sum_le_sum_of_subset_of_nonneg hZ'_sub (fun _ _ _ => Nat.zero_le _)
      omega
    have hZ'_j1 : ∀ r ∈ Z', (r + 1).factorization 5 ≤ 1 →
        (r = 19 ∧ 19 ∈ P ∧ β r = 800 / 729) ∨ (r ≠ 19 ∧ β r ≤ 640 / 639) := by
      intro r hr hv1
      obtain ⟨hr79, hrZ⟩ := Finset.mem_erase.mp hr
      have hrP := hLP (Finset.mem_filter.mp hrZ).1
      obtain ⟨k, j, hk, hj, hj_le, heq, hr3⟩ := hZ'_form r hr
      have hj1 : j = 1 := by omega
      subst hj1
      have heq1 : r + 1 = 2 ^ k * 5 := by simpa using heq
      by_cases hk7 : k ≤ 7
      · rcases leaf5_small (hP r hrP).1 hr3 hk hk7 heq1 with rfl | rfl
        · left
          refine ⟨rfl, hrP, ?_⟩
          simp [β, hq_not_special.2.2.2.1.symm]
        · exact (hr79 rfl).elim
      · right
        have hk8 : 8 ≤ k := by omega
        have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk8
        have hr1279 : 1279 ≤ r := by omega
        exact ⟨by omega, (hweights r hrP).2.trans ((B_anti (by decide : 2 ≤ 1279) hr1279).trans (by norm_num))⟩
    have hZ'_elem : ∀ r ∈ Z', β r ≤ wZ := by
      intro r hr
      have hrmem := hZ'_sub hr
      have hv2 : (r + 1).factorization 5 ≤ 2 :=
        (Finset.single_le_sum (f := fun p : ℕ => (p + 1).factorization 5)
          (fun _ _ => Nat.zero_le _) hrmem).trans hledgerP
      by_cases hv1 : (r + 1).factorization 5 ≤ 1
      · rcases hZ'_j1 r hr hv1 with ⟨_, h19P, hb19⟩ | ⟨_, hbr⟩
        · rw [hb19]; simp only [wZ, if_pos h19P]; norm_num
        · refine hbr.trans ?_; dsimp [wZ]; split_ifs <;> norm_num
      · obtain ⟨_, hrZ⟩ := Finset.mem_erase.mp hr
        have hrP := hLP (Finset.mem_filter.mp hrZ).1
        obtain ⟨k, j, hk, _, hj_le, heq, hr3⟩ := hZ'_form r hr
        have hj2 : j ≤ 2 := hj_le.trans hv2
        by_cases hj_eq1 : j = 1
        · subst hj_eq1
          exfalso
          -- wait: if r + 1 = 2^k * 5, why could v5(r+1) >= 2? Only if 5 | 2^k, impossible!
          have h5not2k : ¬ 5 ∣ 2 ^ k := by
            intro h5
            have := Nat.prime_five.dvd_of_dvd_pow h5
            norm_num at this
          have h25 : 25 ∣ r + 1 := by
            simpa using (Nat.prime_five.pow_dvd_iff_le_factorization (k := 2) (by omega : r + 1 ≠ 0)).mpr (by omega)
          have h5_2k : 5 ∣ 2 ^ k := by
            rcases h25 with ⟨u, hu⟩
            have : 2 ^ k * 5 = 5 * (5 * u) := by linarith [heq]
            exact ⟨u, by linarith⟩
          exact h5not2k h5_2k
        · have hj_is2 : j = 2 := by omega
          subst hj_is2
          have heq2 : r + 1 = 2 ^ k * 25 := by simpa using heq
          by_cases hk7 : k ≤ 7
          · have hr199 := leaf25_small (hP r hrP).1 hr3 hk hk7 heq2
            subst r
            have hb199 : β 199 ≤ 100 / 99 := (hweights 199 hrP).2.trans (by norm_num [B])
            refine hb199.trans ?_; dsimp [wZ]; split_ifs <;> norm_num
          · have hk8 : 8 ≤ k := by omega
            have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk8
            have hr6399 : 6399 ≤ r := by omega
            have hbr : β r ≤ 100 / 99 :=
              (hweights r hrP).2.trans ((B_anti (by decide : 2 ≤ 6399) hr6399).trans (by norm_num))
            refine hbr.trans ?_; dsimp [wZ]; split_ifs <;> norm_num
    have hZ'_prod : ∏ r ∈ Z', β r ≤ wZ := by
      have hc012 : Z'.card = 0 ∨ Z'.card = 1 ∨ Z'.card = 2 := by omega
      rcases hc012 with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]
        dsimp [wZ]; split_ifs <;> norm_num
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha, Finset.prod_singleton]
        exact hZ'_elem a (ha ▸ Finset.mem_singleton_self a)
      · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
        have haZ' : a ∈ Z' := hab_eq ▸ Finset.mem_insert_self a {b}
        have hbZ' : b ∈ Z' := hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hsum_ab : (a + 1).factorization 5 + (b + 1).factorization 5 ≤ 2 := by
          have h3 : ∑ r ∈ Z', (r + 1).factorization 5 ≤ ∑ p ∈ (P.erase 79).erase q, (p + 1).factorization 5 :=
            Finset.sum_le_sum_of_subset_of_nonneg hZ'_sub (fun _ _ _ => Nat.zero_le _)
          rw [hab_eq, Finset.sum_pair hab] at h3
          exact h3.trans hledgerP
        have hva_pos : 1 ≤ (a + 1).factorization 5 := by
          obtain ⟨_, j, _, hj, hj_le, _, _⟩ := hZ'_form a haZ'; omega
        have hvb_pos : 1 ≤ (b + 1).factorization 5 := by
          obtain ⟨_, j, _, hj, hj_le, _, _⟩ := hZ'_form b hbZ'; omega
        have hva1 : (a + 1).factorization 5 ≤ 1 := by omega
        have hvb1 : (b + 1).factorization 5 ≤ 1 := by omega
        rw [hab_eq, Finset.prod_pair hab]
        have hb_pos : 0 ≤ β b := (hpos b (hLP (Finset.mem_filter.mp (Finset.mem_erase.mp hbZ').2).1)).le
        have ha_pos : 0 ≤ β a := (hpos a (hLP (Finset.mem_filter.mp (Finset.mem_erase.mp haZ').2).1)).le
        rcases hZ'_j1 a haZ' hva1 with ⟨ha19, h19P, hba⟩ | ⟨_, hba⟩ <;>
          rcases hZ'_j1 b hbZ' hvb1 with ⟨hb19, h19P', hbb⟩ | ⟨_, hbb⟩
        · exact (hab (ha19.trans hb19.symm)).elim
        · rw [hba]; simp only [wZ, if_pos h19P]
          exact mul_le_mul_of_nonneg_left hbb (by norm_num)
        · rw [hbb, mul_comm]; simp only [wZ, if_pos h19P']
          exact mul_le_mul_of_nonneg_left hba (by norm_num)
        · have hprod_le : β a * β b ≤ (640 / 639) * (640 / 639) :=
            mul_le_mul hba hbb hb_pos (by norm_num)
          refine hprod_le.trans ?_; dsimp [wZ]; split_ifs <;> norm_num
    have hb79_val : β 79 = (80 / 79) * (158 / 157) * (314 / 313) := by
      simp [β, hq_not_special.2.2.2.2.2.2.2.2.1.symm]
    by_cases h79Z : 79 ∈ Z
    · rw [← Finset.mul_prod_erase Z β h79Z, hb79_val]
      exact mul_le_mul_of_nonneg_left hZ'_prod (by norm_num)
    · have heqZ : Z' = Z := by
        ext x
        simp only [Z', Finset.mem_erase, ne_eq]
        exact ⟨fun h => h.2, fun h => ⟨fun hx => h79Z (hx ▸ h), h⟩⟩
      rw [← heqZ]
      exact hZ'_prod.trans (by
        have hwZ_pos : 0 ≤ wZ := by dsimp [wZ]; split_ifs <;> norm_num
        nlinarith)
  have hleaves := mul_le_mul hm_prod hz_prod
    (Finset.prod_nonneg (s := Z) fun r hr => (hpos r (hLP (Finset.mem_filter.mp hr).1)).le)
    (by
      have := hb_ge1.1; have := hb_ge1.2.1; have := hb_ge1.2.2.1; have := hb_ge1.2.2.2
      positivity)
  rw [show (∏ r ∈ M, β r) * ∏ r ∈ Z, β r = ∏ r ∈ L, β r from
    Finset.prod_filter_mul_prod_filter_not L _ β] at hleaves
  have hβ3 : β 3 = (4 / 3) * Kq := by simp [β]
  have hβ7 : β 7 = x7 := by simp [β, hq_not_special.2.1.symm]
  have hβ31 : β 31 = x31 := by simp [β, hq_not_special.2.2.2.2.1.symm]
  have hβ127 : β 127 = 1280 / 1269 := by simp [β, hq_not_special.2.2.2.2.2.2.2.2.2.2.1.symm]
  rw [hβ3, hβ7, hβ31, hβ127] at hleaves
  have hbal2 : 2 ≤ (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((((4 / 3) * Kq * x7 * x31 * (1280 / 1269)) * (2048 / 2047)) *
       (((80 / 79) * (158 / 157) * (314 / 313)) * wZ)) := by
    have hcoeff_pos : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) := by positivity
    have hbal1 : 2 ≤ (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ r ∈ L, β r := by
      simpa using hbalance
    exact hbal1.trans (mul_le_mul_of_nonneg_left hleaves hcoeff_pos)
  have hlt383 : q < 383 := by
    by_contra! hge383
    apply fin5 (by omega : 13 ≤ m) hbal2
    simp only [Kq, if_pos hge383, x7, x31, wZ]
    split_ifs <;> norm_num
  have hne191 : q ≠ 191 := by
    intro h191
    apply fin5 (by omega : 13 ≤ m) hbal2
    simp only [Kq, if_neg (not_le.mpr hlt383), if_pos h191, x7, x31, wZ]
    split_ifs <;> norm_num
  have hlt191 : q < 191 := by
    rcases hq_lt383_cases hlt383 with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact (hne191 rfl).elim
  have h7P : 7 ∈ P := by
    by_contra hn7
    apply fin5 (by omega : 13 ≤ m) hbal2
    simp only [x7, if_neg hn7, Kq, if_neg (not_le.mpr hlt383), if_neg hne191, x31, wZ]
    split_ifs <;> norm_num
  refine ⟨hlt191, h7P, ?_⟩
  intro h23q
  have h13P : 13 ∈ P := by
    by_contra hn13
    apply fin5 (by omega : 13 ≤ m) hbal2
    simp only [x7, if_pos h7P, if_neg hn13, Kq, if_neg (not_le.mpr hlt383), if_neg hne191, if_pos h23q, x31, wZ]
    split_ifs <;> norm_num
  have h19P : 19 ∈ P := by
    by_contra hn19
    apply fin5 (by omega : 13 ≤ m) hbal2
    simp only [wZ, if_neg hn19, Kq, if_neg (not_le.mpr hlt383), if_neg hne191, if_pos h23q, x7, x31]
    split_ifs <;> norm_num
  have h31P : 31 ∈ P := by
    by_contra hn31
    apply fin5 (by omega : 13 ≤ m) hbal2
    simp only [x31, if_neg hn31, Kq, if_neg (not_le.mpr hlt383), if_neg hne191, if_pos h23q, x7, wZ]
    split_ifs <;> norm_num
  exact ⟨h13P, h19P, h31P⟩

private theorem four_pow_add_one_dvd {m d : ℕ} (hm4 : m % 4 = 2) (hd : d.Prime) (hd2 : d ≠ 2)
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

private def pow4Mod (qw : ℕ) : ℕ → ℕ
  | 0 => 1 % qw
  | k + 1 => (4 * pow4Mod qw k) % qw

private theorem pow4Mod_eq (qw d : ℕ) : pow4Mod qw d = 4 ^ d % qw := by
  induction d with
  | zero => simp [pow4Mod]
  | succ k ih => simp [pow4Mod, ih, pow_succ', Nat.mul_mod]

private theorem dvd_four_pow_add_one {qw d : ℕ} (h : (pow4Mod qw d + 1) % qw = 0) :
    qw ∣ 4 ^ d + 1 := by
  rw [pow4Mod_eq, Nat.mod_add_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem obs_m_mod3 {m d q qw : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1)
    (hd : d.Prime) (hd2 : d ≠ 2) (hqw : qw.Prime) (hqw2 : qw ≠ 2) (hqw5 : qw ≠ 5)
    (hqwq : qw ≠ q) (hdiv : (pow4Mod qw d + 1) % qw = 0) (h3qw : 3 ∣ qw + 1) : ¬ d ∣ m := by
  intro hdm
  have hqm : qw ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv).trans (four_pow_add_one_dvd hm4 hd hd2 hdm)
  have hqwP : qw ∈ P := s2 qw hqw hqw2 (not_mem_five hqw5) hqm
  exact cleanQ qw hqwP hqwq h3qw

private theorem obs_m_seven {m d qw : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (h13P : 13 ∈ P)
    (hd : d.Prime) (hd2 : d ≠ 2) (hqw : qw.Prime) (hqw2 : qw ≠ 2) (hqw5 : qw ≠ 5) (hqw13 : qw ≠ 13)
    (hdiv : (pow4Mod qw d + 1) % qw = 0) (h7qw : 7 ∣ qw + 1) : ¬ d ∣ m := by
  intro hdm
  have hqm : qw ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv).trans (four_pow_add_one_dvd hm4 hd hd2 hdm)
  have hqwP : qw ∈ P := s2 qw hqw hqw2 (not_mem_five hqw5) hqm
  exact hqw13 (s3 7 prime_7 (by decide) (not_mem_five (by decide)) qw hqwP 13 h13P h7qw (by decide))

private theorem obs_m_chain {m d q qw rw : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1)
    (hd : d.Prime) (hd2 : d ≠ 2) (hqw : qw.Prime) (hqw2 : qw ≠ 2) (hqw5 : qw ≠ 5)
    (hrw : rw.Prime) (hrw2 : rw ≠ 2) (hrw5 : rw ≠ 5) (hrwq : rw ≠ q)
    (hdiv : (pow4Mod qw d + 1) % qw = 0) (hrw_qw : rw ∣ qw + 1) (h3rw : 3 ∣ rw + 1) : ¬ d ∣ m := by
  intro hdm
  have hqm : qw ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv).trans (four_pow_add_one_dvd hm4 hd hd2 hdm)
  have hqwP : qw ∈ P := s2 qw hqw hqw2 (not_mem_five hqw5) hqm
  have hrwP : rw ∈ P := s1 rw hrw hrw2 (not_mem_five hrw5) qw hqwP hrw_qw
  exact cleanQ rw hrwP hrwq h3rw

private theorem obs_m_pairlock {m d q1 q2 : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (s4 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (hd : d.Prime) (hd2 : d ≠ 2)
    (hq1 : q1.Prime) (hq1_2 : q1 ≠ 2) (hq1_5 : q1 ≠ 5)
    (hq2 : q2.Prime) (hq2_2 : q2 ≠ 2) (hq2_5 : q2 ≠ 5)
    (hdiv1 : (pow4Mod q1 d + 1) % q1 = 0)
    (hdiv2 : (pow4Mod q2 d + 1) % q2 = 0)
    (hlink : q1 ∣ q2 + 1) : ¬ d ∣ m := by
  intro hdm
  have h4d := four_pow_add_one_dvd hm4 hd hd2 hdm
  have hq1m : q1 ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv1).trans h4d
  have hq2m : q2 ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv2).trans h4d
  have hq2P : q2 ∈ P := s2 q2 hq2 hq2_2 (not_mem_five hq2_5) hq2m
  exact s4 q1 hq1 hq1_2 (not_mem_five hq1_5) hq1m q2 hq2P hlink

set_option maxRecDepth 20000 in
private theorem not_dvd_m_5 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 5 ∣ m :=
  obs_m_mod3 (qw := 41) hm4 s2 cleanQ prime_5 (by decide) prime_41 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_7 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 7 ∣ m :=
  obs_m_mod3 (qw := 113) hm4 s2 cleanQ prime_7 (by decide) prime_113 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_11 {m : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (h13P : 13 ∈ P) : ¬ 11 ∣ m :=
  obs_m_seven (qw := 2113) hm4 s2 s3 h13P prime_11 (by decide) prime_2113 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_13 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 13 ∣ m :=
  obs_m_mod3 (qw := 53) hm4 s2 cleanQ prime_13 (by decide) prime_53 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_17 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 17 ∣ m :=
  obs_m_mod3 (qw := 137) hm4 s2 cleanQ prime_17 (by decide) prime_137 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_19 {m : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (s4 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) : ¬ 19 ∣ m :=
  obs_m_pairlock (q1 := 229) (q2 := 457) hm4 s2 s4 prime_19 (by decide)
    prime_229 (by decide) (by decide) prime_457 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_23 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 23 ∣ m :=
  obs_m_mod3 (qw := 1013) hm4 s2 cleanQ prime_23 (by decide) prime_1013 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_29 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 29 ∣ m :=
  obs_m_mod3 (qw := 107367629) hm4 s2 cleanQ prime_29 (by decide) prime_107367629 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_31 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 31 ∣ m :=
  obs_m_mod3 (qw := 8681) hm4 s2 cleanQ prime_31 (by decide) prime_8681 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_37 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 37 ∣ m :=
  obs_m_mod3 (qw := 149) hm4 s2 cleanQ prime_37 (by decide) prime_149 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_41 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 41 ∣ m :=
  obs_m_mod3 (qw := 10169) hm4 s2 cleanQ prime_41 (by decide) prime_10169 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_43 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 43 ∣ m :=
  obs_m_mod3 (qw := 173) hm4 s2 cleanQ prime_43 (by decide) prime_173 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_47 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 47 ∣ m :=
  obs_m_mod3 (qw := 3761) hm4 s2 cleanQ prime_47 (by decide) prime_3761 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_53 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 53 ∣ m :=
  obs_m_chain (qw := 15358129) (rw := 1535813) hm4 s1 s2 cleanQ prime_53 (by decide) prime_15358129 (by decide) (by decide)
    prime_1535813 (by decide) (by decide) (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_59 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 59 ∣ m :=
  obs_m_mod3 (qw := 1181) hm4 s2 cleanQ prime_59 (by decide) prime_1181 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_61 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 61 ∣ m :=
  obs_m_mod3 (qw := 1709) hm4 s2 cleanQ prime_61 (by decide) prime_1709 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_67 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 67 ∣ m :=
  obs_m_mod3 (qw := 269) hm4 s2 cleanQ prime_67 (by decide) prime_269 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_71 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 71 ∣ m :=
  obs_m_mod3 (qw := 569) hm4 s2 cleanQ prime_71 (by decide) prime_569 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_73 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 73 ∣ m :=
  obs_m_mod3 (qw := 293) hm4 s2 cleanQ prime_73 (by decide) prime_293 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_79 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 79 ∣ m :=
  obs_m_mod3 (qw := 317) hm4 s2 cleanQ prime_79 (by decide) prime_317 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_83 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 83 ∣ m :=
  obs_m_mod3 (qw := 46202197673) hm4 s2 cleanQ prime_83 (by decide) prime_46202197673 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_89 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 89 ∣ m :=
  obs_m_chain (qw := 1069) (rw := 107) hm4 s1 s2 cleanQ prime_89 (by decide) prime_1069 (by decide) (by decide)
    prime_107 (by decide) (by decide) (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_97 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 97 ∣ m :=
  obs_m_mod3 (qw := 389) hm4 s2 cleanQ prime_97 (by decide) prime_389 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_101 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 101 ∣ m :=
  obs_m_mod3 (qw := 809) hm4 s2 cleanQ prime_101 (by decide) prime_809 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_103 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 103 ∣ m :=
  obs_m_mod3 (qw := 41201) hm4 s2 cleanQ prime_103 (by decide) prime_41201 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_107 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 107 ∣ m :=
  obs_m_mod3 (qw := 857) hm4 s2 cleanQ prime_107 (by decide) prime_857 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_109 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 109 ∣ m :=
  obs_m_mod3 (qw := 5669) hm4 s2 cleanQ prime_109 (by decide) prime_5669 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_113 {m : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (h13P : 13 ∈ P) : ¬ 113 ∣ m :=
  obs_m_seven (qw := 58309) hm4 s2 s3 h13P prime_113 (by decide) prime_58309 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_127 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 127 ∣ m :=
  obs_m_mod3 (qw := 509) hm4 s2 cleanQ prime_127 (by decide) prime_509 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem not_dvd_m_131 {m q : ℕ} {P : Finset ℕ} (hm4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ P)
    (cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1) (hq_tri : q = 11 ∨ q = 23 ∨ q = 47) : ¬ 131 ∣ m :=
  obs_m_mod3 (qw := 269665073) hm4 s2 cleanQ prime_131 (by decide) prime_269665073 (by decide) (by decide)
    (by rcases hq_tri with rfl | rfl | rfl <;> decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
private theorem primes_ge5_lt_137 :
    ∀ i : Fin 137, (i : ℕ).Prime → 5 ≤ (i : ℕ) →
      (i : ℕ) = 5 ∨ (i : ℕ) = 7 ∨ (i : ℕ) = 11 ∨ (i : ℕ) = 13 ∨ (i : ℕ) = 17 ∨ (i : ℕ) = 19 ∨ (i : ℕ) = 23 ∨ (i : ℕ) = 29 ∨ (i : ℕ) = 31 ∨ (i : ℕ) = 37 ∨ (i : ℕ) = 41 ∨ (i : ℕ) = 43 ∨ (i : ℕ) = 47 ∨ (i : ℕ) = 53 ∨ (i : ℕ) = 59 ∨ (i : ℕ) = 61 ∨ (i : ℕ) = 67 ∨ (i : ℕ) = 71 ∨ (i : ℕ) = 73 ∨ (i : ℕ) = 79 ∨ (i : ℕ) = 83 ∨ (i : ℕ) = 89 ∨ (i : ℕ) = 97 ∨ (i : ℕ) = 101 ∨ (i : ℕ) = 103 ∨ (i : ℕ) = 107 ∨ (i : ℕ) = 109 ∨ (i : ℕ) = 113 ∨ (i : ℕ) = 127 ∨ (i : ℕ) = 131 := by
  decide

private theorem reduce_ledger_after_19 {n q : ℕ}
    (hq : q = 23 ∨ q = 47)
    (h19_pf : 19 ∈ n.primeFactors)
    (hledger : ∑ p ∈ (((n.primeFactors.erase 2).erase 5).erase 79).erase q, (p + 1).factorization 5 ≤ 2) :
    ∑ p ∈ ((((n.primeFactors.erase 2).erase 5).erase 79).erase q).erase 19, (p + 1).factorization 5 ≤ 1 := by
  let S := (((n.primeFactors.erase 2).erase 5).erase 79).erase q
  have h19q : 19 ≠ q := by rcases hq with rfl | rfl <;> decide
  have h19S : 19 ∈ S := by simp [S, Finset.mem_erase, h19q, h19_pf]
  have hsum := Finset.sum_erase_add S (fun p : ℕ => (p + 1).factorization 5) h19S
  have hv19 : 1 ≤ (19 + 1).factorization 5 :=
    Nat.prime_five.factorization_pos_of_dvd (by decide) (by decide)
  change ∑ p ∈ S, (p + 1).factorization 5 ≤ 2 at hledger
  change ∑ p ∈ S.erase 19, (p + 1).factorization 5 ≤ 1
  omega

private theorem cleanQ_of_resP {q : ℕ} {P : Finset ℕ}
    (resP : ∀ p ∈ P, p ≠ 3 → p ≠ q → p % 3 = 1) :
    ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1 := by
  intro p hp pq h3p
  by_cases p3 : p = 3
  · subst p; omega
  · have := resP p hp p3 pq; omega

private theorem build_core11 {S : Finset ℕ}
    (h3 : 3 ∈ S) (h7 : 7 ∈ S) (h11 : 11 ∈ S) (h79 : 79 ∈ S) (h157 : 157 ∈ S) (h313 : 313 ∈ S) :
    ({3, 7, 11, 79, 157, 313} : Finset ℕ) ⊆ S := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem build_core23 {S : Finset ℕ}
    (h3 : 3 ∈ S) (h7 : 7 ∈ S) (h13 : 13 ∈ S) (h19 : 19 ∈ S) (h23 : 23 ∈ S)
    (h31 : 31 ∈ S) (h79 : 79 ∈ S) (h157 : 157 ∈ S) (h313 : 313 ∈ S) :
    ({3, 7, 13, 19, 23, 31, 79, 157, 313} : Finset ℕ) ⊆ S := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem build_core47 {S : Finset ℕ}
    (h3 : 3 ∈ S) (h7 : 7 ∈ S) (h13 : 13 ∈ S) (h19 : 19 ∈ S) (h31 : 31 ∈ S)
    (h47 : 47 ∈ S) (h79 : 79 ∈ S) (h157 : 157 ∈ S) (h313 : 313 ∈ S) :
    ({3, 7, 13, 19, 31, 47, 79, 157, 313} : Finset ℕ) ⊆ S := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ d : ℕ, d.Prime → 5 ≤ d → d < 137 → d ≠ 11 → d ≠ 113 → ¬ d ∣ padicValNat 2 n) →
    ({3, 7, 11, 79, 157, 313} : Finset ℕ) ⊆ n.primeFactors →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 11} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ (((n.primeFactors.erase 2).erase 5).erase 79).erase 11, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ d : ℕ, d.Prime → 5 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    ({3, 7, 13, 19, 23, 31, 79, 157, 313} : Finset ℕ) ⊆ n.primeFactors →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 23} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((((n.primeFactors.erase 2).erase 5).erase 79).erase 23).erase 19, (p + 1).factorization 5 ≤ 1 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ d : ℕ, d.Prime → 5 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    ({3, 7, 13, 19, 31, 47, 79, 157, 313} : Finset ℕ) ⊆ n.primeFactors →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 47} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((((n.primeFactors.erase 2).erase 5).erase 79).erase 47).erase 19, (p + 1).factorization 5 ≤ 1 →
    padicValNat 2 n ≤ A

section
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  intro q hq hq2 hq5 hq3 _ hq18 hqSmooth hqval5
  obtain ⟨qlo, qmod, hq_lt383_cases⟩ := q_smooth_form hq hq2 hq5 hq3 hq18 hqSmooth hqval5
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hrepeat he hm4 hm128 hqn h3n h79n h157n h313n hres hledger
  obtain ⟨hP, _, E⟩ := setup hn hrepeat
  rw [he] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  have memP (r : ℕ) : r ∈ P ↔ r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ 5 := by
    simp [P, and_assoc, and_left_comm, and_comm]
  have hpos_n : 0 < n := hn.2
  have qP : q ∈ P := (memP q).mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos_n.ne'⟩, hq2, hq5⟩
  have h3P : 3 ∈ P := (memP 3).mpr ⟨Nat.mem_primeFactors.mpr ⟨prime_3, h3n, hpos_n.ne'⟩, by decide, by decide⟩
  have h79P : 79 ∈ P := (memP 79).mpr ⟨Nat.mem_primeFactors.mpr ⟨prime_79, h79n, hpos_n.ne'⟩, by decide, by decide⟩
  have h157P : 157 ∈ P := (memP 157).mpr ⟨Nat.mem_primeFactors.mpr ⟨prime_157, h157n, hpos_n.ne'⟩, by decide, by decide⟩
  have h313P : 313 ∈ P := (memP 313).mpr ⟨Nat.mem_primeFactors.mpr ⟨prime_313, h313n, hpos_n.ne'⟩, by decide, by decide⟩
  have resP : ∀ p ∈ P, p ≠ 3 → p ≠ q → p % 3 = 1 := by
    intro p hp p3 pq
    obtain ⟨hpf, hp2, hp5⟩ := (memP p).mp hp
    exact hres p (hP p hp).1 (Nat.dvd_of_mem_primeFactors hpf) (by simp [hp2, hp5, p3, pq])
  have hledgerP : ∑ p ∈ (P.erase 79).erase q, (p + 1).factorization 5 ≤ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)).trans hledger
    intro p hp
    obtain ⟨pq, hp1⟩ := Finset.mem_erase.mp hp
    obtain ⟨p79, hpP⟩ := Finset.mem_erase.mp hp1
    obtain ⟨hpf, hp2, hp5⟩ := (memP p).mp hpP
    simp [Finset.mem_erase, pq, p79, hp2, hp5, hpf]
  obtain ⟨hlt191, h7P, hge23_trunk⟩ :=
    master_envelope_h1 hP E hm128 qP qlo qmod hq_lt383_cases hqSmooth h157P h313P resP hledgerP
  have hq_tri : q = 11 ∨ q = 23 ∨ q = 47 := by
    rcases hq_lt383_cases (lt_trans hlt191 (by decide : 191 < 383)) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact (lt_irrefl 191 hlt191).elim
  obtain ⟨s1, s2, s3, s4, _, _, _, _⟩ := facts hP hK54 E
  have cleanQ : ∀ p ∈ P, p ≠ q → ¬ 3 ∣ p + 1 := cleanQ_of_resP resP
  rcases hq_tri with rfl | rfl | rfl
  · have hq_tri : (11 : ℕ) = 11 ∨ (11 : ℕ) = 23 ∨ (11 : ℕ) = 47 := Or.inl rfl
    have hno11 : ∀ d : ℕ, d.Prime → 5 ≤ d → d < 137 → d ≠ 11 → d ≠ 113 → ¬ d ∣ padicValNat 2 n := by
      intro d hd hd5 hlt hne11 hne113 hdm
      rcases primes_ge5_lt_137 ⟨d, hlt⟩ hd hd5 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        change d = _ at h <;> subst h
      · exact not_dvd_m_5 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_7 hm4 s2 cleanQ hq_tri hdm
      · exact absurd rfl hne11
      · exact not_dvd_m_13 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_17 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_19 hm4 s2 s4 hdm
      · exact not_dvd_m_23 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_29 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_31 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_37 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_41 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_43 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_47 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_53 hm4 s1 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_59 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_61 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_67 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_71 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_73 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_79 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_83 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_89 hm4 s1 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_97 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_101 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_103 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_107 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_109 hm4 s2 cleanQ hq_tri hdm
      · exact absurd rfl hne113
      · exact not_dvd_m_127 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_131 hm4 s2 cleanQ hq_tri hdm
    have hcore11 := build_core11 ((memP 3).mp h3P).1 ((memP 7).mp h7P).1 ((memP 11).mp qP).1
      ((memP 79).mp h79P).1 ((memP 157).mp h157P).1 ((memP 313).mp h313P).1
    exact (hA1 n hn hrepeat he hm4 hm128 hno11 hcore11 hres hledger).trans (le_max_left A1 _)
  · obtain ⟨h13P, h19P, h31P⟩ := hge23_trunk (by decide : 23 ≤ 23)
    have hq_tri : (23 : ℕ) = 11 ∨ (23 : ℕ) = 23 ∨ (23 : ℕ) = 47 := Or.inr (Or.inl rfl)
    have hno23 : ∀ d : ℕ, d.Prime → 5 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n := by
      intro d hd hd5 hlt hdm
      rcases primes_ge5_lt_137 ⟨d, hlt⟩ hd hd5 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        change d = _ at h <;> subst h
      · exact not_dvd_m_5 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_7 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_11 hm4 s2 s3 h13P hdm
      · exact not_dvd_m_13 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_17 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_19 hm4 s2 s4 hdm
      · exact not_dvd_m_23 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_29 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_31 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_37 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_41 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_43 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_47 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_53 hm4 s1 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_59 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_61 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_67 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_71 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_73 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_79 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_83 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_89 hm4 s1 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_97 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_101 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_103 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_107 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_109 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_113 hm4 s2 s3 h13P hdm
      · exact not_dvd_m_127 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_131 hm4 s2 cleanQ hq_tri hdm
    have hcore23 := build_core23 ((memP 3).mp h3P).1 ((memP 7).mp h7P).1 ((memP 13).mp h13P).1
      ((memP 19).mp h19P).1 ((memP 23).mp qP).1 ((memP 31).mp h31P).1
      ((memP 79).mp h79P).1 ((memP 157).mp h157P).1 ((memP 313).mp h313P).1
    have hled23 := reduce_ledger_after_19 (Or.inl rfl) ((memP 19).mp h19P).1 hledger
    exact (hA2 n hn hrepeat he hm4 hm128 hno23 hcore23 hres hled23).trans
      ((le_max_left A2 A3).trans (le_max_right A1 _))
  · obtain ⟨h13P, h19P, h31P⟩ := hge23_trunk (by decide : 23 ≤ 47)
    have hq_tri : (47 : ℕ) = 11 ∨ (47 : ℕ) = 23 ∨ (47 : ℕ) = 47 := Or.inr (Or.inr rfl)
    have hno47 : ∀ d : ℕ, d.Prime → 5 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n := by
      intro d hd hd5 hlt hdm
      rcases primes_ge5_lt_137 ⟨d, hlt⟩ hd hd5 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        change d = _ at h <;> subst h
      · exact not_dvd_m_5 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_7 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_11 hm4 s2 s3 h13P hdm
      · exact not_dvd_m_13 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_17 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_19 hm4 s2 s4 hdm
      · exact not_dvd_m_23 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_29 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_31 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_37 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_41 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_43 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_47 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_53 hm4 s1 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_59 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_61 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_67 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_71 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_73 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_79 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_83 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_89 hm4 s1 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_97 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_101 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_103 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_107 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_109 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_113 hm4 s2 s3 h13P hdm
      · exact not_dvd_m_127 hm4 s2 cleanQ hq_tri hdm
      · exact not_dvd_m_131 hm4 s2 cleanQ hq_tri hdm
    have hcore47 := build_core47 ((memP 3).mp h3P).1 ((memP 7).mp h7P).1 ((memP 13).mp h13P).1
      ((memP 19).mp h19P).1 ((memP 31).mp h31P).1 ((memP 47).mp qP).1
      ((memP 79).mp h79P).1 ((memP 157).mp h157P).1 ((memP 313).mp h313P).1
    have hled47 := reduce_ledger_after_19 (Or.inr rfl) ((memP 19).mp h19P).1 hledger
    exact (hA3 n hn hrepeat he hm4 hm128 hno47 hcore47 hres hled47).trans
      ((le_max_right A2 A3).trans (le_max_right A1 _))
end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1
