import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @7fff-zip (building on @xlh1551's five-supplier framework)

/-!
# Binary-exponent small-prime sieve and supplier case split for `z = 5, e ≡ 2 (mod 4)`

Starting from the five-supplier hypothesis `p ∈ {11, 23, 29, 47, 59}` and the seed congruence
`q % 12 = 1` on `2 ^ m + 1` and `5 ^ e + 1` (with `m = padicValNat 2 n`, `m % 4 = 2`), we prove:
1. `3 ∣ n`, and `p` is the unique prime `≡ 2 (mod 3)` outside `{2, 5}` dividing `n`.
2. Every odd prime `d < 137` (`3 ≤ d ≤ 131`) is excluded from dividing `m`: 26 primes via a
   certified divisor `q ∣ 4 ^ d + 1` with `q % 12 ≠ 1`, `d ∈ {11, 113}` via collision at `7`,
   `d = 19` via binary-seed lock on `(229, 457)`, `d = 89` via `1069 → 107 → 3`, and `d = 3` via
   `m % 12 ≠ 6`. Since `m % 4 = 2` and `16 ≤ m`, `m / 2` has smallest prime factor `≥ 137`, so
   `274 ≤ m`.
3. Disjoint decomposition into `p = 11` (`H1`), `p = 23` (`H2`), `p = 29` (`H3`), and
   `p ∈ [47, 59]` (`H4`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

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

set_option maxRecDepth 25000 in
private theorem prime_107367629 : Nat.Prime 107367629 := by
  apply prime_of_cert 107367629 3 [2, 2, 29, 113, 8191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_128657 : Nat.Prime 128657 := by
  apply prime_of_cert 128657 6 [2, 2, 2, 2, 11, 17, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_269665073 : Nat.Prime 269665073 := by
  apply prime_of_cert 269665073 3 [2, 2, 2, 2, 131, 128657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_128657
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_586477649 : Nat.Prime 586477649 := by
  apply prime_of_cert 586477649 3 [2, 2, 2, 2, 53, 181, 3821] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_1054267 : Nat.Prime 1054267 := by
  apply prime_of_cert 1054267 2 [2, 3, 29, 73, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_69581623 : Nat.Prime 69581623 := by
  apply prime_of_cert 69581623 5 [2, 3, 11, 1054267] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | exact prime_1054267
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_46202197673 : Nat.Prime 46202197673 := by
  apply prime_of_cert 46202197673 3 [2, 2, 2, 83, 69581623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_69581623
    | norm_num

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

private theorem not_three_dvd_m {m : ℕ} (ha4 : m % 4 = 2) (m12 : m % 12 ≠ 6) : ¬ 3 ∣ m := by
  omega

private theorem obs_mod12 {m e d q : ℕ} (ha4 : m % 4 = 2)
    (primeClass : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → (q ∣ 2 ^ m + 1 ∨ q ∣ 5 ^ e + 1) → q % 12 = 1)
    (hd : d.Prime) (hd2 : d ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq12 : q % 12 ≠ 1)
    (hdiv : (pow4Mod q d + 1) % q = 0) : ¬ d ∣ m := by
  intro hdm
  have hqm : q ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv).trans (four_pow_add_one_dvd ha4 hd hd2 hdm)
  exact hq12 (primeClass q hq hq2 hq5 (Or.inl hqm))

private theorem obs_seven {S : Finset ℕ} {m d q : ℕ} (ha4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ S)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ p ∈ S, ∀ p' ∈ S, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (h13S : 13 ∈ S) (hd : d.Prime) (hd2 : d ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq13 : q ≠ 13) (h7q : 7 ∣ q + 1)
    (hdiv : (pow4Mod q d + 1) % q = 0) : ¬ d ∣ m := by
  intro hdm
  have hqm : q ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv).trans (four_pow_add_one_dvd ha4 hd hd2 hdm)
  have hqS : q ∈ S := s2 q hq hq2 (fun h => hq5 (Finset.mem_singleton.mp h)) hqm
  exact hq13 (s3 7 (by norm_num) (by norm_num) (by simp) q hqS 13 h13S h7q (by norm_num))

private theorem obs_pairlock {S : Finset ℕ} {m d q1 q2 : ℕ} (ha4 : m % 4 = 2)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ S)
    (s4 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → ∀ p ∈ S, ¬ c ∣ p + 1)
    (hd : d.Prime) (hd2 : d ≠ 2)
    (hq1 : q1.Prime) (hq1_2 : q1 ≠ 2) (hq1_5 : q1 ≠ 5)
    (hq2 : q2.Prime) (hq2_2 : q2 ≠ 2) (hq2_5 : q2 ≠ 5)
    (hdiv1 : (pow4Mod q1 d + 1) % q1 = 0) (hdiv2 : (pow4Mod q2 d + 1) % q2 = 0)
    (hstep : q1 ∣ q2 + 1) : ¬ d ∣ m := by
  intro hdm
  have hdvd := four_pow_add_one_dvd ha4 hd hd2 hdm
  have hq1m : q1 ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv1).trans hdvd
  have hq2m : q2 ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv2).trans hdvd
  have hq2S : q2 ∈ S := s2 q2 hq2 hq2_2 (fun h => hq2_5 (Finset.mem_singleton.mp h)) hq2m
  exact s4 q1 hq1 hq1_2 (fun h => hq1_5 (Finset.mem_singleton.mp h)) hq1m q2 hq2S hstep

private theorem obs_chain3 {S : Finset ℕ} {m p d q r : ℕ} (ha4 : m % 4 = 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ x ∈ S, c ∣ x + 1 → c ∈ S)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ S)
    (only : ∀ y ∈ S, 3 ∣ y + 1 → y = p) (hpr : r ≠ p)
    (hd : d.Prime) (hd2 : d ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hdiv : (pow4Mod q d + 1) % q = 0) (hrq : r ∣ q + 1) (h3r : 3 ∣ r + 1) : ¬ d ∣ m := by
  intro hdm
  have hqm : q ∣ 2 ^ m + 1 := (dvd_four_pow_add_one hdiv).trans (four_pow_add_one_dvd ha4 hd hd2 hdm)
  have hqS : q ∈ S := s2 q hq hq2 (fun h => hq5 (Finset.mem_singleton.mp h)) hqm
  have hrS : r ∈ S := s1 r hr hr2 (fun h => hr5 (Finset.mem_singleton.mp h)) q hqS hrq
  exact hpr (only r hrS h3r)

private theorem odd_primes_lt_137 :
    ((List.range 137).filter (fun d => decide (3 ≤ d ∧ Nat.Prime d))) =
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] := by
  decide +kernel

private theorem binary_sieve_lt_137 {S : Finset ℕ} {m e p : ℕ} (ha4 : m % 4 = 2) (m12 : m % 12 ≠ 6)
    (primeClass : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → (q ∣ 2 ^ m + 1 ∨ q ∣ 5 ^ e + 1) → q % 12 = 1)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ x ∈ S, c ∣ x + 1 → c ∈ S)
    (s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → c ∈ S)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → ∀ x ∈ S, ∀ x' ∈ S, c ∣ x + 1 → c ∣ x' + 1 → x = x')
    (s4 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 2 ^ m + 1 → ∀ x ∈ S, ¬ c ∣ x + 1)
    (h13S : 13 ∈ S) (only : ∀ y ∈ S, 3 ∣ y + 1 → y = p) (hp107 : 107 ≠ p) :
    ∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ m := by
  intro d hd h3 hlt
  have hmem : d ∈ ((List.range 137).filter (fun x => decide (3 ≤ x ∧ Nat.Prime x))) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hlt, decide_eq_true ⟨h3, hd⟩⟩
  rw [odd_primes_lt_137] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_three_dvd_m ha4 m12
  · exact obs_mod12 (q := 41) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 29) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_seven ha4 s2 s3 h13S (q := 2113) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 53) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 137) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_pairlock ha4 s2 s4 (by norm_num) (by norm_num) (q1 := 229) (q2 := 457) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  · exact obs_mod12 (q := 1013) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 107367629) ha4 primeClass (by norm_num) (by norm_num) prime_107367629 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 8681) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 149) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 10169) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 173) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 3761) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 586477649) ha4 primeClass (by norm_num) (by norm_num) prime_586477649 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 1181) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 1709) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 269) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 569) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 293) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 317) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 46202197673) ha4 primeClass (by norm_num) (by norm_num) prime_46202197673 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_chain3 ha4 s1 s2 only hp107 (by norm_num) (by norm_num) (q := 1069) (r := 107) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact obs_mod12 (q := 389) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 809) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 41201) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 857) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 5669) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_seven ha4 s2 s3 h13S (q := 58309) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 509) ha4 primeClass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact obs_mod12 (q := 269665073) ha4 primeClass (by norm_num) (by norm_num) prime_269665073 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem m_ge_274 {m : ℕ} (ha4 : m % 4 = 2) (hm16 : 16 ≤ m)
    (hno : ∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ m) : 274 ≤ m := by
  let u := m / 2
  have hm2 : m = 2 * u := by omega
  have hu_gt1 : u ≠ 1 := by omega
  have hu_odd : u % 2 = 1 := by omega
  let d := u.minFac
  have hd_prime : d.Prime := Nat.minFac_prime hu_gt1
  have hd_dvd_u : d ∣ u := Nat.minFac_dvd u
  have hd_dvd_m : d ∣ m := hm2 ▸ dvd_mul_of_dvd_right hd_dvd_u 2
  have hd_ne2 : d ≠ 2 := by
    intro h2
    have : 2 ∣ u := h2 ▸ hd_dvd_u
    omega
  have hd_ge3 : 3 ≤ d := by
    have := hd_prime.two_le
    omega
  have hd_ge137 : 137 ≤ d := by
    by_contra hlt
    exact hno d hd_prime hd_ge3 (Nat.lt_of_not_ge hlt) hd_dvd_m
  have hu_pos : 0 < u := by omega
  have hd_le_u : d ≤ u := Nat.le_of_dvd hu_pos hd_dvd_u
  omega

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 →
    3 ∣ n → 7 ∣ n → 13 ∣ n →
    padicValNat 2 n % 12 ≠ 6 →
    n.factorization 5 % 668 ≠ 334 →
    274 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
      (q ∣ 2 ^ (padicValNat 2 n) + 1 ∨ q ∣ 5 ^ n.factorization 5 + 1) → q % 12 = 1) →
    11 ∣ n → (¬ 11 ∣ 2 ^ (padicValNat 2 n) + 1) → (¬ 11 ∣ 5 ^ n.factorization 5 + 1) →
    (∃ y ∈ ({r ∈ n.primeFactors.erase 2 | r ∉ ({5} : Finset ℕ)} : Finset ℕ), 11 ∣ y + 1 ∧ y % 3 = 1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → (q ∣ n ↔ q = 11)) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 →
    3 ∣ n → 7 ∣ n → 13 ∣ n →
    padicValNat 2 n % 12 ≠ 6 →
    n.factorization 5 % 668 ≠ 334 →
    274 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
      (q ∣ 2 ^ (padicValNat 2 n) + 1 ∨ q ∣ 5 ^ n.factorization 5 + 1) → q % 12 = 1) →
    23 ∣ n → (¬ 23 ∣ 2 ^ (padicValNat 2 n) + 1) → (¬ 23 ∣ 5 ^ n.factorization 5 + 1) →
    (∃ y ∈ ({r ∈ n.primeFactors.erase 2 | r ∉ ({5} : Finset ℕ)} : Finset ℕ), 23 ∣ y + 1 ∧ y % 3 = 1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → (q ∣ n ↔ q = 23)) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 →
    3 ∣ n → 7 ∣ n → 13 ∣ n →
    padicValNat 2 n % 12 ≠ 6 →
    n.factorization 5 % 668 ≠ 334 →
    274 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
      (q ∣ 2 ^ (padicValNat 2 n) + 1 ∨ q ∣ 5 ^ n.factorization 5 + 1) → q % 12 = 1) →
    29 ∣ n → (¬ 29 ∣ 2 ^ (padicValNat 2 n) + 1) → (¬ 29 ∣ 5 ^ n.factorization 5 + 1) →
    (∃ y ∈ ({r ∈ n.primeFactors.erase 2 | r ∉ ({5} : Finset ℕ)} : Finset ℕ), 29 ∣ y + 1 ∧ y % 3 = 1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → (q ∣ n ↔ q = 29)) →
    padicValNat 2 n ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 →
    3 ∣ n → 7 ∣ n → 13 ∣ n →
    padicValNat 2 n % 12 ≠ 6 →
    n.factorization 5 % 668 ≠ 334 →
    274 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
      (q ∣ 2 ^ (padicValNat 2 n) + 1 ∨ q ∣ 5 ^ n.factorization 5 + 1) → q % 12 = 1) →
    (∃ p ∈ ([47, 59] : List ℕ), p ∣ n ∧
      (¬ p ∣ 2 ^ (padicValNat 2 n) + 1) ∧ (¬ p ∣ 5 ^ n.factorization 5 + 1) ∧
      (∃ y ∈ ({r ∈ n.primeFactors.erase 2 | r ∉ ({5} : Finset ℕ)} : Finset ℕ), p ∣ y + 1 ∧ y % 3 = 1) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → (q ∣ n ↔ q = p))) →
    padicValNat 2 n ≤ A

section
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n h hs he ee es odddiv m14 rs qseed res d13 d7 m12 ex334 hm16 ha4 primeClass hsup
  obtain ⟨p, hpin, pd, nb, nf, parent, only⟩ := hsup
  have hn0 : n ≠ 0 := h.2.ne'
  obtain ⟨hP, _, E⟩ := setup h hs
  obtain ⟨s1, s2, s3, s4, _, _, _, _⟩ := facts hP (hK5 _) E
  have h13S : 13 ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨by norm_num, d13, hn0⟩⟩, by simp⟩
  have props : p = 11 ∨ p = 23 ∨ p = 29 ∨ p = 47 ∨ p = 59 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpin
    exact hpin
  have hp_info : p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ 3 ∣ p + 1 ∧ 107 ≠ p := by
    rcases props with rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨hpp, hp2, hp5, hp3, hp107⟩ := hp_info
  have hpS : p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, pd, hn0⟩⟩, by simpa using hp5⟩
  have h3S : 3 ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ)) :=
    s1 3 (by norm_num) (by norm_num) (by simp) p hpS hp3
  have d3 : 3 ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h3S).1)
  have hunique2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → (q ∣ n ↔ q = p) := by
    intro q hqp hq2 hq5 hqmod
    constructor
    · intro hqn
      have hqS : q ∈ ({r ∈ n.primeFactors.erase 2 | r ∉ ({5} : Finset ℕ)} : Finset ℕ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩⟩, by simpa using hq5⟩
      exact only q hqS (by omega)
    · rintro rfl
      exact pd
  have hsieve : ∀ d : ℕ, d.Prime → 3 ≤ d → d < 137 → ¬ d ∣ padicValNat 2 n :=
    binary_sieve_lt_137 ha4 m12 primeClass s1 s2 s3 s4 h13S only hp107
  have hm274 : 274 ≤ padicValNat 2 n := m_ge_274 ha4 hm16 hsieve
  rcases props with rfl | rfl | rfl | rfl | rfl
  · exact (h1 n h hs he ee es odddiv m14 rs qseed res d3 d7 d13 m12 ex334 hm274 ha4 hsieve primeClass pd nb nf parent hunique2).trans
      (Nat.le_max_left _ _)
  · exact (h2 n h hs he ee es odddiv m14 rs qseed res d3 d7 d13 m12 ex334 hm274 ha4 hsieve primeClass pd nb nf parent hunique2).trans
      ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  · exact (h3 n h hs he ee es odddiv m14 rs qseed res d3 d7 d13 m12 ex334 hm274 ha4 hsieve primeClass pd nb nf parent hunique2).trans
      ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
  · exact (h4 n h hs he ee es odddiv m14 rs qseed res d3 d7 d13 m12 ex334 hm274 ha4 hsieve primeClass
      ⟨47, by simp, pd, nb, nf, parent, hunique2⟩).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
  · exact (h4 n h hs he ee es odddiv m14 rs qseed res d3 d7 d13 m12 ex334 hm274 ha4 hsieve primeClass
      ⟨59, by simp, pd, nb, nf, parent, hunique2⟩).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
