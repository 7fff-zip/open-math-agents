import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1

/-!
# Further restrictions on the exponent of 65537

For odd multiples of 16, four forbidden small cofactor primes and the
admissibility product exclude five divisors of the exponent. For odd
multiples of 128 two other divisors force repeated components.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2
  (prime_65537 dvd_base_of_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1
  (pair_bound)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    ¬ 43 ∣ padicValNat 2 n → ¬ 17 ∣ padicValNat 2 n →
    n.factorization 65537 % 32 = 16 →
    (∀ d ∈ ([3, 13, 29, 53, 83] : List ℕ), ¬ d ∣ n.factorization 65537) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    ¬ 43 ∣ padicValNat 2 n → ¬ 17 ∣ padicValNat 2 n →
    128 ∣ n.factorization 65537 →
    (n.factorization 65537 % 256 = 128 →
      (13 ∣ n.factorization 65537 → 3329 ^ 2 ∣ n) ∧
      (21 ∣ n.factorization 65537 → 10753 ^ 2 ∣ n)) →
    padicValNat 2 n ≤ A

theorem odd_index_residue {e k d : ℕ} (he : e % (2 * k) = k)
    (hd : d ∣ e) (hcop : (2 * k).Coprime d) (hrem : k * d % (2 * k) = k)
    (hlt : k * d < (2 * k) * d) : e % (2 * (k * d)) = k * d := by
  have h₁ : e ≡ k * d [MOD 2 * k] := he.trans hrem.symm
  have h₂ : e ≡ k * d [MOD d] :=
    (Nat.mod_eq_zero_of_dvd hd).trans (Nat.mod_eq_zero_of_dvd (dvd_mul_left d k)).symm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h₁, h₂⟩
  change e % ((2 * k) * d) = k * d % ((2 * k) * d) at h
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_assoc] at h
  exact h

private theorem component_prime_dvd {n b p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ b ^ n.factorization b + 1) : p ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hb, hbn, hn.2.ne'⟩
  have hterm := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hterm
  have hmod : p ∣ 2 * n := (show p ∣ 1 + b ^ n.factorization b by simpa only [add_comm] using hd).trans hterm
  exact (hp.dvd_mul.mp hmod).resolve_left
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))

private theorem forced_at_index {n k d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h65537 : 65537 ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : n.factorization 65537 % (2 * k) = k) (hd : d ∣ n.factorization 65537)
    (hcop : (2 * k).Coprime d) (hrem : k * d % (2 * k) = k)
    (hlt : k * d < (2 * k) * d) (cert : p ∣ 65537 ^ (k * d) + 1) : p ∣ n :=
  component_prime_dvd hn prime_65537 h65537 hp hp2
    (dvd_base_of_mod (c := k * d) (odd_index_residue he hd hcop hrem hlt) cert)

private theorem repeated_of_forbidden_successor {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hnq : ¬ q ∣ n) (hit : q ∣ p + 1) : p ^ 2 ∣ n := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
  by_contra hsq
  have hlt := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').2 hsq
  have he : n.factorization p = 1 := by omega
  exact hnq (component_prime_dvd hn hp hd hq hq2 (by simpa only [he, pow_one] using hit))

set_option maxHeartbeats 2000000 in
theorem exponent_sieve_sixteen {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, S.card + 3 ≤ z) (hcard : 2 ≤ S.card)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hf : 65537 ^ 2 ∣ n) (he : n.factorization 65537 % 32 = 16)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    ∀ d ∈ ([3, 13, 29, 53, 83] : List ℕ), ¬ d ∣ n.factorization 65537 := by
  have hfdiv : 65537 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hf
  have absent {q : ℕ} (hq : q.Prime) (hlt : q < 2100)
      (hout : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)) : ¬ q ∣ n :=
    fun hd => hout (small q hq hd hlt)
  intro d hd divides
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact absent (by norm_num : Nat.Prime 193) (by decide) (by decide)
      (forced_at_index (k := 16) hn hfdiv (by norm_num) (by decide) he divides (by decide) (by decide)
        (by decide) (by decide +kernel))
  · exact absent (by norm_num : Nat.Prime 1249) (by decide) (by decide)
      (forced_at_index (k := 16) hn hfdiv (by norm_num) (by decide) he divides (by decide) (by decide)
        (by decide) (by decide +kernel))
  · exact absent (by norm_num : Nat.Prime 929) (by decide) (by decide)
      (forced_at_index (k := 16) hn hfdiv (by norm_num) (by decide) he divides (by decide) (by decide)
        (by decide) (by decide +kernel))
  · exact absent (by norm_num : Nat.Prime 1697) (by decide) (by decide)
      (forced_at_index (k := 16) hn hfdiv (by norm_num) (by decide) he divides (by decide) (by decide)
        (by decide) (by
          apply (ZMod.natCast_eq_zero_iff _ _).1
          push_cast
          reduce_mod_char))
  · have h2657 : Nat.Prime 2657 := by norm_num
    have hdiv : 2657 ∣ n := forced_at_index (k := 16) hn hfdiv h2657 (by decide) he divides
      (by decide) (by decide) (by decide) (by
        apply (ZMod.natCast_eq_zero_iff _ _).1
        push_cast
        reduce_mod_char)
    have hrep := repeated_of_forbidden_successor hn h2657 hdiv (by norm_num : Nat.Prime 443)
      (by decide) (absent (by norm_num) (by decide) (by decide)) (by decide)
    have hsmallmem := (hS 2657).2 ⟨h2657, by decide, hrep⟩
    have hlarge := (hS 65537).2 ⟨prime_65537, by decide, hf⟩
    have hbound := pair_bound hsmallmem hlarge (by decide) hmin hcap hcard
    norm_num at hbound

set_option maxHeartbeats 2000000 in
theorem exponent_repeats_128 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hf : 65537 ^ 2 ∣ n) (he : n.factorization 65537 % 256 = 128)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    (13 ∣ n.factorization 65537 → 3329 ^ 2 ∣ n) ∧
    (21 ∣ n.factorization 65537 → 10753 ^ 2 ∣ n) := by
  have hfdiv : 65537 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hf
  have absent {q : ℕ} (hq : q.Prime) (hlt : q < 2100)
      (hout : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)) : ¬ q ∣ n :=
    fun hd => hout (small q hq hd hlt)
  constructor
  · intro h13
    have hp : Nat.Prime 3329 := by norm_num
    have hdiv : 3329 ∣ n := forced_at_index (k := 128) hn hfdiv hp (by decide) he h13
      (by decide) (by decide) (by decide) (by
        apply (ZMod.natCast_eq_zero_iff _ _).1
        push_cast
        reduce_mod_char)
    exact repeated_of_forbidden_successor hn hp hdiv (by norm_num : Nat.Prime 37)
      (by decide) (absent (by norm_num) (by decide) (by decide)) (by decide)
  · intro h21
    have hp : Nat.Prime 10753 := by norm_num
    have hdiv : 10753 ∣ n := forced_at_index (k := 128) hn hfdiv hp (by decide) he h21
      (by decide) (by decide) (by decide) (by
        apply (ZMod.natCast_eq_zero_iff _ _).1
        push_cast
        reduce_mod_char)
    exact repeated_of_forbidden_successor hn hp hdiv (by norm_num : Nat.Prime 283)
      (by decide) (absent (by norm_num) (by decide) (by decide)) (by decide)

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hmin hcap _ h3 h5 h7 h19 hAll _ _ h31 small
    h223 h607 h48 hthick hcard h32 hf h3a h7a _ cases h5a h11a h43a h17a
  rcases cases with he | he
  · have rules := exponent_sieve_sixteen hn hS (fun z hz => (hmin z hz).2) hcard hcap hf he small
    exact (hA n hn hsq S hS hmin hcap h3 h5 h7 h19 hAll h31 small
      h223 h607 h48 hthick hcard h32 hf h3a h7a h5a h11a h43a h17a he rules).trans (le_max_left _ _)
  · exact (hB n hn hsq S hS hmin hcap h3 h5 h7 h19 hAll h31 small
      h223 h607 h48 hthick hcard h32 hf h3a h7a h5a h11a h43a h17a he
      (fun hr => exponent_repeats_128 hn hf hr small)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1_H1_R1
