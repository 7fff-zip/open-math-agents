import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R1

In this step `4673 ∈ S` is a repeated prime of `n`, and the only primes below 2100 dividing `n` are
2, 3, 5, 7, 19, 31, 223, 607. Write `e = n.factorization 4673`. If `e % (2 * d) = d`, then `4673 ^ d + 1` divides the
unitary factor `4673 ^ e + 1`, which divides `2 * n`, so every odd prime factor of `4673 ^ d + 1` divides `n`.
For each of the following 13 values `d ≤ 256`, a computer search found a prime below 2100 outside the list that
divides `4673 ^ d + 1` (checked here by `decide`), so `e % (2 * d) ≠ d` (d: prime):
1: 41; 2: 349; 4: 17; 8: 113; 48: 97; 80: 641; 96: 193; 128: 257; 144: 97; 192: 1153; 208: 1249; 224: 449; 240: 97.

The exclusions for `d = 1, 2, 4, 8` give `16 ∣ e`. `H1` is the case `e % 32 = 16` (2-adic valuation of `e` exactly 4), with the new exclusions for the `d` of 2-adic valuation 4; `H2` is the case `32 ∣ e`, with the new exclusions for the `d` of 2-adic valuation above 4. Since `e % (2 * d) = d` forces the 2-adic valuations of `e` and `d` to agree, the exclusions left out of
each case hold automatically there. The two helper lemmas are adapted from `ufactor_dvd` and `pow_layer` of reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-- The unitary factor of a prime of `n` divides `2 * n`. -/
theorem ufac {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n) :
    z ^ n.factorization z + 1 ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e : z ^ n.factorization z + 1 = 1 + z ^ n.factorization z := add_comm _ _
  rw [e]
  exact hd

/-- If `e % (2 * d) = d` then `e / d` is odd and `z ^ d + 1 ∣ z ^ e + 1`. -/
theorem layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = e := ⟨_, hdm⟩
  have e2 : e = d * (2 * j + 1) := by rw [← hj]; ring
  rw [e2, pow_mul]
  simpa using (show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1

/-- A prime below 2100 outside the list that divides `4673 ^ d + 1` excludes `e % (2 * d) = d`. -/
theorem exz {n d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hlow : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (hzp : Nat.Prime 4673) (hzn : 4673 ∣ n) (hc : c.Prime) (hclt : c < 2100)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607)
    (hcd : c ∣ 4673 ^ d + 1) : n.factorization 4673 % (2 * d) ≠ d := by
  intro hl
  have h2n : c ∣ 2 * n := (hcd.trans (layer hl)).trans (ufac h hzp hzn)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr (by omega)
  have hcn : c ∣ n := hcop.dvd_of_dvd_mul_left h2n
  rcases hlow c hc hcn hclt with e | e | e | e | e | e | e | e <;> omega

/-- The case where the 2-adic valuation of the exponent of 4673 is exactly 4. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    4673 ∈ S → 4673 ∣ 2 ^ padicValNat 2 n + 1 → 73 ∣ padicValNat 2 n →
    (∀ d ∈ ({48, 80, 144, 208, 240} : Finset ℕ),
      n.factorization 4673 % (2 * d) ≠ d) →
    n.factorization 4673 % 32 = 16 →
    padicValNat 2 n ≤ A

/-- The case where 32 divides the exponent of 4673. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    4673 ∈ S → 4673 ∣ 2 ^ padicValNat 2 n + 1 → 73 ∣ padicValNat 2 n →
    (∀ d ∈ ({96, 128, 192, 224} : Finset ℕ),
      n.factorization 4673 % (2 * d) ≠ d) →
    32 ∣ n.factorization 4673 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
  have hzp : Nat.Prime 4673 := ((x3 4673).mp x28).1
  have hzn : 4673 ∣ n := dvd_trans (dvd_pow_self 4673 two_ne_zero) ((x3 4673).mp x28).2.2
  have k0 := exz x1 x15 hzp hzn (d := 1) (c := 41) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k1 := exz x1 x15 hzp hzn (d := 2) (c := 349) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k2 := exz x1 x15 hzp hzn (d := 4) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k3 := exz x1 x15 hzp hzn (d := 8) (c := 113) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h1x : ∀ d ∈ ({48, 80, 144, 208, 240} : Finset ℕ), n.factorization 4673 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact exz x1 x15 hzp hzn (d := 48) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 80) (c := 641) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 144) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 208) (c := 1249) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 240) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h2x : ∀ d ∈ ({96, 128, 192, 224} : Finset ℕ), n.factorization 4673 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact exz x1 x15 hzp hzn (d := 96) (c := 193) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 128) (c := 257) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 192) (c := 1153) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 224) (c := 449) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hcase : n.factorization 4673 % 32 = 16 ∨ 32 ∣ n.factorization 4673 := by
    clear * - k0 k1 k2 k3
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 h1x hc) (le_max_left _ _)
  · exact le_trans (hA2 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 h2x hc) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
