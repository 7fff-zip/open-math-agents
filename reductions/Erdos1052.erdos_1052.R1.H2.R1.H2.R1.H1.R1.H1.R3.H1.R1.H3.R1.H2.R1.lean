import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H3.R1.H2.R1

In this step `9113387193240421672340993 ∈ S` is a repeated prime of `n`, and the only primes below 152 dividing `n` are
2, 3, 5, 7, 19, 31. Write `e = n.factorization 9113387193240421672340993`. If `e % (2 * d) = d`, then `9113387193240421672340993 ^ d + 1` divides the
unitary factor `9113387193240421672340993 ^ e + 1`, which divides `2 * n`, so every odd prime factor of `9113387193240421672340993 ^ d + 1` divides `n`.
For each of the following 7 values `d ≤ 256`, a computer search found a prime below 152 outside the list that
divides `9113387193240421672340993 ^ d + 1` (checked here by `decide`), so `e % (2 * d) ≠ d` (d: prime):
48: 97; 80: 97; 112: 97; 144: 97; 176: 97; 208: 97; 240: 97.

The step's hypotheses `8 ∣ e` give `8 ∣ e`. `H1` is the case `e % 16 = 8` (2-adic valuation of `e` exactly 3), with the new exclusions for the `d` of 2-adic valuation 3; `H2` is the case `16 ∣ e`, with the new exclusions for the `d` of 2-adic valuation above 3. Since `e % (2 * d) = d` forces the 2-adic valuations of `e` and `d` to agree, the exclusions left out of
each case hold automatically there. The two helper lemmas are adapted from `ufactor_dvd` and `pow_layer` of reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R1_H2_R1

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

/-- A prime below 152 outside the list that divides `9113387193240421672340993 ^ d + 1` excludes `e % (2 * d) = d`. -/
theorem exz {n d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hlow : (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31))
    (hzp : Nat.Prime 9113387193240421672340993) (hzn : 9113387193240421672340993 ∣ n) (hc : c.Prime) (hclt : c < 152)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31)
    (hcd : c ∣ 9113387193240421672340993 ^ d + 1) : n.factorization 9113387193240421672340993 % (2 * d) ≠ d := by
  intro hl
  have h2n : c ∣ 2 * n := (hcd.trans (layer hl)).trans (ufac h hzp hzn)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr (by omega)
  have hcn : c ∣ n := hcop.dvd_of_dvd_mul_left h2n
  rcases hlow c hc hcn hclt with e | e | e | e | e | e <;> omega

/-- The case where the 2-adic valuation of the exponent of 9113387193240421672340993 is exactly 3. -/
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 512 = 256 →
    2478250459649 ∈ S → 9113387193240421672340993 ∈ S →
    16 ∣ n.factorization 2478250459649 →
    8 ∣ n.factorization 9113387193240421672340993 →
    n.factorization 9113387193240421672340993 % 32 ≠ 16 →
    n.factorization 9113387193240421672340993 % 16 = 8 →
    padicValNat 2 n ≤ A

/-- The case where 16 divides the exponent of 9113387193240421672340993. -/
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 512 = 256 →
    2478250459649 ∈ S → 9113387193240421672340993 ∈ S →
    16 ∣ n.factorization 2478250459649 →
    8 ∣ n.factorization 9113387193240421672340993 →
    n.factorization 9113387193240421672340993 % 32 ≠ 16 →
    (∀ d ∈ ({48, 80, 112, 144, 176, 208, 240} : Finset ℕ),
      n.factorization 9113387193240421672340993 % (2 * d) ≠ d) →
    16 ∣ n.factorization 9113387193240421672340993 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
  have hzp : Nat.Prime 9113387193240421672340993 := ((x3 9113387193240421672340993).mp x18).1
  have hzn : 9113387193240421672340993 ∣ n := dvd_trans (dvd_pow_self 9113387193240421672340993 two_ne_zero) ((x3 9113387193240421672340993).mp x18).2.2
  have h2x : ∀ d ∈ ({48, 80, 112, 144, 176, 208, 240} : Finset ℕ), n.factorization 9113387193240421672340993 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exz x1 x12 hzp hzn (d := 48) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x12 hzp hzn (d := 80) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x12 hzp hzn (d := 112) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x12 hzp hzn (d := 144) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x12 hzp hzn (d := 176) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x12 hzp hzn (d := 208) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x12 hzp hzn (d := 240) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hcase : n.factorization 9113387193240421672340993 % 16 = 8 ∨ 16 ∣ n.factorization 9113387193240421672340993 := by
    clear * - x20
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 hc) (le_max_left _ _)
  · exact le_trans (hA2 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 h2x hc) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R1_H2_R1
