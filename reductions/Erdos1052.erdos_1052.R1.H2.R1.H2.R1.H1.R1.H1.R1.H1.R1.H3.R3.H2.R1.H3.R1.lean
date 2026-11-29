import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H3.R1

In this step `19457 ∈ S` is a repeated prime of `n`, and the only primes below 2100 dividing `n` are
2, 3, 5, 7, 19, 31, 223, 607. Write `e = n.factorization 19457`. If `e % (2 * d) = d`, then `19457 ^ d + 1` divides the
unitary factor `19457 ^ e + 1`, which divides `2 * n`, so every odd prime factor of `19457 ^ d + 1` divides `n`.
For each of the following 16 values `d ≤ 256`, a computer search found a prime below 2100 outside the list that
divides `19457 ^ d + 1` (checked here by `decide`), so `e % (2 * d) ≠ d` (d: prime):
2: 89; 4: 17; 24: 193; 48: 97; 56: 113; 72: 193; 88: 881; 120: 193; 128: 257; 144: 97; 152: 1217; 168: 113; 200: 401; 216: 193; 224: 449; 240: 97.

The step's hypotheses `Even (e)` and the exclusions for `d = 2, 4` give `8 ∣ e`. `H1` is the case `e % 16 = 8` (2-adic valuation of `e` exactly 3), with the new exclusions for the `d` of 2-adic valuation 3; `H2` is the case `16 ∣ e`, with the new exclusions for the `d` of 2-adic valuation above 3. Since `e % (2 * d) = d` forces the 2-adic valuations of `e` and `d` to agree, the exclusions left out of
each case hold automatically there. The two helper lemmas are adapted from `ufactor_dvd` and `pow_layer` of reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1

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

/-- A prime below 2100 outside the list that divides `19457 ^ d + 1` excludes `e % (2 * d) = d`. -/
theorem exz {n d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hlow : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (hzp : Nat.Prime 19457) (hzn : 19457 ∣ n) (hc : c.Prime) (hclt : c < 2100)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607)
    (hcd : c ∣ 19457 ^ d + 1) : n.factorization 19457 % (2 * d) ≠ d := by
  intro hl
  have h2n : c ∣ 2 * n := (hcd.trans (layer hl)).trans (ufac h hzp hzn)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr (by omega)
  have hcn : c ∣ n := hcop.dvd_of_dvd_mul_left h2n
  rcases hlow c hc hcn hclt with e | e | e | e | e | e | e | e <;> omega

/-- The case where the 2-adic valuation of the exponent of 19457 is exactly 3. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    19457 ∈ S → 136193 ∈ S → 19457 ∣ 2 ^ padicValNat 2 n + 1 →
    Even (n.factorization 19457) →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    (∀ d ∈ ({24, 56, 72, 88, 120, 152, 168, 200, 216} : Finset ℕ),
      n.factorization 19457 % (2 * d) ≠ d) →
    n.factorization 19457 % 16 = 8 →
    padicValNat 2 n ≤ A

/-- The case where 16 divides the exponent of 19457. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    19457 ∈ S → 136193 ∈ S → 19457 ∣ 2 ^ padicValNat 2 n + 1 →
    Even (n.factorization 19457) →
    padicValNat 2 n % 256 = 128 → 19 ∣ padicValNat 2 n →
    (∀ d ∈ ({48, 128, 144, 224, 240} : Finset ℕ),
      n.factorization 19457 % (2 * d) ≠ d) →
    16 ∣ n.factorization 19457 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
  have hzp : Nat.Prime 19457 := ((x3 19457).mp x20).1
  have hzn : 19457 ∣ n := dvd_trans (dvd_pow_self 19457 two_ne_zero) ((x3 19457).mp x20).2.2
  have k1 := exz x1 x14 hzp hzn (d := 2) (c := 89) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k2 := exz x1 x14 hzp hzn (d := 4) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have ev_x23 := Nat.even_iff.mp x23
  have h1x : ∀ d ∈ ({24, 56, 72, 88, 120, 152, 168, 200, 216} : Finset ℕ), n.factorization 19457 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exz x1 x14 hzp hzn (d := 24) (c := 193) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 56) (c := 113) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 72) (c := 193) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 88) (c := 881) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 120) (c := 193) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 152) (c := 1217) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 168) (c := 113) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 200) (c := 401) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 216) (c := 193) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h2x : ∀ d ∈ ({48, 128, 144, 224, 240} : Finset ℕ), n.factorization 19457 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact exz x1 x14 hzp hzn (d := 48) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 128) (c := 257) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 144) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 224) (c := 449) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x14 hzp hzn (d := 240) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hcase : n.factorization 19457 % 16 = 8 ∨ 16 ∣ n.factorization 19457 := by
    clear * - k1 k2 ev_x23
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 h1x hc) (le_max_left _ _)
  · exact le_trans (hA2 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 h2x hc) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H3_R1
