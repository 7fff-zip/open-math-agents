import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H2.R1

In this step `14379237889 ∈ S` is a repeated prime of `n`, and the only primes below 152 dividing `n` are
2, 3, 5, 7, 19, 31. Write `e = n.factorization 14379237889`. If `e % (2 * d) = d`, then `14379237889 ^ d + 1` divides the
unitary factor `14379237889 ^ e + 1`, which divides `2 * n`, so every odd prime factor of `14379237889 ^ d + 1` divides `n`.
For each of the following 48 values `d ≤ 256`, a computer search found a prime below 152 outside the list that
divides `14379237889 ^ d + 1` (checked here by `decide`), so `e % (2 * d) ≠ d` (d: prime):
4: 17; 12: 17; 14: 29; 18: 37; 20: 17; 26: 53; 28: 17; 30: 61; 34: 137; 36: 17; 42: 29; 44: 17; 48: 97; 50: 101; 52: 17; 54: 37; 56: 113; 60: 17; 68: 17; 70: 29; 74: 149; 76: 17; 78: 53; 84: 17; 90: 37; 92: 17; 98: 29; 100: 17; 102: 137; 108: 17; 116: 17; 124: 17; 126: 29; 130: 53; 132: 17; 140: 17; 144: 97; 148: 17; 150: 61; 154: 29; 156: 17; 162: 37; 164: 17; 170: 137; 182: 29; 198: 37; 210: 29; 222: 149.

The step's hypotheses `Even (e)` give `2 ∣ e`. `H1` is the case `e % 4 = 2` (2-adic valuation of `e` exactly 1), with the new exclusions for the `d` of 2-adic valuation 1; `H2` is the case `4 ∣ e`, with the new exclusions for the `d` of 2-adic valuation above 1. Since `e % (2 * d) = d` forces the 2-adic valuations of `e` and `d` to agree, the exclusions left out of
each case hold automatically there. The two helper lemmas are adapted from `ufactor_dvd` and `pow_layer` of reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1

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

/-- A prime below 152 outside the list that divides `14379237889 ^ d + 1` excludes `e % (2 * d) = d`. -/
theorem exz {n d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hlow : (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31))
    (hzp : Nat.Prime 14379237889) (hzn : 14379237889 ∣ n) (hc : c.Prime) (hclt : c < 152)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31)
    (hcd : c ∣ 14379237889 ^ d + 1) : n.factorization 14379237889 % (2 * d) ≠ d := by
  intro hl
  have h2n : c ∣ 2 * n := (hcd.trans (layer hl)).trans (ufac h hzp hzn)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr (by omega)
  have hcn : c ∣ n := hcop.dvd_of_dvd_mul_left h2n
  rcases hlow c hc hcn hclt with e | e | e | e | e | e <;> omega

/-- The case where the 2-adic valuation of the exponent of 14379237889 is exactly 1. -/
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 256 = 128 →
    14379237889 ∈ S → Even (n.factorization 14379237889) →
    (∀ d ∈ ({14, 18, 26, 30, 34, 42, 50, 54, 70, 74, 78, 90, 98, 102, 126, 130, 150, 154, 162, 170, 182, 198, 210, 222} : Finset ℕ),
      n.factorization 14379237889 % (2 * d) ≠ d) →
    n.factorization 14379237889 % 4 = 2 →
    padicValNat 2 n ≤ A

/-- The case where 4 divides the exponent of 14379237889. -/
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 256 = 128 →
    14379237889 ∈ S → Even (n.factorization 14379237889) →
    (∀ d ∈ ({4, 12, 20, 28, 36, 44, 48, 52, 56, 60, 68, 76, 84, 92, 100, 108, 116, 124, 132, 140, 144, 148, 156, 164} : Finset ℕ),
      n.factorization 14379237889 % (2 * d) ≠ d) →
    4 ∣ n.factorization 14379237889 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
  have hzp : Nat.Prime 14379237889 := ((x3 14379237889).mp x20).1
  have hzn : 14379237889 ∣ n := dvd_trans (dvd_pow_self 14379237889 two_ne_zero) ((x3 14379237889).mp x20).2.2
  have ev_x21 := Nat.even_iff.mp x21
  have h1x : ∀ d ∈ ({14, 18, 26, 30, 34, 42, 50, 54, 70, 74, 78, 90, 98, 102, 126, 130, 150, 154, 162, 170, 182, 198, 210, 222} : Finset ℕ), n.factorization 14379237889 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exz x1 x15 hzp hzn (d := 14) (c := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 18) (c := 37) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 26) (c := 53) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 30) (c := 61) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 34) (c := 137) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 42) (c := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 50) (c := 101) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 54) (c := 37) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 70) (c := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 74) (c := 149) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 78) (c := 53) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 90) (c := 37) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 98) (c := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 102) (c := 137) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 126) (c := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 130) (c := 53) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 150) (c := 61) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 154) (c := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 162) (c := 37) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 170) (c := 137) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 182) (c := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 198) (c := 37) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 210) (c := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 222) (c := 149) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h2x : ∀ d ∈ ({4, 12, 20, 28, 36, 44, 48, 52, 56, 60, 68, 76, 84, 92, 100, 108, 116, 124, 132, 140, 144, 148, 156, 164} : Finset ℕ), n.factorization 14379237889 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exz x1 x15 hzp hzn (d := 4) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 12) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 20) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 28) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 36) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 44) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 48) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 52) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 56) (c := 113) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 60) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 68) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 76) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 84) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 92) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 100) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 108) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 116) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 124) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 132) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 140) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 144) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 148) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 156) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 164) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hcase : n.factorization 14379237889 % 4 = 2 ∨ 4 ∣ n.factorization 14379237889 := by
    clear * - ev_x21
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 h1x hc) (le_max_left _ _)
  · exact le_trans (hA2 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 h2x hc) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1
