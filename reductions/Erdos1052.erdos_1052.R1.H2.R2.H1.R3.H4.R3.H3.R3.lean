import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H3
-- Credit: @jannces
-- Split on the exponent of 3 in n (exactly 1, or at least 2). The hypothesis that every prime
-- divisor q of 2^a+1 is 1 or 3 mod 8 is dropped from both cases: it holds automatically
-- for odd a, since -2 is then a square mod q (proved below as q_mod8).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R3

lemma q_mod8 (a q : ℕ) (ha : Odd a) (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) :
    q % 8 = 1 ∨ q % 8 = 3 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : ¬ (2 ∣ 2 ^ a + 1) := by
      rw [Nat.dvd_add_right (dvd_pow_self 2 (by rintro rfl; simp at ha))]; norm_num
    exact this hd
  rw [← ZMod.exists_sq_eq_neg_two_iff hq2]
  obtain ⟨k, rfl⟩ := ha
  have h0 : ((2 ^ (2*k+1) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at h0
  refine ⟨2 ^ (k+1), ?_⟩
  have : (-2 : ZMod q) = 2 * (-1) := by ring
  rw [this, ← sq, ← pow_mul, show (k+1)*2 = (2*k+1) + 1 by ring, pow_succ,
    eq_neg_of_add_eq_zero_left h0]
  ring

-- Case: 3 exactly divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n → n.factorization 3 = 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (3 ≤ padicValNat 2 n →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    padicValNat 2 n ≤ A

-- Case: 9 divides n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n → 2 ≤ n.factorization 3 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (3 ≤ padicValNat 2 n →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hsq hodd h3 _hq8 hprod hsub hcard h43 hcnt hdvd
  have hpos : n ≠ 0 := by
    rintro rfl
    simp at hodd
  have hf3 : 1 ≤ n.factorization 3 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hpos).1 h3
  rcases Nat.lt_or_ge (n.factorization 3) 2 with h | h
  · exact le_trans (h1 n hn hsq hodd h3 (by omega) hprod hsub hcard h43 hcnt hdvd)
      (le_max_left _ _)
  · exact le_trans (h2 n hn hsq hodd h3 h hprod hsub hcard h43 hcnt hdvd) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R3
