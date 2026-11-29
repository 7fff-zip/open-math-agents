import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3

/-!
The exponent is already a multiple of 4, so modulo 8 it is 0 or 4.
Each residue gets its own upper bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2

private theorem mod8_of_four_dvd {a : ℕ} (h : 4 ∣ a) :
    a % 8 = 0 ∨ a % 8 = 4 := by
  have ha : a = 4 * (a / 4) := by
    have hdiv := (Nat.div_add_mod a 4).symm
    have hmod : a % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
    rw [hmod, Nat.add_zero] at hdiv
    exact hdiv
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n % 8 = 0 → padicValNat 2 n ≤ A
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n % 8 = 4 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H4 := by
  rintro ⟨A0, h0⟩ ⟨A4, h4⟩
  refine ⟨max A0 A4, ?_⟩
  intro n hn hsq hge h4d h3 h5 hq hprod hsub hcard hex
  rcases mod8_of_four_dvd h4d with h | h
  · exact (h0 n hn hsq hge h4d h3 h5 hq hprod hsub hcard hex h).trans (le_max_left _ _)
  · exact (h4 n hn hsq hge h4d h3 h5 hq hprod hsub hcard hex h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2
