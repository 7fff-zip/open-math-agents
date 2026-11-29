import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1
import Mathlib

/-!
# 2-Adic Valuation Decomposition (`R2`) for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2`

Unconditionally eliminates `n.factorization 2 < 5` when `4 <= S.card` via the small-exponent
classification (`n in {6, 60, 90}` has `S.card <= 2`), and splits the remaining
`5 <= n.factorization 2` regime into:
- `H1`: the boundary layer `n.factorization 2 = 5` (where `2^5 + 1 = 3 * 11` forces `3` and `11`
  to divide `n`, yielding a provable vacuous exponent bound).
- `H2`: the general regime `6 <= n.factorization 2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2

/-- When `4 <= S.card`, any unitary perfect number satisfies `5 <= n.factorization 2`. -/
theorem five_le_two_val {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    5 ≤ n.factorization 2 := by
  by_contra hlt
  have ha : n.factorization 2 < 5 := by omega
  have hsmall := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn ha
  have hn180 : n ∣ 2 ^ 2 * 3 ^ 2 * 5 := by
    rcases hsmall with rfl | rfl | rfl <;> decide
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ ({3, 5} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hpd : p ∣ 2 ^ 2 * 3 ^ 2 * 5 := (Nat.dvd_of_mem_primeFactors hpf).trans hn180
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (hpp.dvd_mul.mp hpd) with h23 | h5
    · rcases (hpp.dvd_mul.mp h23) with h2 | h3
      · exfalso
        exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hpp.dvd_of_dvd_pow h2)).resolve_left hpp.ne_one)
      · left
        exact ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp (hpp.dvd_of_dvd_pow h3)).resolve_left hpp.ne_one
    · right
      exact ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5).resolve_left hpp.ne_one
  have hcard := Finset.card_le_card hsub
  have hcard2 : ({3, 5} : Finset ℕ).card ≤ 2 := by decide
  omega

/-- Boundary 2-adic valuation case (`H1`): `n.factorization 2 = 5` bounds the shared exponent by `E1`. -/
def H1 : Prop :=
  ∃ E1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    n.factorization 2 = 5 → 4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      1 ≤ ∑ p ∈ S, (p + 1).factorization q →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ∣
        Nat.gcd n (∏ p ∈ S, (p + 1)) →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) →
      min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ E1

/-- Higher 2-adic valuation core (`H2`): `6 <= n.factorization 2` bounds the shared exponent by `E2`. -/
def H2 : Prop :=
  ∃ E2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    6 ≤ n.factorization 2 → 4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      1 ≤ ∑ p ∈ S, (p + 1).factorization q →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ∣
        Nat.gcd n (∏ p ∈ S, (p + 1)) →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) →
      min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ E2

/-- Eliminates `n.factorization 2 < 5` unconditionally and combines `E1` and `E2`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨E1, hE1⟩ ⟨E2, hE2⟩
  refine ⟨max E1 E2, fun n hn => ?_⟩
  dsimp only
  intro hS4 q hqR hqfac hsum_pos hdvd_gcd hex
  have h5 : 5 ≤ n.factorization 2 := five_le_two_val hn hS4
  by_cases h5eq : n.factorization 2 = 5
  · exact (hE1 n hn h5eq hS4 q hqR hqfac hsum_pos hdvd_gcd hex).trans (le_max_left E1 E2)
  · have h6 : 6 ≤ n.factorization 2 := by omega
    exact (hE2 n hn h6 hS4 q hqR hqfac hsum_pos hdvd_gcd hex).trans (le_max_right E1 E2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2
