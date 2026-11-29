import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Dyadic versus Repeated-Prime External Supplier Split with 2-adic Congruence Obstruction

Splits the external-supplier multi-S branch into:
1. H1: Euler-Lucas 2-adic congruence obstruction for any odd prime divisor q of 1 + r ^ e,
   establishing 1 <= e, q does not divide r, and 2 ^ (v2(e) + 1) divides q - 1.
2. H2: Dyadic-supplied repeated odd primes q dividing 2 ^ v2(n) + 1 with the forced
   2-adic congruence modulo 2 ^ (v2(v2(n)) + 1).
3. H3: Distinct repeated-prime-supplied repeated odd primes q dividing 1 + r ^ vr(n) for
   some r in R with r != q and the forced 2-adic congruence modulo 2 ^ (v2(vr(n)) + 1).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-- Every odd prime divisor q of 1 + r ^ e forces 1 <= e, non-divisibility of r, and
2 ^ (e.factorization 2 + 1) dividing q - 1. -/
def H1 : Prop :=
  ∀ q r e : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ e →
    1 ≤ e ∧ ¬ (q ∣ r) ∧ 2 ^ (e.factorization 2 + 1) ∣ q - 1

/-- Dyadic-supplied multi-S repeated odd primes with forced 2-adic congruence on q - 1. -/
def H2 : Prop :=
  ∃ K2a₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
      q ∣ 2 ^ (n.factorization 2) + 1 ∧
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1)).card ≤ K2a₁

/-- Distinct repeated-prime-supplied multi-S repeated odd primes with forced 2-adic congruence on q - 1. -/
def H3 : Prop :=
  ∃ K2a₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
      ∃ r ∈ R, r ≠ q ∧ q ∣ 1 + r ^ (n.factorization r) ∧
        2 ^ ((n.factorization r).factorization 2 + 1) ∣ q - 1)).card ≤ K2a₂

/-- Combines the Euler-Lucas 2-adic congruence obstruction with the dyadic and repeated-prime supplier bounds. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1
  rintro ⟨K2a₁, hK2a₁⟩ ⟨K2a₂, hK2a₂⟩
  refine ⟨K2a₁ + K2a₂, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
    (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)))
  set Tdy := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
    q ∣ 2 ^ (n.factorization 2) + 1 ∧
    2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1)
  set Trep := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
    ∃ r ∈ R, r ≠ q ∧ q ∣ 1 + r ^ (n.factorization r) ∧
      2 ^ ((n.factorization r).factorization 2 + 1) ∣ q - 1)
  have hsub : T ⊆ Tdy ∪ Trep := by
    intro q hq
    obtain ⟨hqR, hq5, hqfac, hcard2, hpair, hext⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hqR
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    rcases hext with hdy | ⟨r, hrR, hqr⟩
    · have hdy' : q ∣ 1 + 2 ^ (n.factorization 2) := by rwa [add_comm]
      have hcong := (h1 q 2 (n.factorization 2) hqp hq2 hdy').2.2
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hqR, hq5, hqfac, hcard2, hpair, hdy, hcong⟩)
    · have ⟨_, hndvd, hcong⟩ := h1 q r (n.factorization r) hqp hq2 hqr
      have hrne : r ≠ q := fun h => hndvd (h ▸ dvd_refl q)
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqR, hq5, hqfac, hcard2, hpair, ⟨r, hrR, hrne, hqr, hcong⟩⟩)
  have h1c : Tdy.card ≤ K2a₁ := hK2a₁ n hn hS4
  have h2c : Trep.card ≤ K2a₂ := hK2a₂ n hn hS4
  calc T.card
      ≤ (Tdy ∪ Trep).card := Finset.card_le_card hsub
    _ ≤ Tdy.card + Trep.card := Finset.card_union_le Tdy Trep
    _ ≤ K2a₁ + K2a₂ := add_le_add h1c h2c

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1
