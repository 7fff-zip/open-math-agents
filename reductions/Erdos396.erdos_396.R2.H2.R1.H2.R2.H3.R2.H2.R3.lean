import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
# Large-Prime Carry Elimination and Canonical Smooth-Set Reduction

This reduction splits `Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2` into:

1. `H1`: whenever `2 * k ≤ B` and `k + 1 < M`, every square-root smooth window
   automatically satisfies the digit test `r = 1` at all primes `p > B` with
   `M * (t + 1) - 1 < p ^ 2`, and any subset `A` of smooth windows in `range (4 ^ m)`
   has cardinality bounded by the canonical filtered smooth set.

2. `H2`: the remaining core density hypothesis restricted to primes satisfying
   `p ^ 2 ≤ M * (t + 1) - 1` and compared only against the canonical filtered
   smooth set.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3

open Finset Classical

/-- Automatic carry transfer for primes with `n < p ^ 2` when `2 * k ≤ B`,
together with canonical smooth-filter domination over arbitrary subsets `A`. -/
def H1 : Prop :=
  ∀ k B M m C : ℕ, 2 * k ≤ B → k + 1 < M →
    ∀ I : Finset ℕ, I ⊆ range (4 ^ m) →
      (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) →
      (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / C) →
        p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)) →
      (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / C) → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)) ∧
      ∀ L : ℕ,
        ((range (4 ^ m)).filter (fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))).card ≤ L * I.card →
        ∀ A : Finset ℕ, A ⊆ range (4 ^ m) →
          (∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) →
          A.card ≤ L * I.card

/-- Core interior digit test restricted to primes `p ^ 2 ≤ M * (t + 1) - 1`
and compared directly against the canonical filtered smooth set. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ 2 * k ≤ B₀ ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      ∃ I : Finset ℕ, I ⊆ range (4 ^ m) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / C) →
          p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)) ∧
        ((range (4 ^ m)).filter (fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))).card ≤ L * I.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H2 := by
  intro h1 h2 k
  obtain ⟨L, B₀, hL, hB₀_2k, h⟩ := h2 k
  refine ⟨L, B₀, hL, fun B hB hB2 hkB M hM hMsmooth C hC => ?_⟩
  obtain ⟨H, hH⟩ := h B hB hB2 hkB M hM hMsmooth C hC
  refine ⟨H, fun m hm => ?_⟩
  obtain ⟨I, hIsub, hIsmooth, hIdigit, hIcard⟩ := hH m hm
  have ⟨hfull_digit, hfull_card⟩ := h1 k B M m C (by omega) hM I hIsub hIsmooth hIdigit
  exact ⟨I, hIsub, hIsmooth, hfull_digit, hfull_card L hIcard⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3
