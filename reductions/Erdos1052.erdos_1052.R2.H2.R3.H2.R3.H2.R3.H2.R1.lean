import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3
import Mathlib

/-!
# Exponential Descent and Strict Monotonicity for High-Jump Shift Chains (`R1`)

Along any high-jump shift chain `f 0, f 1, ..., f L` with `32 ∣ 1 + f i`,
`ordCompl[2] (1 + f i) = f (i + 1)`, and `3 ≤ f (i + 1)`, each step satisfies
`31 * f (i + 1) ≤ f i` and `f (i + 1) < f i`, so by induction `31 ^ L * f L ≤ f 0`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R1

/-- Exponential descent `31 ^ L * f L ≤ f 0` and strict step decrease along high-jump chains. -/
def H1 : Prop :=
  ∀ (L : ℕ) (f : ℕ → ℕ),
    (∀ i ≤ L, 3 ≤ f i) →
    (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
    31 ^ L * f L ≤ f 0 ∧ ∀ i < L, f (i + 1) < f i

/-- Uniform high-jump chain length impossibility strengthened with exponential descent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i < L, 95 ≤ f i ∧ f i % 3 ≠ 0 ∧ f i % 5 ≠ 0 ∧
        (f (i + 1) % 3 = 1 → Odd ((1 + f i).factorization 2) ∧ f i % 3 = 1)) →
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3.H2 := by
  intro hdesc hcore c hc hpow
  obtain ⟨L, hL⟩ := hcore c hc hpow
  refine ⟨L, fun a S ha hS4 hSsub hpS hbal f hf hstep hmod => ?_⟩
  obtain ⟨hexp, hmono⟩ := hdesc L f (fun i hi => (Finset.mem_Icc.mp (hSsub (hf i hi))).1) hstep
  exact hL a S ha hS4 hSsub hpS hbal f hf hstep hmod hexp hmono

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R1
