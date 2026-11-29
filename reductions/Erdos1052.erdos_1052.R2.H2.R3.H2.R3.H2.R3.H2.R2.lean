import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3
import Mathlib

/-!
# Mod-31 Per-Step Exclusion for High-Jump Shift Chains (`R2`)

Every prime high-jump step `f i → f (i + 1)` with `32 ∣ 1 + f i` and `3 ≤ f (i + 1)` avoids
`(2 ^ ((1 + f i).factorization 2 % 5) * f (i + 1)) % 31 = 1`, since otherwise `31 ∣ f i`
would force `f i = 31 < 95`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R2

/-- Every prime high-jump step avoids `(2 ^ (v % 5) * r) % 31 = 1`. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → 3 ≤ r → 32 ∣ 1 + q → ordCompl[2] (1 + q) = r →
    (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1

/-- Uniform high-jump chain length impossibility strengthened with mod-31 per-step exclusions. -/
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
      (∀ i < L, (2 ^ ((1 + f i).factorization 2 % 5) * f (i + 1)) % 31 ≠ 1) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3.H2 := by
  intro hexcl hcore c hc hpow
  obtain ⟨L, hL⟩ := hcore c hc hpow
  refine ⟨L, fun a S ha hS4 hSsub hpS hbal f hf hstep hmod => ?_⟩
  refine hL a S ha hS4 hSsub hpS hbal f hf hstep hmod (fun i hi => ?_)
  obtain ⟨h32, heq⟩ := hstep i hi
  exact hexcl (f i) (f (i + 1)) (hpS (f i) (hf i (by omega))).1
    (Finset.mem_Icc.mp (hSsub (hf (i + 1) (by omega)))).1 h32 heq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R2
