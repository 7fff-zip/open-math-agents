import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3
import Mathlib

/-!
# Mod-31 Nonzero-Shift Exclusion for High-Jump Chain Heads (`R2`)

Since `2 ^ 5 ≡ 1 [MOD 31]`, writing `1 + q = 2 ^ v * r` gives
`1 + q ≡ 2 ^ (v % 5) * r [MOD 31]`. If `(2 ^ (v % 5) * r) % 31 = 1`, then `31 ∣ q`, forcing
`q = 31` for prime `q`, which contradicts `95 ≤ q` (`32 * 3 ≤ 1 + q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R2

/-- Every prime high-jump transition avoids `(2 ^ (v % 5) * r) % 31 = 1`. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → 3 ≤ r → 32 ∣ 1 + q → ordCompl[2] (1 + q) = r →
    (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1

/-- Uniform chain-head count bound intersected with the mod-31 exclusion. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q ∧
        (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3.H2 := by
  classical
  intro hexcl hcore c hc hpow
  obtain ⟨K, hK⟩ := hcore c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  have hsub :
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q ∧
        (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1) := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hhead, hv5, hodd, h32r, h31r⟩ := Finset.mem_filter.mp hq
    have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
    have hm31 := hexcl q (ordCompl[2] (1 + q)) (hpS q hqS).1 hr3 h32 rfl
    exact Finset.mem_filter.mpr ⟨hqS, hrS, h32, hhead, hv5, hodd, h32r, h31r, hm31⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R2
