import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1
import Mathlib

/-!
# Carry condition from a single base-`p` digit for `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R1.H2`

* `H1`: a base-`p` digit `d ≥ p/2` of `n` at place `r` gives `n mod p^(r+1) ≥ p^(r+1)/2`, i.e. a carry of
  `n + n` at place `r + 1`.
* `H2`: the remaining sieve core with the carry condition replaced by the digit condition
  `∃ r, p ≤ 2 (⌊n / p^r⌋ mod p)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1_H2_R2

open Finset

/-- A large base-`p` digit forces a carry. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- The remaining sieve core with the digit condition. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * ((M * (t + 1) - 1) / p ^ r % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB, hM⟩ := h2 k
  refine ⟨B, hB, fun M hkM hs => ?_⟩
  obtain ⟨T, G, hG, hcard, hgood⟩ := hM M hkM hs
  exact ⟨T, G, hG, hcard, fun t ht p hp hBp hpn i hi hd => h1 p _ hp (hgood t ht p hp hBp hpn i hi hd)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1_H2_R2
