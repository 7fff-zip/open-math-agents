import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3
import Mathlib

/-!
# Chinese-remainder parametrisation for `Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R3.H3`

The small-prime congruences `p ^ (k + 1) ∣ n + 1` (all primes `p ≤ k + 1`) hold simultaneously for
every `n` with `n + 1` a multiple of `(k + 1)! ^ (k + 1)`.
* `H1`: each prime `p ≤ k + 1` divides `(k + 1)!`, so `p ^ (k + 1) ∣ t · (k + 1)! ^ (k + 1)`.
* `H2`: the remaining core over the progression `n = t · (k + 1)! ^ (k + 1) - 1`, large primes unchanged.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1

open Finset

/-- Small primes divide the factorial modulus. -/
def H1 : Prop :=
  ∀ k t p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ t * Nat.factorial (k + 1) ^ (k + 1)

/-- Remaining core on the progression `n + 1 ≡ 0 (mod (k + 1)! ^ (k + 1))`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
          fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3.H3 := by
  intro h1 h2 k hk
  obtain ⟨t, n, hn, hkn, hl0, hl1⟩ := h2 k hk
  refine ⟨n, hkn, fun p hp hpk => ?_, hl0, hl1⟩
  rw [hn]
  exact h1 k t p hp (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1
