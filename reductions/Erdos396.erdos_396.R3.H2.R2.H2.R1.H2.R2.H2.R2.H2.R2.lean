import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Kummer carries for the central binomial coefficient (`R3.H2.R2.H2.R1.H2.R2.H2.R2.H2.R2`)

The step asks for arbitrarily large `k` and `n > k` such that the falling factorial has `p`-adic
valuation at most `v_p(C(2n, n))` at the primes `p ≤ k + 1`, and each factor `n - i` does at the
primes `p > k + 1`.

`H1` is the Kummer lower bound: the number of base-`p` carry positions `r ∈ [1, 2 m]` of `m + m`
(positions with `p ^ r ≤ 2 (m % p ^ r)`) is at most `v_p(C(2m, m))` (Kummer's theorem gives
equality).

`H2` is the step with `v_p(C(2n, n))` replaced by that number of carry positions.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2

open Finset

/-- Kummer: the carry positions of `m + m` in base `p` are counted by `v_p(C(2m, m))`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime →
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ≤
      m.centralBinom.factorization p

/-- The step with the central-binomial valuation replaced by the count of carry positions. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.descFactorial n (k + 1)).factorization p ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hn, ha, hb⟩ := h2 K
  exact ⟨k, hK, n, hn, fun p hp hkp => (ha p hp hkp).trans (h1 p n hp),
    fun p hp hkp i hi => (hb p hp hkp i hi).trans (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2
