import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Kummer carry count for the large primes (`R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R2`)

The step asks for `n > k` with `p ^ (k + 1) ∣ n + 1` for the primes `p ≤ k + 1`, and, for every
prime `p > k + 1` dividing a factor `n - i` (`i ≤ k`),
`padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p`.

`H1` (Kummer, via `Nat.factorization_choose'`): the number of carry positions
`j ∈ [1, log_p (2 n)]` with `p ^ j ≤ 2 (n % p ^ j)` is at most
`(Nat.centralBinom n).factorization p` (in fact equal).

`H2` is the step with `(Nat.centralBinom n).factorization p` replaced by that carry count: the
large-prime condition stated through the base-`p` digits of `n`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2

open Finset

/-- Kummer: the carry count of `n + n` in base `p` is at most the valuation of `centralBinom n`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤
      (Nat.centralBinom n).factorization p

/-- The step with the large-prime condition stated as a carry count. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hsmall, hbig⟩ := h2 k
  exact ⟨n, hkn, hsmall, fun p hp hkp i hi hpi => (hbig p hp hkp i hi hpi).trans (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2
