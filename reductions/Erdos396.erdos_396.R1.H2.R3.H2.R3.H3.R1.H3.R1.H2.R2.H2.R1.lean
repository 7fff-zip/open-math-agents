import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R2
import Mathlib

/-!
# Valuations through the factorization (`R1.H2.R3.H2.R3.H3.R1.H3.R1.H2.R2.H2.R1`)

The step asks for `n` with `n + 1` a multiple of `(k + 1)! ^ (k + 1)` such that each factor `n - i` has,
at every prime `p > k` dividing it, `p`-adic valuation at most a count of large base-`p` digits of `n`.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the factorization:
`padicValNat p m = m.factorization p` for prime `p`.

`H2` is the step with each `padicValNat p (n - i)` written as `(n - i).factorization p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R2_H2_R1

open Finset

/-- The `p`-adic valuation is the exponent of `p` in the factorization. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

/-- The step with the valuations written through `factorization`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨t, n, he, hn, h⟩ := h2 k hk
  exact ⟨t, n, he, hn, fun p hp hkp i hi hd => by rw [h1 p (n - i) hp]; exact h p hp hkp i hi hd⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R2_H2_R1
