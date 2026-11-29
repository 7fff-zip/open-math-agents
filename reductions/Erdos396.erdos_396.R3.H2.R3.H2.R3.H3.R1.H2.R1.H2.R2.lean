import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1
import Mathlib

/-!
# Kummer carries for the central binomial coefficient (`R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R2`)

The step asks for arbitrarily large `k` and `n > k` with `∑_{i ≤ k} v_p(n - i) ≤ v_p(C(2n, n))` at every prime `p`.

`H1` is the Kummer lower bound: the number of base-`p` carry positions `r ∈ [1, 2 m]` of `m + m`
(positions with `p ^ r ≤ 2 (m % p ^ r)`) is at most `v_p(C(2m, m))` (Kummer's theorem gives
equality).

`H2` is the step with `v_p(C(2n, n))` replaced by that number of carry positions.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R2

open Finset

/-- Kummer: the carry positions of `m + m` in base `p` are counted by `v_p(C(2m, m))`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime →
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ≤
      m.centralBinom.factorization p

/-- The step with the central-binomial valuation replaced by the count of carry positions. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hn, h⟩ := h2 K
  exact ⟨k, hK, n, hn, fun p hp => (h p hp).trans (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R2
