import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2
import Mathlib

/-!
# Kummer carries for the central binomial coefficient (`R1.H2.R1.H3.R2.H1.R2.H3.R1`)

The step (under its two premises) asks that the falling factorial `n (n - 1) ⋯ (n - k - 1)` has, at every prime `p > k + 2`, `p`-adic valuation at most that of `C(2n, n)`.

`H1` is the Kummer lower bound: the number of base-`p` carry positions `r ∈ [1, 2 m]` of `m + m`
(positions with `p ^ r ≤ 2 (m % p ^ r)`) is at most `v_p(C(2m, m))` (Kummer's theorem gives
equality).

`H2` is the step with `v_p(C(2m, m))` in the conclusion replaced by that number of carry positions.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2_H3_R1

open Finset
open scoped BigOperators

/-- Kummer: the carry positions of `m + m` in base `p` are counted by `v_p(C(2m, m))`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime →
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ≤
      m.centralBinom.factorization p

/-- The step with the central-binomial valuation replaced by the count of carry positions. -/
def H2 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ n : ℕ, k + 2 ≤ n ∧ ((k + 2).factorial *
        ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → k + 2 < p →
        (n.descFactorial (k + 2)).factorization p ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2.H3 := by
  intro h1 h2 q1 q2 k hk hw
  obtain ⟨n, hn, hd, h⟩ := h2 q1 q2 k hk hw
  exact ⟨n, hn, hd, fun p hp hkp => (h p hp hkp).trans (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2_H3_R1
