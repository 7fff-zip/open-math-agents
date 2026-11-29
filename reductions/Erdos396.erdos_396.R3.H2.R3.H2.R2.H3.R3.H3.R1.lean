import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3
import Mathlib

/-!
# Legendre terms as carry indicators (`R3.H2.R3.H2.R2.H3.R3.H3.R1`)

The step (under its four premises) asks for `n > k` with, at every prime `p`,
`∑_{i ≤ k} v_p(n - i) ≤ ∑_{1 ≤ j ≤ 2 n} (⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋)`.

`H1` evaluates each Legendre term: `⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋` is `1` when there is a carry
at position `j` (that is, `p ^ j ≤ 2 (n % p ^ j)`) and `0` otherwise.

`H2` is the step with the Legendre sum replaced by the number of carry positions
`j ∈ [1, 2 n]`. By `H1` the two quantities are equal.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1

open Finset
open scoped BigOperators

/-- Each Legendre term of the central binomial coefficient is the carry indicator at position `j`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 0 < p →
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

/-- The step with the Legendre sum replaced by the count of carry positions. -/
def H2 : Prop :=
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom) →
  (∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0) →
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
  L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
  ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
  ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
  ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
  ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H3 := by
  intro h1 h2 q1 q2 q3 q4 k
  obtain ⟨n, hn, h⟩ := h2 q1 q2 q3 q4 k
  refine ⟨n, hn, fun p hp => ?_⟩
  have e : ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) =
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun j _ => h1 p n j hp.pos)
  rw [e]
  exact h p hp

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1
