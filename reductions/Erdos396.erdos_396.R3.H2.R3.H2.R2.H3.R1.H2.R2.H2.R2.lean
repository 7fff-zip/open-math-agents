import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R2
import Mathlib

/-!
# Legendre terms as carry indicators (`R3.H2.R3.H2.R2.H3.R1.H2.R2.H2.R2`)

The step bounds `p`-adic valuations by the Legendre sum `∑_j (⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋)` of `C(2n, n)`.

`H1` evaluates each Legendre term: `⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋` is `1` when there is a carry
at position `j` (that is, `p ^ j ≤ 2 (n % p ^ j)`) and `0` otherwise.

`H2` is the step with each Legendre sum replaced by the number of carry positions in the same
range. By `H1` the two quantities are equal.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R2_H2_R2

open Finset

/-- Each Legendre term of the central binomial coefficient is the carry indicator at position `j`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 0 < p →
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

/-- The step with the Legendre sums replaced by counts of carry positions. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    (Nat.descFactorial n (k + 1)).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R2.H2 := by
  intro h1 h2 K
  have e : ∀ p X : ℕ, 0 < p →
      ∑ j ∈ Finset.Ico 1 (2 * X + 1), ((2 * X) / p ^ j - 2 * (X / p ^ j)) =
      ((Finset.Ico 1 (2 * X + 1)).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    intro p X hp
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun j _ => h1 p X j hp)
  obtain ⟨k, hK, n, hn, h⟩ := h2 K
  exact ⟨k, hK, n, hn, fun p hp => by rw [e p n hp.pos]; exact h p hp⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R2_H2_R2
