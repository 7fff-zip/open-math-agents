import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R1
import Mathlib

/-!
# Legendre terms as carry indicators (`R1.H2.R2.H2.R3.H2.R3.H3.R1.H2.R2`)

The step bounds `p`-adic valuations by the Legendre sum `∑_j (⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋)` of `C(2n, n)`.

`H1` evaluates each Legendre term: `⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋` is `1` when there is a carry
at position `j` (that is, `p ^ j ≤ 2 (n % p ^ j)`) and `0` otherwise.

`H2` is the step with each Legendre sum replaced by the number of carry positions in the same
range. By `H1` the two quantities are equal.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R1_H2_R2

open Finset
open scoped BigOperators

/-- Each Legendre term of the central binomial coefficient is the carry indicator at position `j`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 0 < p →
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

/-- The step with the Legendre sums replaced by counts of carry positions. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2 k hk
  have e : ∀ p X : ℕ, 0 < p →
      ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * X)), ((2 * X) / p ^ j - 2 * (X / p ^ j)) =
      ((Finset.Icc 1 (Nat.log p (2 * X))).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    intro p X hp
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun j _ => h1 p X j hp)
  obtain ⟨n, hn, ha, hb⟩ := h2 k hk
  exact ⟨n, hn, fun p hp hkp => by rw [e p n hp.pos]; exact ha p hp hkp,
    fun p hp hkp i hi hd => by rw [e p n hp.pos]; exact hb p hp hkp i hi hd⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R1_H2_R2
