import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Legendre terms as carry indicators (`R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1`)

The step asks for `n` with `n + 1` a multiple of `(k + 1)! ^ (k + 1)` such that the `p`-adic valuations of
the factors `n - i` at the large primes are bounded by carry counts of `n + n`.

`H1` evaluates each Legendre term: `⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋` is `1` when there is a carry
at position `j` (that is, `p ^ j ≤ 2 (n % p ^ j)`) and `0` otherwise.

`H2` is the step with each Legendre sum replaced by the number of carry positions in the same
range. By `H1` the two quantities are equal.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Each Legendre term of the central binomial coefficient is the carry indicator at position `j`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 0 < p →
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

/-- The step with the Legendre sums replaced by counts of carry positions. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p)))).filter fun j => p ^ j ≤ 2 * (((n - i) / p ^ (n - i).factorization p) % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  have e : ∀ p X : ℕ, 0 < p →
      ∑ j ∈ Icc 1 (Nat.log p (2 * X)), ((2 * X) / p ^ j - 2 * (X / p ^ j)) =
      ((Icc 1 (Nat.log p (2 * X))).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    intro p X hp
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun j _ => h1 p X j hp)
  obtain ⟨t, n, he, hn, hb, hc⟩ := h2 k hk
  refine ⟨t, n, he, hn, fun p hp hkp hp2 i hi => ?_, fun p hp hkp i hi hd => ?_⟩
  · rw [e p n hp.pos]; exact hb p hp hkp hp2 i hi
  · rw [e p _ hp.pos]; exact hc p hp hkp i hi hd

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
