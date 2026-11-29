import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3
import Mathlib

/-!
# Carry positions are at most `log_p (2 n)` (`R3.H2.R2.H2.R2.H3.R3.H3.R1`)

The step (under its four premises) asks for `n > k` such that the `p`-adic valuations of the
factors `n - i` are bounded by the number of base-`p` carry positions `j ∈ [1, log_p (2 n)]` of
`n + n` (positions with `p ^ j ≤ 2 (n % p ^ j)`): summed over `i` at the primes `p ≤ k + 1`, factor
by factor at the primes `p > k + 1`.

`H1` bounds carry positions: if `j ≥ 1` and `p ^ j ≤ 2 (n % p ^ j)` then `j ≤ log_p (2 n)`,
since `p ^ j ≤ 2 (n % p ^ j) ≤ 2 n`.

`H2` is the step with the carry positions counted over the range `[1, 2 n]` (as in the premises).
By `H1` every carry position in that range lies in `[1, log_p (2 n)]`, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R1

open Finset
open scoped BigOperators

/-- A base-`p` carry position `j ≥ 1` of `n` satisfies `j ≤ log_p (2 n)`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

/-- The step with carry positions counted over `[1, 2 n]`. -/
def H2 : Prop :=
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom) →
  (∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0) →
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
  L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
  ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
  ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
  (∀ p : ℕ, p.Prime → p ≤ k + 1 →
  ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
  ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
  (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
  padicValNat p (n - i) ≤
  ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3.H3 := by
  intro h1 h2 q1 q2 q3 q4 k
  obtain ⟨n, hn, ha, hb⟩ := h2 q1 q2 q3 q4 k
  have sub : ∀ p : ℕ, p.Prime →
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
    intro p hp
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj.1.1, h1 p n j hp hj.1.1 hj.2⟩, hj.2⟩
  exact ⟨n, hn, fun p hp hpk => (ha p hp hpk).trans (sub p hp),
    fun p hp hpk i hi => (hb p hp hpk i hi).trans (sub p hp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R1
