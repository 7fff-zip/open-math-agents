import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# Carry positions are at most `log_p (2 n)` (`R1.H2.R2.H2.R1.H2.R3.H3.R1.H2.R2`)

The step bounds `p`-adic valuations of the factors `n - i` by the number of base-`p` carry positions
`j ∈ [1, log_p (2 n)]` of `n + n`.

`H1` bounds carry positions: if `j ≥ 1` and `p ^ j ≤ 2 (n % p ^ j)` then `j ≤ log_p (2 n)`,
since `p ^ j ≤ 2 (n % p ^ j) ≤ 2 n`.

`H2` is the step with the carry positions counted over the range `[1, 2 n]` instead of
`[1, log_p (2 n)]`. By `H1` every carry position in that range lies in `[1, log_p (2 n)]`, so the
counts agree and `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R2

open Finset
open scoped BigOperators

/-- A base-`p` carry position `j ≥ 1` of `n` satisfies `j ≤ log_p (2 n)`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

/-- The step with carry positions counted over `[1, 2 n]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.Ico 1 (2 * ((n - i) / p) + 1)).filter fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 k hk
  have sub : ∀ p X : ℕ, p.Prime →
      ((Finset.Ico 1 (2 * X + 1)).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * X))).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    intro p X hp
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj.1.1, h1 p X j hp hj.1.1 hj.2⟩, hj.2⟩
  obtain ⟨n, hn, ha, hb, hc⟩ := h2 k hk
  exact ⟨n, hn, fun p hp hkp => (ha p hp hkp).trans (sub p n hp),
    fun p hp hkp hp2 i hi => (hb p hp hkp hp2 i hi).trans (sub p n hp),
    fun p hp hkp i hi hd => (hc p hp hkp i hi hd).trans (sub p _ hp)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R2
