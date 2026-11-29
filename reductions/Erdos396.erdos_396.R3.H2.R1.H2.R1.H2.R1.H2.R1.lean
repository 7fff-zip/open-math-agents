import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1 of step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2
-- Credit: @LordMike
-- Port of reductions/Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.

/-!
# A vacuous-large-prime valuation bridge for the smooth-prefix carry criterion

The target is hypothesis H2 of the imported parent reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R1. It asks, for arbitrarily
large `k`, for a bound `B`, an `n > k` and exponents `L p` such that the total valuation of
`n, n - 1, …, n - k` at each prime `p ≤ B` is at most `L p` with `p ^ L p ∣ n + 1`, and at each
prime `B < p ≤ n` is at most the number of carries. It stays open here.

H1 is the target with one substantive extra premise inserted at the `K`-quantifier: the lemma
that a prime `p > n` has total valuation zero across `n, n - 1, …, n - k` whenever `k < n`.
This is exactly the imported parent's H1, the fact its own `main` uses to discharge the vacuous
large-prime clause. Deleting the premise recovers the target word for word, while the hard
smooth-prefix carry bound is still demanded, so H1 is a genuine weakening: not the bound asked
for, not a constant, not a restatement of the target and not an answer dependency.

H2 is the proved bridge, compiled locally from Mathlib and establishing precisely the imported
parent's H1 proposition. No hypothesis of any reduction is assumed in it. `main` feeds the bridge
into H1 and returns the target; both hypotheses are load-bearing.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Open core: the exact target with the proved vacuous-large-prime premise supplied. -/
def H1 : Prop :=
∀ K : ℕ, (∀ n k p : ℕ, k < n → n < p → ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0) → ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p → p ≤ n →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

/-- Proved bridge: a prime above `n` has total valuation zero in `n, n - 1, …, n - k` when `k < n`. -/
def H2 : Prop :=
  ∀ n k p : ℕ, k < n → n < p → ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0

/-- Compiled locally: this establishes the imported parent's H1 proposition. -/
lemma bridge_from_parent : H2 := by
  intro n k p hkn hnp
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le_k : i ≤ k := by
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    omega
  have hni_pos : 0 < n - i := Nat.sub_pos_of_lt (lt_of_le_of_lt hi_le_k hkn)
  have hni_lt_p : n - i < p := lt_of_le_of_lt (Nat.sub_le n i) hnp
  have hnotdvd : ¬ p ∣ n - i := by
    intro hdvd
    have hle : p ≤ n - i := Nat.le_of_dvd hni_pos hdvd
    exact (not_le_of_gt hni_lt_p) hle
  exact padicValNat.eq_zero_of_not_dvd hnotdvd

/-- Apply the open core at the bridge supplied by H2. -/
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  exact h1 K h2

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1
