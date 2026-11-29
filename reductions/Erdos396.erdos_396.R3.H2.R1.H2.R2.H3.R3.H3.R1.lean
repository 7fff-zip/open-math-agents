import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3
import Mathlib

/-!
# Valuations through the factorization (`R3.H2.R1.H2.R2.H3.R3.H3.R1`)

The step (under its four premises) asks for `B` and `n > k` and exponents `L p` such that at
the primes `p ≤ B` the power `p ^ L p` divides `n + 1` and bounds the `p`-adic valuation
`∑_{i ≤ k} v_p(n - i)` of the falling factorial, while at the primes `p > B` that valuation is at
most the number of base-`p` carry positions of `n + n`.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the factorization:
`padicValNat p m = m.factorization p` for prime `p`.

`H2` is the step with each `padicValNat p (n - i)` in the conclusion written as
`(n - i).factorization p`, the form in which the multiplicativity of `factorization` is available.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R1

open Finset
open scoped BigOperators

/-- The `p`-adic valuation is the exponent of `p` in the factorization. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

/-- The step with the valuations written through `factorization`. -/
def H2 : Prop :=
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom) →
  (∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0) →
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
  L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
  ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
  ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
  (∀ p : ℕ, p.Prime → p ≤ B →
  p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), (n - i).factorization p ≤ L p) ∧
  (∀ p : ℕ, p.Prime → B < p →
  ∑ i ∈ range (k + 1), (n - i).factorization p ≤
  ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3.H3 := by
  intro h1 h2 q1 q2 q3 q4 k
  obtain ⟨B, n, hn, L, ha, hb⟩ := h2 q1 q2 q3 q4 k
  have e : ∀ p : ℕ, p.Prime → ∑ i ∈ range (k + 1), padicValNat p (n - i) =
      ∑ i ∈ range (k + 1), (n - i).factorization p :=
    fun p hp => Finset.sum_congr rfl (fun i _ => h1 p (n - i) hp)
  refine ⟨B, n, hn, L, fun p hp hpB => ?_, fun p hp hpB => ?_⟩
  · rw [e p hp]; exact ha p hp hpB
  · rw [e p hp]; exact hb p hp hpB

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R1
