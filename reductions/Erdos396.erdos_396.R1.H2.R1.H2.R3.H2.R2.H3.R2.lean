import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Locating a prime in the falling factorial (`R1.H2.R1.H2.R3.H2.R2.H3.R2`)

The step (under its two premises) asks for a positive proportion of `n ≥ 18` such that every
prime `p` with `N < p ^ d` dividing the falling factorial `n (n - 1) ⋯ (n - 17)` divides `C(2n, n)`.

`H1` locates the prime: a prime dividing the falling factorial `n.descFactorial (k + 1)` divides
one of its factors `n - i` with `i ≤ k`.

`H2` is the step with the condition stated factor by factor: every such prime dividing some
`n - i` (`i ≤ 17`) divides `C(2n, n)`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2

open Finset
open scoped Classical

/-- A prime dividing a falling factorial divides one of its factors. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → ∃ i ≤ k, p ∣ n - i

/-- The step with the divisibility condition stated factor by factor. -/
def H2 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ p : ℕ, p.Prime → N < p ^ d → ∀ i ≤ 17, p ∣ n - i → p ∣ n.centralBinom)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H3 := by
  intro h1 h2 q1 q2 d₀
  obtain ⟨d, hd, h⟩ := h2 q1 q2 d₀
  refine ⟨d, hd, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left d (Finset.card_le_card ?_))⟩
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, hn.2.1, fun p hp hpd hdiv => ?_⟩
  obtain ⟨i, hi, hpi⟩ := h1 n 17 p hp hdiv
  exact hn.2.2 p hp hpd i hi hpi

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2
