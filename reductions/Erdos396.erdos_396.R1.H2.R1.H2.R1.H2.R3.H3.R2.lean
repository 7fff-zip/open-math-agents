import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Carry positions are at most `log_p (n + n)` (`R1.H2.R1.H2.R1.H2.R3.H3.R2`)

The step (under its two premises) asks for `t` such that, with `M = 2431 * 18!` and `n = M (t + 1) - 1`,
for every `i < 18` the number `q = M / (i + 1) * (t + 1) - 1` has at each prime factor `p` valuation at
most the number of base-`p` carry positions `a ∈ [1, log_p (n + n)]` of `n + n`.

`H1` bounds carry positions: if `a ≥ 1` and `p ^ a ≤ n % p ^ a + n % p ^ a` then
`a ≤ log_p (n + n)`.

`H2` is the step with the carry positions counted over `[1, n + n]`; by `H1` these all lie in
`[1, log_p (n + n)]`, so the counts agree.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R2

open Finset

/-- A base-`p` carry position `a ≥ 1` of `n + n` satisfies `a ≤ log_p (n + n)`. -/
def H1 : Prop :=
  ∀ p n a : ℕ, p.Prime → 1 ≤ a → p ^ a ≤ n % p ^ a + n % p ^ a → a ≤ Nat.log p (n + n)

/-- The step with the carry positions counted over `[1, n + n]`. -/
def H2 : Prop :=
  (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
  ∃ t : ℕ,
    let M := 2431 * Nat.factorial 18
    let n := M * (t + 1) - 1
    ∀ i ∈ range 18, let q := M / (i + 1) * (t + 1) - 1
      ∀ p ∈ q.primeFactors, q.factorization p ≤
        ((Ico 1 (n + n + 1)).filter fun a =>
          p ^ a ≤ n % p ^ a + n % p ^ a).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3.H3 := by
  intro h1 h2 q1 q2
  obtain ⟨t, ht⟩ := h2 q1 q2
  refine ⟨t, ?_⟩
  intro M n i hi q p hp
  refine (ht i hi p hp).trans (Finset.card_le_card ?_)
  intro a ha
  rw [Finset.mem_filter, Finset.mem_Ico] at ha ⊢
  exact ⟨⟨ha.1.1, Nat.lt_succ_of_le (h1 p n a (Nat.prime_of_mem_primeFactors hp) ha.1.1 ha.2)⟩, ha.2⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R2
