import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.ModEq

/-!
# Primes in modular arithmetic progression

Source: https://mathoverflow.net/questions/377204 (Turbo, 23 November 2020)

Credit: @yhay81

Fix a prime `p` and an offset `c`. The first question asks for the largest `k` such that there
are primes `p₁ < ⋯ < p_k` with `p_i ≡ 2 i + 1 + c (mod p)` for every `i`, under the constraint
`2 k + 1 + c < p` from the question.

This states the answer given on MathOverflow, for a natural number offset `c ≥ 0` (the case
treated in that answer): the constraint is the only restriction, i.e. every `k` with
`2 k + 1 + c < p` is attained. The primes are indexed `1, …, k` by a function `q`. The other
questions (minimal size of `p₁`, `p_k`, of the product, and of the ratios) are not stated.
-/

namespace OMA.S_mo_377204

theorem main :
    ∀ p c k : ℕ, p.Prime → 2 * k + 1 + c < p →
      ∃ q : ℕ → ℕ, (∀ i j, 1 ≤ i → i < j → j ≤ k → q i < q j) ∧
        ∀ i, 1 ≤ i → i ≤ k → (q i).Prime ∧ q i ≡ 2 * i + 1 + c [MOD p] := by
  sorry

end OMA.S_mo_377204
