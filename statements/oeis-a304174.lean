import Mathlib

/-!
# OEIS A304174: the conjectured maximal residue 2^61/(3^32*993) in the Collatz 3x+1 problem

Source: https://oeis.org/A304174
Credit: Sudharsan Rajendiran

A304174 is the decimal expansion of `2^61/(3^32*993)`, the conjectured maximal residue in the 3x+1
problem. The residue of `n` is `2^h(n)/(3^t(n) * n)`, where `h(n)` (A006666) is the number of halving
steps and `t(n)` (A006667) the number of tripling steps of the trajectory of `n` to 1. It is conjectured
that `n = 993` yields the highest possible residue (for 993: `h = 61`, `t = 32`).

Conventions: `T n = n/2` for even `n` and `3n + 1` for odd `n`. The residue is only defined when the
trajectory reaches 1, so we state: for every `n ≥ 1` and every `k` that is the first time with
`T^[k] n = 1`, the residue `2^h/(3^t n)`, with `h` the number of even values among
`T^[j] n` (`j < k`) and `t = k - h`, is at most `2^61/(3^32*993)`. This does not assume the Collatz
conjecture.
-/

namespace OMA.S_oeis_a304174

/-- The Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The number of halving steps among the first `k` steps of the trajectory of `n`. -/
def halvings (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => T^[j] n % 2 = 0)).card

theorem main :
    ∀ n k : ℕ, 1 ≤ n → T^[k] n = 1 → (∀ j < k, T^[j] n ≠ 1) →
      (2 : ℚ) ^ halvings n k / ((3 : ℚ) ^ (k - halvings n k) * n) ≤
        (2 : ℚ) ^ 61 / ((3 : ℚ) ^ 32 * 993) := by
  sorry

end OMA.S_oeis_a304174
