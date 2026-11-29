import Mathlib

/-!
# Common ones of cyclic shifts of the concatenated binary integers

Source: https://mathoverflow.net/questions/288094
Credit: @jarrettbranch

For `n ≥ 3` let `X(n)` be the binary vector concatenating the representations of `1, 2, …, n`, each
written with `w = ⌊log₂ n⌋ + 1` bits, and let `X^m(n)` (`0 ≤ m ≤ n - 1`) be its cyclic shift by `m`
blocks (`X^1(n) = [n, 1, 2, …, n-1]`). *The conjecture is: … For all `m` and `k`, we have
`|X^m(n) ∩ X^k(n)| ≡ 0 (mod 2)` if and only if `n = 2^s - 1`*, where `|X ∩ Y|` counts the positions
where both vectors have a one.

Conventions:
* Blocks have the same width, so bits are aligned blockwise: block `j` of `X^m` and of `X^k` hold
  the numbers `j - m` and `j - k` (indices mod `n`, numbers `1, …, n`), and `|X^m ∩ X^k|` is the sum
  over the blocks of the number of ones of the bitwise and of these two numbers (the zero padding
  contributes nothing). Reindexing, it depends only on `d = (m - k) mod n`, and equals
  `Σ_{j < n} ones((j + 1) AND (((j + d) mod n) + 1))`; every `d < n` occurs.
* The number of ones of `x` is the digit sum `(Nat.digits 2 x).sum`.
* `main` states the conjecture.
-/

namespace OMA.S_mo_288094

/-- `|X^m(n) ∩ X^k(n)|` for `(m - k) mod n = d`. -/
def common (n d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (Nat.digits 2 ((j + 1) &&& ((j + d) % n + 1))).sum

/-- The conjecture of mo-288094. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ((∀ d < n, Even (common n d)) ↔ ∃ s : ℕ, n = 2 ^ s - 1) := by
  sorry

end OMA.S_mo_288094
