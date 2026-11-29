import Mathlib

/-!
# MathOverflow 344887: positivity of a finite sum involving Stirling numbers of the first kind

Source: https://mathoverflow.net/questions/344887
Credit: Sudharsan Rajendiran

The question asks to prove that, for `1 ≤ m, k ≤ n - 1`,
`S(k, n, m) = ∑_{i=0}^{n-m-1} ∑_{j=0}^{k-1} (-1)^(i+j) C(n, j) (k-j)^m [j, j-i] [n-j, m+1+i-j]`
is positive, where `[x, y]` is the unsigned Stirling number of the first kind.

Conventions: `[x, y]` is `Nat.stirlingFirst x y` when `y ≥ 0` and `0` when the lower index
`y` is a negative integer (here the upper index is always a natural number). The sum is
computed in `ℤ`. The reading was checked numerically: `S > 0` for all `n ≤ 15`, and
`S(1, n, m) = [n, m+1]` and `S(k, n, m) = S(n-k, n, m)` as stated in the question.
-/

namespace OMA.S_mo_344887

/-- The unsigned Stirling number of the first kind `[a, b]`, zero for a negative lower index. -/
def st (a : ℕ) (b : ℤ) : ℤ := if 0 ≤ b then (Nat.stirlingFirst a b.toNat : ℤ) else 0

/-- The sum `S(k, n, m)` of the question. -/
def S (k n m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n - m), ∑ j ∈ Finset.range k,
    (-1) ^ (i + j) * (n.choose j : ℤ) * ((k : ℤ) - j) ^ m * st j ((j : ℤ) - i) *
      st (n - j) ((m : ℤ) + 1 + i - j)

theorem main :
    ∀ k n m : ℕ, 1 ≤ m → m ≤ n - 1 → 1 ≤ k → k ≤ n - 1 → 0 < S k n m := by
  sorry

end OMA.S_mo_344887
