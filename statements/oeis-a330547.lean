import Mathlib

/-!
# OEIS A330547: a(1) = 2, a(n) = a(n-1) + (-1)^(n+1) (prime(n) - prime(n-1))

Source: https://oeis.org/A330547
Credit: Sudharsan Rajendiran

A330547 is defined by `a(1) = 2` and `a(n) = a(n-1) + (-1)^(n+1) * (prime(n) - prime(n-1))` for
`n ≥ 2`, where `prime(k)` is the `k`-th prime. M. Farrokhi D. G. conjectured (Nov 2023): for an
integer `k` let `X_k` be the set of all `n` with `(-1)^n * a(n) = 2k - 1`; if `a, b` are integers
with `a ≠ 0`, then `X_k` contains infinitely many terms of the arithmetic progression
`{a*m + b : m integer}`. We state this for every integer `k`, as `Set.Infinite`.

Conventions: the offset is 1, so `X_k` consists of indices `n ≥ 1`; `prime(k) = Nat.nth Nat.Prime (k - 1)`
(so `prime(1) = 2`). The value `s 0 = 0` is a placeholder outside the offset. The sequence is named
`s` here and the progression parameters `a, b`.
-/

namespace OMA.S_oeis_a330547

/-- The `k`-th prime for `k ≥ 1` (`prime 1 = 2`). -/
noncomputable def prime (k : ℕ) : ℤ :=
  (Nat.nth Nat.Prime (k - 1) : ℤ)

/-- A330547(n) for `n ≥ 1`: `s 1 = 2` and `s n = s (n-1) + (-1)^(n+1) (prime n - prime (n-1))`. -/
noncomputable def s : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | n + 2 => s (n + 1) + (-1) ^ (n + 3) * (prime (n + 2) - prime (n + 1))

theorem main :
    ∀ k a b : ℤ, a ≠ 0 →
      Set.Infinite {n : ℕ | 1 ≤ n ∧ (-1 : ℤ) ^ n * s n = 2 * k - 1 ∧
        ∃ m : ℤ, (n : ℤ) = a * m + b} := by
  sorry

end OMA.S_oeis_a330547
