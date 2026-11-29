import Mathlib

/-!
# OEIS A297574: Sun's congruence conjecture for Lucas sequences u(m) ≡ u(n) (mod m n)

Source: https://oeis.org/A297574
Credit: Sudharsan Rajendiran

A297574(n) is the least integer `m > n` with `2^m ≡ 2^n (mod m n)`; the entry proves that for any
integer `a` and `n > 0` there are infinitely many `m` with `a^m ≡ a^n (mod m n)`. Zhi-Wei Sun
(Jan 2018) conjectured the analogue for Lucas sequences: let `A, B` be integers with
`A^2 ≠ 4B`, let `u(0) = 0, u(1) = 1, u(n+1) = A u(n) - B u(n-1)` and
`v(0) = 2, v(1) = A, v(n+1) = A v(n) - B v(n-1)`. Then for any integer `n > 0` there are
infinitely many positive integers `m` with `u(m) ≡ u(n) (mod m n)`, and also infinitely many
positive integers `m` with `v(m) ≡ v(n) (mod m n)`. We state both parts as a conjunction, for all
such `A, B` and `n`.
-/

namespace OMA.S_oeis_a297574

/-- The Lucas sequence `u(n)` with parameters `A, B`. -/
def u (A B : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => A * u A B (n + 1) - B * u A B n

/-- The companion Lucas sequence `v(n)` with parameters `A, B`. -/
def v (A B : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => A
  | (n + 2) => A * v A B (n + 1) - B * v A B n

theorem main :
    ∀ A B : ℤ, A ^ 2 ≠ 4 * B → ∀ n : ℕ, 0 < n →
      Set.Infinite {m : ℕ | 0 < m ∧ u A B m ≡ u A B n [ZMOD ((m : ℤ) * n)]} ∧
        Set.Infinite {m : ℕ | 0 < m ∧ v A B m ≡ v A B n [ZMOD ((m : ℤ) * n)]} := by
  sorry

end OMA.S_oeis_a297574
