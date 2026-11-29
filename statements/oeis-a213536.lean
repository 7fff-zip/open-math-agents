import Mathlib

/-!
# A cousin prime recurrence (OEIS A213536)

Source: https://oeis.org/A213536
Credit: @jarrettbranch

A213536: *a(1) = 14, and for n > 1, a(n) = a(n-1) + gcd(n+5, a(n-1)), if n is even, otherwise
a(n) = a(n-1) + gcd(n+1, a(n-1)).* The comments conjecture: *Record differences a(n) - a(n-1)
(A213537) are a strict subset of the smaller of cousin primes (A023200)*, and *Record differences
are an infinite sequence.* (The record differences begin `7, 13, 37, 79, 163, 499, …`.)

Conventions:
* `a n` is `a(n)` for `n ≥ 1` (`a 0` is set to `14` as well and is not used). The difference is
  `d n = a(n) - a(n-1)` for `n ≥ 2`; `n ≥ 2` is a record index when `d m < d n` for all
  `2 ≤ m < n`.
* A lesser cousin prime is a prime `p` with `p + 4` prime. "Strict subset" (not every lesser
  cousin prime occurs) is not formalized; `main` states that every record difference is a lesser
  cousin prime, and that there are infinitely many record indices.
-/

namespace OMA.S_oeis_a213536

/-- The sequence A213536. -/
def a : ℕ → ℕ
  | 0 => 14
  | 1 => 14
  | n + 2 => a (n + 1) + Nat.gcd (if (n + 2) % 2 = 0 then n + 7 else n + 3) (a (n + 1))

/-- The difference `a(n) - a(n-1)`. -/
def d (n : ℕ) : ℕ := a n - a (n - 1)

/-- `n` is a record index of the differences. -/
def IsRecord (n : ℕ) : Prop := 2 ≤ n ∧ ∀ m, 2 ≤ m → m < n → d m < d n

/-- The conjectures of A213536 on the record differences. -/
theorem main : (∀ n, IsRecord n → (d n).Prime ∧ (d n + 4).Prime) ∧ {n | IsRecord n}.Infinite := by
  sorry

end OMA.S_oeis_a213536
