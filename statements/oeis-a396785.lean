import Mathlib

/-!
# OEIS A396785: primes that do not appear at division steps of A381466

Source: https://oeis.org/A396785
Credit: Sudharsan Rajendiran

A381466 is defined by `b(0) = 4` and, for `n > 0`, `b(n) = b(n-1) + n` if `g = 1`, otherwise
`b(n) = n/g`, where `g = gcd(b(n-1), n)`. A396785 lists the primes `p` such that `b(k*p) ≠ p` for
all `k > 1`, i.e. the primes that never appear at a division step (terms 17, 103, 211, 499, 691, ...).
Sam Chapman (Jun 2026) conjectures that there are infinitely many terms. We state this conjecture.

Conventions: `b` is computed in `ℕ` (`n / g` is exact division when `g > 1` divides `n`).
-/

namespace OMA.S_oeis_a396785

/-- A381466(n). -/
def b : ℕ → ℕ
  | 0 => 4
  | n + 1 =>
    if Nat.gcd (b n) (n + 1) = 1 then b n + (n + 1) else (n + 1) / Nat.gcd (b n) (n + 1)

/-- `p` belongs to A396785: a prime with `b (k * p) ≠ p` for all `k > 1`. -/
def InSeq (p : ℕ) : Prop := p.Prime ∧ ∀ k : ℕ, 1 < k → b (k * p) ≠ p

theorem main : Set.Infinite {p : ℕ | InSeq p} := by
  sorry

end OMA.S_oeis_a396785
