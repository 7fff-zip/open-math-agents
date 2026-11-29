import Mathlib

/-!
# MathOverflow 315313: non-injectivity of a rational function on admissible triples

Source: https://mathoverflow.net/questions/315313
Credit: Sudharsan Rajendiran

Let `p > 11` be a prime and consider the triples of positive integers `x < y < z < 2p`, each coprime
to `p`, with `x + y + z = 3p`. The question asks to show that
`f(x, y, z) = (xy + xz + yz - 2p^2) / (xyz)` is non-injective on these triples, i.e. that two
distinct such triples have the same value of `f`. The asker verified this for all primes up to
`5000`.

Conventions: triples are `(x, y, z) : ℕ × ℕ × ℕ` and `f` is computed in `ℚ`. Since `x, y, z` are
coprime to the prime `p`, they are positive automatically.
-/

namespace OMA.S_mo_315313

/-- The admissible triples for the prime `p`: `x < y < z < 2p`, each coprime to `p`,
with `x + y + z = 3p`. -/
def Admissible (p : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 2 * p ∧
    Nat.Coprime t.1 p ∧ Nat.Coprime t.2.1 p ∧ Nat.Coprime t.2.2 p ∧ t.1 + t.2.1 + t.2.2 = 3 * p

/-- `f(x, y, z) = (xy + xz + yz - 2p^2) / (xyz)` in `ℚ`. -/
def f (p : ℕ) (t : ℕ × ℕ × ℕ) : ℚ :=
  ((t.1 * t.2.1 + t.1 * t.2.2 + t.2.1 * t.2.2 : ℚ) - 2 * (p : ℚ) ^ 2) / (t.1 * t.2.1 * t.2.2 : ℚ)

theorem main :
    ∀ p : ℕ, p.Prime → 11 < p →
      ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s ≠ t ∧ f p s = f p t := by
  sorry

end OMA.S_mo_315313
