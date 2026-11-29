import Mathlib

/-!
# OEIS A292618: first of 8 consecutive primes a,...,h with a + g = c + e and b + h = d + f

Source: https://oeis.org/A292618
Credit: Sudharsan Rajendiran

A292618 lists the primes `a` that are the first of 8 consecutive primes `a, b, c, d, e, f, g, h`
with `a + g = c + e` and `b + h = d + f`. Robert Israel remarked (Sep 20 2017) that Dickson's
conjecture implies that there are infinitely many prime octuplets of forms such as
`x, x+4, x+10, x+12, x+18, x+22, x+28, x+30`, and thus infinitely many members of the sequence.
We state the conditional claim: Dickson's conjecture implies that the sequence is infinite.

Formalization conventions: `p i = Nat.nth Nat.Prime i` is the `i`-th prime counting from
`p 0 = 2`, so `p i, ..., p (i+7)` are 8 consecutive primes. Dickson's conjecture: for linear forms
`c_i n + b_i` (`c_i ≥ 1`) such that no prime divides `prod_i (c_i n + b_i)` for every integer `n`,
there are infinitely many natural `n` at which all forms are positive primes.
-/

namespace OMA.S_oeis_a292618

/-- The `i`-th prime, `p 0 = 2`. -/
noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- `q` is a term of A292618: `q = p i` and the 8 consecutive primes `p i, ..., p (i+7)` satisfy
`a + g = c + e` and `b + h = d + f`. -/
def IsTerm (q : ℕ) : Prop :=
  ∃ i : ℕ, q = p i ∧ p i + p (i + 6) = p (i + 2) + p (i + 4) ∧
    p (i + 1) + p (i + 7) = p (i + 3) + p (i + 5)

/-- Dickson's conjecture on simultaneous prime values of linear forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ q : ℕ, q.Prime → ∃ n : ℤ, ¬ (q : ℤ) ∣ ∏ i, (c i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, 0 < c i * n + b i ∧ (c i * n + b i).natAbs.Prime}

theorem main : Dickson → Set.Infinite {q : ℕ | IsTerm q} := by
  sorry

end OMA.S_oeis_a292618
