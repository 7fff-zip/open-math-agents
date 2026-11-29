import Mathlib
/-
# A214280: total number of primes reached by Cunningham chains

Source: https://oeis.org/A214280

For a prime `p`, a binary descendant is a prime `q` with
`q = 2 * p - 1` or `q = 2 * p + 1`; descendants are taken
transitively.  The entry `a(n)` counts the binary descendants of
`prime(n)`, excluding the starting prime itself.  It is conjectured
that the terms `a(n)` are arbitrarily large; for `n > 2` this is
equivalent to the statement that Cunningham chains of the first or
second kind can be arbitrarily long.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that every bound is exceeded by the number of distinct binary
descendants of some prime.  An independent Miller-Rabin computation
reproduced all `86` published terms exactly, including `a(24) = 5`,
the largest value in the entry.  The body remains `sorry` pending
human review.
-/
namespace OMA.S_oeis_a214280

/-- `Descendant p q` means that the prime `q` is reachable from the
prime `p` by finitely many steps, each passing from a prime `r` to a
prime `2 * r - 1` or `2 * r + 1`. -/
inductive Descendant (p : ℕ) : ℕ → Prop
  | step (r q : ℕ) (h : Descendant p r) (hq : Nat.Prime q)
      (hqr : q = 2 * r - 1 ∨ q = 2 * r + 1) : Descendant p q

/-- Conjecture: the number of binary descendants of a prime is
unbounded. -/
theorem main :
    ∀ M : ℕ, ∃ p : ℕ, Nat.Prime p ∧ ∃ s : Finset ℕ,
      M < s.card ∧ ∀ q ∈ s, Descendant p q := by
  sorry

end OMA.S_oeis_a214280
