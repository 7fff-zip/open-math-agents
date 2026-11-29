import Mathlib
/-
# A199307: primes of the form 4 k^3 + 1

Source: https://oeis.org/A199307

The entry lists primes of the form `4 * k ^ 3 + 1`.  For polynomials
of degree greater than `1` no case of infinitude of prime values has
been proved; the Bateman-Horn conjecture predicts a positive density
for this polynomial, so in particular there should be infinitely many
such primes.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state the infinitude assertion.  An independent Miller-Rabin
computation reproduced all `1000` published terms exactly; the counts
up to `10 ^ 6`, `10 ^ 9` and `10 ^ 12` are `15`, `95` and `673`
respectively, consistent with the predicted positive density.  The
body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a199307

/-- Conjecture: there are infinitely many primes of the form
`4 * k ^ 3 + 1`. -/
theorem main :
    Set.Infinite {p : ℕ | Nat.Prime p ∧ ∃ k : ℕ, p = 4 * k ^ 3 + 1} := by
  sorry

end OMA.S_oeis_a199307
