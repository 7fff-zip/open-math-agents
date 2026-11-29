import Mathlib

/-!
# A045911: neither a cube nor a cube plus a prime

Source: https://oeis.org/A045911
Credit: @gaudinfrederic

Definition (OEIS): numbers that are neither a cube nor the sum of a
nonnegative cube and a prime.

Conjecture (Daniel Forgues, verbatim in the entry): "The graph seems to
suggest either that (is there a conjecture?): ... the sequence is
finite (at some point, no more integers survive)." `main` states that
finiteness option of the suggested conjecture.

## Encoding

* `IsCube n`: `∃ k : ℕ, n = k ^ 3` (`0` and `1` count as cubes).
* `CubePlusPrime n`: `∃ c p : ℕ, Nat.Prime p ∧ n = c ^ 3 + p` with
  `c ≥ 0` automatic in `ℕ`.
* `main`: the set of numbers having neither form is finite.
-/

namespace OMA.S_oeis_a045911

/-- `n` is a (nonnegative) cube. -/
def IsCube (n : ℕ) : Prop := ∃ k : ℕ, n = k ^ 3

/-- `n` is a nonnegative cube plus a prime. -/
def CubePlusPrime (n : ℕ) : Prop :=
  ∃ c p : ℕ, Nat.Prime p ∧ n = c ^ 3 + p

/-- The finiteness conjecture suggested in A045911. -/
theorem main : {n : ℕ | ¬ IsCube n ∧ ¬ CubePlusPrime n}.Finite := by
  sorry

end OMA.S_oeis_a045911
