import Mathlib

/-!
# OEIS A316918, the minimum possible first term of an infinite decimal-prefix sequence

Eric Angelini and Jean-Marc Falcoz conjectured on 16 July 2018 that no infinite
sequence of distinct positive integers with the decimal partial-sum prefix property
can start below 61. Source: https://oeis.org/A316918.

Index zero below denotes the first term. At index n the prefix test uses the
inclusive partial sum through n. The OEIS entry asks for the lexicographically
first *infinite* such sequence and illustrates its lower-bound conjecture by a
locally greedy branch from 60 that terminates. The conjectured lower bound
quantifies over all infinite extensions, so a branch need not be locally greedy.
-/

namespace OMA.S_oeis_a316918

/-- Ordinary base-ten digits written most significant first. -/
def dec (v : ℕ) : List ℕ := (Nat.digits 10 v).reverse

/-- Distinct positive terms, each a decimal prefix of the inclusive sum. -/
def admissible (f : ℕ → ℕ) : Prop :=
  (∀ n, 0 < f n) ∧ Function.Injective f ∧
    ∀ n, dec (f n) <+: dec (∑ i ∈ Finset.range (n+1), f i)

theorem main : ∀ f : ℕ → ℕ, admissible f → 61 ≤ f 0 := by
  sorry

end OMA.S_oeis_a316918
