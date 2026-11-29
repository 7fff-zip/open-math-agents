import Mathlib

/-!
# OEIS A113875: Slowest growing sequence of primes with the prime-pairwise-average property

Source: https://oeis.org/A113875
Credit: Sudharsan Rajendiran

A113875 is the slowest growing sequence of primes such that `(a(i) + a(j))/2` is prime for all
`i < j`: `a(1) = 3` and each next term is the least prime larger than the previous term whose
average with every earlier term is a prime (3, 7, 19, 139, 859, ...). The entry notes that,
assuming the prime k-tuples conjecture, Granville shows (section 2.4 of his paper) that this
sequence is infinite, i.e. the greedy construction never gets stuck. We state this conditional
claim: the hypothesis implies that at every stage the set of admissible next terms is nonempty.

Conventions: the prime k-tuples conjecture is taken in its general linear-forms (Dickson) version:
for integer linear forms `a i + b i * n` with all `b i > 0` and no prime dividing the product of the
forms for every `n`, there are infinitely many `n : ℕ` at which all forms are prime (in `ℤ`).
`tab N = [a 1, ..., a (N+1)]`, built by structural recursion with `sInf` of the candidate set.
-/

namespace OMA.S_oeis_a113875

/-- The prime k-tuples conjecture, in Dickson's linear-forms version. -/
def PrimeTuples : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℤ) (b : Fin m → ℕ), (∀ i, 0 < b i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ∣ ∏ i, (a i + (b i : ℤ) * (n : ℤ))) →
      Set.Infinite {n : ℕ | ∀ i, Prime (a i + (b i : ℤ) * (n : ℤ))}

/-- Admissible next terms after the list `t`: primes larger than the last term of `t` whose
average with every term of `t` is a prime. -/
def cand (t : List ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ t.getLast?.getD 0 < p ∧ ∀ x ∈ t, 2 ∣ x + p ∧ ((x + p) / 2).Prime}

/-- `tab N = [a 1, ..., a (N+1)]` for A113875. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [3]
  | N + 1 =>
    let t := tab N
    t ++ [sInf (cand t)]

theorem main : PrimeTuples → ∀ N : ℕ, (cand (tab N)).Nonempty := by
  sorry

end OMA.S_oeis_a113875
