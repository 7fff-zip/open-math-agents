import Mathlib

/-!
# OEIS A261280: n successive partitions starting from {1,...,n}

Source: https://oeis.org/A261280
Credit: Sudharsan Rajendiran

A261280(n) is the number of ways to start with the set {1,2,...,n} and then repeat n times:
partition each set into subsets. Vaclav Kotesovec conjectured (Aug 14 2015)
`a(n) ~ c * n^(2n - 5/6) / (2^(n-1) * exp(n))` with `c = 7.7889...`.

Formalization conventions: the process is a chain of set partitions `P_1 ≥ P_2 ≥ ... ≥ P_n` of
`Fin n` (`P_1` partitions the single block {1..n}, each later one refines the previous), i.e. an
antitone map `Fin n → Finpartition univ`, where `≤` on `Finpartition` means finer. The truncated
constant `c = 7.7889...` is read as `7.7889 ≤ c < 7.789`.
-/

namespace OMA.S_oeis_a261280

/-- A261280(n): the number of chains `P_1 ≥ ... ≥ P_n` of set partitions of an `n`-set. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {f : Fin n → Finpartition (Finset.univ : Finset (Fin n)) // Antitone f}

theorem main :
    ∃ c : ℝ, 7.7889 ≤ c ∧ c < 7.789 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ (2 * (n : ℝ) - 5 / 6) / (2 ^ (n - 1) * Real.exp n)) := by
  sorry

end OMA.S_oeis_a261280
