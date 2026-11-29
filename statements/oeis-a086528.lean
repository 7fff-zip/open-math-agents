import Mathlib

/-!
# OEIS A086528: Smallest prime which occurs exactly n times in A086527

Source: https://oeis.org/A086528
Credit: Sudharsan Rajendiran

A055265 is the sequence with `a(1) = 1` and, for `n ≥ 2`, `a(n)` the smallest positive integer not
already in the sequence such that `a(n-1) + a(n)` is prime. A086527(n) = A055265(n) + A055265(n+1)
(offset 1) lists the primes arising this way, and A086528(n) (offset 0) is the smallest prime that
occurs exactly `n` times in A086527. The entry conjectures that A086528 is infinite, i.e. that for
every `n ≥ 0` some prime occurs exactly `n` times in A086527; this is what we state.

Conventions: `terms k` is the list of the first `k + 1` terms of A055265, newest first; the next
term is an `sInf` (it exists by Dirichlet, as noted in A055265). Occurring exactly `n` times means
the index set `{i ≥ 1 | A086527(i) = p}` is finite with exactly `n` elements.
-/

namespace OMA.S_oeis_a086528

/-- The next term of A055265 after the list `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (l.headD 0 + m).Prime}

/-- The first `k + 1` terms of A055265, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A055265(n), offset 1. -/
noncomputable def A055265 (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- A086527(n) = A055265(n) + A055265(n+1), offset 1. -/
noncomputable def A086527 (n : ℕ) : ℕ := A055265 n + A055265 (n + 1)

theorem main :
    ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ {i : ℕ | 1 ≤ i ∧ A086527 i = p}.Finite ∧
      {i : ℕ | 1 ≤ i ∧ A086527 i = p}.ncard = n := by
  sorry

end OMA.S_oeis_a086528
