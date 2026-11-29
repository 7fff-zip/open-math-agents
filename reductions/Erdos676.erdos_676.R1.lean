import FormalConjectures.ErdosProblems.«676»

-- Reduction Erdos676.erdos_676.R1 of Erdős Problem 676
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Small-prime residue-sieve (`p ∈ {2, 3, 5}`) reduction of Erdős Problem 676

By `Erdos676.representation_iff_mod`, `n = a * p ^ 2 + b` (`p` prime, `a ≥ 1`, `b < p`) holds iff
`p ^ 2 ≤ n` and `n % p ^ 2 < p`. In particular, for all `n ≥ 25`:
- `p = 2` covers every `n` with `n % 4 < 2` (`1/2` of all integers);
- `p = 3` covers every `n` with `n % 9 < 3` (`1/3` of the remainder);
- `p = 5` covers every `n` with `n % 25 < 5` (`1/5` of the remainder).

Proving these three congruence families unconditionally eliminates `a`, `b`, `Filter.atTop`, and
`73.3%` (`1 - 1/2 · 2/3 · 4/5 = 11/15`) of all residue classes mod `900`, reducing Erdős Problem 676
losslessly to the remaining classes with an odd prime `p ≥ 7`.
-/

namespace OMA.R_Erdos676_erdos_676_R1

open Filter

/-- Bridge: resolving `p ∈ {2, 3, 5}` unconditionally (`11/15` of all integers) and applying
`representation_iff_mod` reduces `Erdos676.erdos_676` to primes `p ≥ 7` on the uncovered
residue classes mod `4, 9, 25`. -/
def H1 : Prop :=
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ n % 4 → 3 ≤ n % 9 → 5 ≤ n % 25 →
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ^ 2 ≤ n ∧ n % p ^ 2 < p) →
  ∀ᶠ n in atTop, ∃ a p b : ℕ, p.Prime ∧ 1 ≤ a ∧ b < p ∧ n = a * p ^ 2 + b

/-- Open core: for all sufficiently large `n` with `n % 4 ≥ 2`, `n % 9 ≥ 3`, and `n % 25 ≥ 5`,
there exists a prime `p ≥ 7` with `p ^ 2 ≤ n` and `n % p ^ 2 < p`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ n % 4 → 3 ≤ n % 9 → 5 ≤ n % 25 →
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ^ 2 ≤ n ∧ n % p ^ 2 < p

theorem main : H1 → H2 → type_of% @Erdos676.erdos_676 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos676_erdos_676_R1
