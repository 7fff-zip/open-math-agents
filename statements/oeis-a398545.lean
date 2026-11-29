import Mathlib

/-!
# OEIS A398545: least prime permitted as the n-th smallest prime of a Goldbach partition

Source: https://oeis.org/A398545
Credit: Sudharsan Rajendiran

For even `N`, sort the primes `p <= N/2` with `N - p` prime increasingly; the `n`-th one is the `n`-th
smallest Goldbach prime of `N`. A398545(n) is the least possible `q_n` over all `n`-tuples of odd primes
`q_1 < ... < q_n` such that, for each prime `r <= n`, the `q_i` do not occupy all residue classes mod `r`.
The entry states that under the Hardy-Littlewood prime k-tuple conjecture, `a(n)` is attained as an
`n`-th smallest Goldbach prime for infinitely many even `N`. We state this implication.

Conventions: offset 1. An `n`-tuple `q_1 < ... < q_n` is a `Finset` of `n` odd primes, and `q_n` is its
maximum. The `n`-th smallest Goldbach prime of `N` is `Nat.nth G (n - 1)`, where `G p` says that `p` is
prime, `p <= N/2` and `N - p` is prime. The (qualitative) prime k-tuple conjecture: for every finite set
`H` of integers that, for every prime `p`, misses some residue class mod `p`, there are infinitely many
natural numbers `m` such that `m + h` is a (positive) prime for every `h` in `H`.
-/

namespace OMA.S_oeis_a398545

/-- The qualitative Hardy-Littlewood prime k-tuple conjecture. -/
def PrimeTuplesConjecture : Prop :=
  ∀ H : Finset ℤ, (∀ p : ℕ, p.Prime → ∃ c : ℤ, ∀ h ∈ H, ¬ (p : ℤ) ∣ h - c) →
    Set.Infinite {m : ℕ | ∀ h ∈ H, 0 < (m : ℤ) + h ∧ ((m : ℤ) + h).natAbs.Prime}

/-- A set of `n` odd primes satisfying the congruence condition: for each prime `r <= n`, they miss
some residue class mod `r`. -/
def Permitted (n : ℕ) (T : Finset ℕ) : Prop :=
  T.card = n ∧ (∀ q ∈ T, q.Prime ∧ Odd q) ∧
    ∀ r : ℕ, r.Prime → r ≤ n → ∃ c < r, ∀ q ∈ T, q % r ≠ c

/-- A398545(n): the least possible largest element of a permitted `n`-set of odd primes. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | ∃ T : Finset ℕ, Permitted n T ∧ m ∈ T ∧ ∀ q ∈ T, q ≤ m}

/-- The `n`-th smallest Goldbach prime of `N` (`n >= 1`). -/
noncomputable def goldbachPrime (N n : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ p ≤ N / 2 ∧ (N - p).Prime) (n - 1)

theorem main :
    PrimeTuplesConjecture →
      ∀ n : ℕ, 1 ≤ n → Set.Infinite {N : ℕ | Even N ∧ goldbachPrime N n = a n} := by
  sorry

end OMA.S_oeis_a398545
