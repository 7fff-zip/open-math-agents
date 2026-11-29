import Mathlib

/-!
# OEIS A364246: least novel multiple of a primorial-driven prime product

Source: https://oeis.org/A364246
Credit: Sudharsan Rajendiran

A364246 (offset 1): `a(1) = 1`. Thereafter, `a(n)` is the least novel multiple of either
`prime(k+1)` if `rad(a(n-1)) = A002110(k)` (a primorial), or of the product of all primes
`q < gpf(a(n-1))` with `q ∤ a(n-1)` otherwise. In other words, if the squarefree kernel of `a(n-1)`
is a primorial then `a(n)` is the least novel multiple of the smallest prime not dividing `a(n-1)`.
The entry records the conjecture that the sequence is a permutation of the positive integers,
with primes in natural order. We state both parts as a conjunction: every positive integer occurs,
no value occurs twice, and if primes `p < q` occur as `a(i) = p`, `a(j) = q` then `i < j`.

Conventions: `gpf(x)` is `(Nat.primeFactors x).sup id` (`0` for `x = 1`); `rad(x)` is a primorial
exactly when every prime below `gpf(x)` divides `x` (this includes `rad(1) = 1 = A002110(0)`,
giving `a(2) = 2`). Least novel multiple of `k`: the least positive multiple of `k` not among the
earlier terms. The first `N + 1` terms are the list `tab N`; `a n = (tab n).getD (n - 1) 0`.
-/

namespace OMA.S_oeis_a364246

/-- The greatest prime factor of `x` (`0` if `x ≤ 1`). -/
def gpf (x : ℕ) : ℕ := (Nat.primeFactors x).sup id

/-- The number whose least novel multiple is the next term after `x`. -/
noncomputable def kOf (x : ℕ) : ℕ :=
  if ∀ q ∈ Finset.range (gpf x), q.Prime → q ∣ x then sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x}
  else ((Finset.range (gpf x)).filter fun q => q.Prime ∧ ¬ q ∣ x).prod id

/-- The next term after the list `L` of earlier terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ kOf (L.getD (L.length - 1) 0) ∣ m}

/-- The first `N + 1` terms of the sequence. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1]
  | N + 1 => tab N ++ [next (tab N)]

/-- A364246(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main :
    ((∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j) := by
  sorry

end OMA.S_oeis_a364246
