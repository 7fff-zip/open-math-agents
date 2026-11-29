import Mathlib

/-!
# OEIS A361629: Least novel multiple of the greatest least-shared prime of the last two terms

Source: https://oeis.org/A361629
Credit: Sudharsan Rajendiran

A361629 (offset 1): `a(n) = n` for `n ≤ 2`. Thereafter let `p` be the greatest prime which divides
the least number of terms in `U = {a(n-2), a(n-1)}`; then `a(n)` is the smallest multiple of `p`
that is not yet in the sequence. The entry conjectures that the sequence is a permutation of the
positive integers with the primes in order. We state both parts: `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`,
and whenever `a(i)` and `a(j)` are primes with `a(i) < a(j)` then `i < j`.

Conventions: for each prime `p` dividing `a(n-2) * a(n-1)`, `cnt p ∈ {1, 2}` is the number of the
two terms divisible by `p`; `S` is the least such count and `p` is the greatest prime with count `S`.
`tab N` is the list of the first `N` terms. The definition reproduces all listed data of A361629
(checked numerically).
-/

namespace OMA.S_oeis_a361629

/-- The number of the terms `x, y` divisible by `p`. -/
def cnt (x y p : ℕ) : ℕ := (if p ∣ x then 1 else 0) + (if p ∣ y then 1 else 0)

/-- The greatest prime dividing the least number of the terms `x, y`. -/
def bestPrime (x y : ℕ) : ℕ :=
  let P := (x * y).primeFactors
  let S := if ∃ p ∈ P, cnt x y p = 1 then 1 else 2
  (P.filter (fun p => cnt x y p = S)).sup id

/-- The next term after the list `l` of terms so far. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length < 2 then l.length + 1
  else sInf {m : ℕ | 1 ≤ m ∧
    bestPrime (l.getD (l.length - 2) 0) (l.getD (l.length - 1) 0) ∣ m ∧ m ∉ l}

/-- The list of the first `N` terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [next (tab N)]

/-- A361629(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j := by
  sorry

end OMA.S_oeis_a361629
