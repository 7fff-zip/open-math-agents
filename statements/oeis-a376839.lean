import Mathlib

/-!
# OEIS A376839: Smallest new prime after primorial-kernel terms, else multiple of least non-divisor prime

Source: https://oeis.org/A376839
Credit: Sudharsan Rajendiran

A376839 (offset 1): `a(1) = 1`. For `n > 1`, if the squarefree kernel A007947(a(n-1)) is a primorial
(A002110), `a(n)` is the smallest prime not already a term. Otherwise `a(n)` is the least novel
multiple of the smallest non-divisor prime of `a(n-1)` (a prime `p < gpf(a(n-1))` not dividing
`a(n-1)`). The entry conjectures that the sequence is a permutation of the positive integers with the
primes in order. We state both parts: `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`, and whenever `a(i)`
and `a(j)` are primes with `a(i) < a(j)` then `i < j`.

Conventions: for `x ≥ 1` the kernel of `x` is a primorial iff every prime below a prime factor of
`x` also divides `x` (this includes `x = 1`). Otherwise the least prime not dividing `x` is below the
greatest prime factor of `x`, so it is the smallest non-divisor prime. Novel means not among the
earlier terms; multiples are positive. `tab N` is the list of the first `N` terms. The definition
reproduces all listed data of A376839 (checked numerically).
-/

namespace OMA.S_oeis_a376839

/-- The squarefree kernel of `x` is a primorial: all primes below a prime factor of `x` divide `x`. -/
def KernelPrimorial (x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x → ∀ q : ℕ, q.Prime → q < p → q ∣ x

open Classical in
/-- The next term after the list `l` of terms so far. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length = 0 then 1
  else
    let x := l.getD (l.length - 1) 0
    if KernelPrimorial x then sInf {q : ℕ | q.Prime ∧ q ∉ l}
    else
      let p := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x}
      sInf {m : ℕ | 1 ≤ m ∧ p ∣ m ∧ m ∉ l}

/-- The list of the first `N` terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [next (tab N)]

/-- A376839(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j := by
  sorry

end OMA.S_oeis_a376839
