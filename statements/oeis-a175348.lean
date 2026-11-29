import Mathlib

/-!
# OEIS A175348: last digit of p^p, p the n-th prime

Source: https://oeis.org/A175348
Credit: Sudharsan Rajendiran

A175348(n) (offset 1) is the last decimal digit of `p^p` where `p = prime(n)`. Euler and Sadek ask
whether `N = 0.47531...` (the terms read as a decimal expansion) is rational. Robert Israel
(Jan 26 2017) notes that Dickson's conjecture implies that each finite sequence with values in
`{1, 3, 7, 9}` occurs as a substring (block of consecutive terms), and in particular that `N` is
irrational. We state this implication: Dickson's conjecture implies both conclusions.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)`; `a n = prime(n)^prime(n) % 10`;
`N = Σ_{n >= 1} a(n) / 10^n`. Dickson's conjecture: for any finitely many linear forms
`a_i * n + b_i` with integers `a_i >= 1`, `b_i`, if no prime `p` divides the product of the forms
for every integer `n`, then there are infinitely many natural numbers `n` at which all forms are
(positive) primes. A word `w` occurs as a block if `a(i + 1 + j) = w_j` for all `j < |w|`, for
some `i`.
-/

namespace OMA.S_oeis_a175348

/-- The `n`-th prime, `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A175348(n): the last digit of `prime(n)^prime(n)`. -/
noncomputable def a (n : ℕ) : ℕ := prime n ^ prime n % 10

/-- The constant `N = 0.a(1)a(2)a(3)...`. -/
noncomputable def N : ℝ := ∑' n : ℕ, (a (n + 1) : ℝ) / 10 ^ (n + 1)

/-- Dickson's conjecture on simultaneous prime values of linear forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, 0 < c i * n + b i ∧ (c i * n + b i).natAbs.Prime}

theorem main :
    Dickson →
      (∀ w : List ℕ, (∀ x ∈ w, x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9) →
        ∃ i : ℕ, ∀ j : ℕ, (hj : j < w.length) → a (i + 1 + j) = w.get ⟨j, hj⟩) ∧
      Irrational N := by
  sorry

end OMA.S_oeis_a175348
