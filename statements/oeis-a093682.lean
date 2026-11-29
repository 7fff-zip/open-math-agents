import Mathlib

/-!
# OEIS A093682: nonarithmetic-3-progression sequences with simple closed forms

Source: https://oeis.org/A093682
Credit: Sudharsan Rajendiran

Row m ≥ 0 of the array is the sequence T(m,1) = 1, T(m,2) = 1 + (1 + [m odd]) 3^floor(m/2), and for
n ≥ 3, T(m,n) is the least k such that no three of T(m,1), ..., T(m,n-1), k form an arithmetic
progression. The entry conjectures (checked up to m = 13, n = 1000) that
T(m,n) = (Sum_{k=1..n-1} (3^v(k) + 1)/2) + f(n), where v(k) = A007814(k) is the 2-adic valuation of
k and f is a P-periodic function with P ≤ 2^floor((m+3)/2). We state this for every m.

Conventions: as usual for such (Stanley) sequences the new term is taken larger than the previous
one (this reproduces the data); since the earlier terms are already free of 3-term progressions,
it suffices that k is not the top of a progression x, y, k with x, y earlier terms, i.e.
x + k ≠ 2 y. The row is built as a list; f is a function ℕ → ℤ with f (n + P) = f n for all n.
-/

namespace OMA.S_oeis_a093682

/-- The second term of row m: 1 + (1 + [m odd]) 3^floor(m/2). -/
def second (m : ℕ) : ℕ := 1 + (1 + m % 2) * 3 ^ (m / 2)

/-- The least k beyond the last term of l with no x, y in l satisfying x + k = 2 y. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k | l.getLastD 0 < k ∧ ∀ x ∈ l, ∀ y ∈ l, x + k ≠ 2 * y}

/-- The first j + 2 terms of row m. -/
noncomputable def tab (m : ℕ) : ℕ → List ℕ
  | 0 => [1, second m]
  | j + 1 => tab m j ++ [next (tab m j)]

/-- T(m,n) for n ≥ 1 (1-based within the row). -/
noncomputable def T (m n : ℕ) : ℕ := (tab m (n - 1)).getD (n - 1) 0

/-- The main part Sum_{k=1..n-1} (3^v(k) + 1)/2, with v the 2-adic valuation. -/
def S (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 (n - 1), (3 ^ padicValNat 2 k + 1) / 2

theorem main : ∀ m : ℕ, ∃ P : ℕ, 1 ≤ P ∧ P ≤ 2 ^ ((m + 3) / 2) ∧
    ∃ f : ℕ → ℤ, (∀ n, f (n + P) = f n) ∧ ∀ n : ℕ, 1 ≤ n → (T m n : ℤ) = (S n : ℤ) + f n := by
  sorry

end OMA.S_oeis_a093682
