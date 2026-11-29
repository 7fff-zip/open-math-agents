import Mathlib

/-!
# A curious q-identity

Source: https://mathoverflow.net/questions/325563
Credit: @max-otc

Claim: for n+1 ≤ m ≤ 2n-1, the matrix A_n(-m,q) with entries
q^C(i-j,2) * [i+j-m choose i-j+1]_q (0 ≤ i,j ≤ n-1) kills the vector v_{n,m}, with the
given even/odd formulas for its entries.
Conventions: q is the indeterminate of the rational function field over ℚ. The q-binomial
with integer top x and natural k is the product over l < k of (1-q^(x-l))/(1-q^(l+1)),
and is 0 for negative k. C(k,2) = k(k-1)/2 is taken over ℤ, so it is also defined for negative k.
-/

namespace OMA.S_mo_325563

/-- The field of rational functions in q over ℚ. -/
abbrev K := RatFunc ℚ

/-- The indeterminate q. -/
noncomputable def q : K := RatFunc.X

/-- The q-number [x]_q = (1 - q^x)/(1 - q) for integer x. -/
noncomputable def qn (x : ℤ) : K := (1 - q ^ x) / (1 - q)

/-- The q-binomial coefficient with integer top x and integer bottom k (zero for k < 0). -/
noncomputable def qbin (x : ℤ) (k : ℤ) : K :=
  if k < 0 then 0 else ∏ l ∈ Finset.range k.toNat, (1 - q ^ (x - (l : ℤ))) / (1 - q ^ ((l : ℤ) + 1))

/-- The matrix A_n(x,q) with entries q^C(i-j,2) * [i+j+x choose i-j+1]_q. -/
noncomputable def A (n : ℕ) (x : ℤ) : Matrix (Fin n) (Fin n) K :=
  fun i j => q ^ (((i : ℤ) - j) * ((i : ℤ) - j - 1) / 2) *
    qbin ((i : ℤ) + j + x) ((i : ℤ) - j + 1)

/-- The vector v_{n,m}, with the offset 5 for even m and 7 for odd m. -/
noncomputable def v (n m : ℕ) : Fin n → K := fun j =>
  q ^ ((((m / 2 : ℕ) : ℤ) - j) *
        (((m / 2 : ℕ) : ℤ) + (if m % 2 = 0 then 5 else 7) - 3 * j) / 2) *
    (qn (m : ℤ) / qn ((m : ℤ) - j)) * qbin ((m : ℤ) - j) (j : ℤ)

theorem main : ∀ n m : ℕ, n + 1 ≤ m → m ≤ 2 * n - 1 →
    (A n (-(m : ℤ))).mulVec (v n m) = 0 := by
  sorry

end OMA.S_mo_325563
