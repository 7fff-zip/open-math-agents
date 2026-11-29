import Mathlib

/-!
# Signs of polynomials in e and π

Source: https://math.stackexchange.com/questions/5133875
Credit: @jarrettbranch

The question tries to prove, *for all (or at least all but finitely many) n*, that
`sign[Σ_{j=0}^{n+1} (-1)^j C(n+1, 2j) (2π)^{2j}]
  = sign[-(e-1)^{n+1} n! + Σ_{k=0}^{n} (e-1)^{n-k} Σ_{j=0}^{k} (-1)^j C(k,j) (k+1-j)^n]`.

Conventions:
* Both sides are real numbers; `sign` is `SignType.sign`; `e = Real.exp 1`.
* `main` states the weaker form: the signs agree for all but finitely many `n`.
-/

namespace OMA.S_mse_5133875

/-- The polynomial in `π`. -/
noncomputable def P (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 2), (-1) ^ j * ((n + 1).choose (2 * j) : ℝ) * (2 * Real.pi) ^ (2 * j)

/-- The polynomial in `e`. -/
noncomputable def Q (n : ℕ) : ℝ :=
  -(Real.exp 1 - 1) ^ (n + 1) * n.factorial + ∑ k ∈ Finset.range (n + 1),
    (Real.exp 1 - 1) ^ (n - k) * ∑ j ∈ Finset.range (k + 1),
      (-1) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n

/-- The signs agree for all but finitely many `n`. -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SignType.sign (P n) = SignType.sign (Q n) := by
  sorry

end OMA.S_mse_5133875
