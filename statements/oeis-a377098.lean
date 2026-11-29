import Mathlib

/-!
# OEIS A377098: a(n) = Sum_{k=0..n-1} [x^k] A(x)^(k*(n-k))

Source: https://oeis.org/A377098
Credit: Sudharsan Rajendiran

`A(x) = Sum_{n≥0} a(n) x^n` with `a(0) = 1` and `a(n) = Sum_{k=0..n-1} [x^k] A(x)^(k*(n-k))` for
`n ≥ 1`. Vaclav Kotesovec (Nov 2024) gives `a(n) ~ c * n! * n^alpha / LambertW(1)^n` with
`alpha = 0.68670155428...` and `c = 0.09981115968806...`, and conjectures
`alpha = 2*LambertW(1) - 3 + 4/(1 + LambertW(1))`. We state the asymptotic with this conjectured
`alpha`, for some constant `c` with `0.0998111596 ≤ c < 0.0998111597` (the digits given).

Conventions: since `[x^k] A(x)^m` only involves `a(0), ..., a(k)`, the terms are computed by a list
table: `tab N = [a(0), ..., a(N)]`, and the next term uses the polynomial `Sum_i a(i) x^i` of the terms
so far. `LambertW(1)` is the omega constant: any real `W` with `W * exp W = 1` (it is unique).
-/

namespace OMA.S_oeis_a377098

/-- The polynomial `Sum_i l[i] x^i`. -/
noncomputable def poly (l : List ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range l.length, Polynomial.C (l.getD i 0) * Polynomial.X ^ i

/-- The next term `a(n)` from `l = [a(0), ..., a(n-1)]`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  ∑ k ∈ Finset.range l.length, ((poly l) ^ (k * (l.length - k))).coeff k

/-- `tab N = [a(0), ..., a(N)]`. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1]
  | N + 1 => tab N ++ [next (tab N)]

/-- A377098(n). -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD n 0

theorem main :
    ∀ W : ℝ, W * Real.exp W = 1 →
      ∃ c : ℝ, 0.0998111596 ≤ c ∧ c < 0.0998111597 ∧
        Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
          (fun n : ℕ => c * (n.factorial : ℝ) *
            (n : ℝ) ^ (2 * W - 3 + 4 / (1 + W)) / W ^ n) := by
  sorry

end OMA.S_oeis_a377098
