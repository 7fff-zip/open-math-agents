import Mathlib

/-!
# A380274: Sum of cubes of the coefficients of the q-factorials

Source: https://oeis.org/A380274

Credit: @max-otc

a(n) is the sum of the cubes of the coefficients of the q-factorial [n]_q! = prod_{i=1}^{n} (1+q+...+q^{i-1}), i.e. the sum of cubes of the Mahonian numbers A008302(n,k). Offset 0, so a(0) = 1.
The statement is the conjunction of the asymptotic a(n) ~ 6*sqrt(3)*n!^3/(Pi*n^3) and the expansion
a(n) = 6*sqrt(3)/Pi * n!^3/n^3 * (1 - 93/(50n) + 657703/(122500 n^2) - 18214629/(1225000 n^3) + o(n^-3)).
Conventions: the coefficient lists are computed by iterated multiplication by (1+q+...+q^(i-1)); the o(n^-3) term is stated for the ratio to the main factor.
-/

namespace OMA.S_oeis_a380274

open Filter Asymptotics

/-- Multiply a coefficient list by 1 + q + ... + q^(i-1). -/
def step (l : List ℕ) (i : ℕ) : List ℕ :=
  (List.range (l.length + i - 1)).map fun k =>
    ∑ j ∈ Finset.range i, if j ≤ k then l.getD (k - j) 0 else 0

/-- Coefficient list of the q-factorial [n]_q!. -/
def qlist (n : ℕ) : List ℕ :=
  Nat.rec [1] (fun m l => step l (m + 1)) n

/-- Sum of cubes of the coefficients of the q-factorial. -/
def a (n : ℕ) : ℕ :=
  ((qlist n).map fun c => c ^ 3).sum

theorem main :
    ((fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n : ℕ => 6 * Real.sqrt 3 * ((n.factorial : ℝ) ^ 3) / (Real.pi * (n : ℝ) ^ 3))) ∧
    ((fun n : ℕ =>
        (a n : ℝ) / (6 * Real.sqrt 3 / Real.pi * ((n.factorial : ℝ) ^ 3) / (n : ℝ) ^ 3)
          - (1 - 93 / (50 * (n : ℝ)) + 657703 / (122500 * (n : ℝ) ^ 2)
              - 18214629 / (1225000 * (n : ℝ) ^ 3)))
      =o[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3)) := by
  sorry

end OMA.S_oeis_a380274
