import Mathlib

/-!
# A054393: Number of permutations with certain forbidden subsequences.

Source: https://oeis.org/A054393
Credit: @xor2k

Conjecture (R. J. Mathar, Aug 09 2015):

    (-n+3)*a(n) + (10*n-33)*a(n-1) + 5*(-7*n+24)*a(n-2) + 2*(22*n-63)*a(n-3)
      + 2*(5*n-78)*a(n-4) + (-55*n+357)*a(n-5) + (22*n-135)*a(n-6) + 3*(-n+6)*a(n-7) = 0.

Definition (REVIEW FLAG: program used as definition). The name of the entry, number of
permutations with certain forbidden subsequences (Barcucci et al., From Motzkin to Catalan
permutations, Discr. Math. 217 (2000)), does not say which subsequences are forbidden. The
definition used here is the Mathematica program of the entry (Jean-Francois Alcover, Aug 16 2018,
after A054391): a(0) = 1 and, for n >= 1, a(n) is the upper left entry of M^n, where M is the
n x n 0/1 matrix with M[i,j] = 1 iff j < i, or i = j <= 5, or j = i + 1 (indices 1..n). With
0-based indices (as below) the diagonal condition reads i < 5. This is the production matrix
description of the family between the Motzkin and the Catalan numbers (A054391 comments: the
diagonal has N leading ones; here N = 5).

Numeric check: a(0..26) computed from this definition (python, exact integers):
1, 1, 2, 5, 14, 42, 132, 428, 1417, 4757, 16119, 54963, 188219, 646460, 2224944, 7668915,
26461005, 91371594, 315689675, 1091166442, 3772747245, 13047503222, 45131078409,
156129312025, 540181837728, 1869097588540, 6467740095295;
compared with DATA: identical for all 27 terms.

Reading: the recurrence involves a(n-7), so it is stated for n >= 7 (offset 0), in the integers.
-/

namespace OMA.S_oeis_a054393

/-- The `n × n` matrix of the Mathematica program (0-based indices): entry 1 iff `j < i`,
or `i = j < 5`, or `j = i + 1`. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := fun i j =>
  if j.val < i.val ∨ (i = j ∧ i.val < 5) ∨ j.val = i.val + 1 then 1 else 0

/-- A054393: `a 0 = 1`, and `a n` is the upper left entry of `(M n) ^ n` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => (M (n + 1) ^ (n + 1)) 0 0

/-- Mathar's recurrence, for `n ≥ 7`. -/
theorem main :
    ∀ n : ℕ, 7 ≤ n →
      (-(n : ℤ) + 3) * a n
        + (10 * (n : ℤ) - 33) * a (n - 1)
        + 5 * (-7 * (n : ℤ) + 24) * a (n - 2)
        + 2 * (22 * (n : ℤ) - 63) * a (n - 3)
        + 2 * (5 * (n : ℤ) - 78) * a (n - 4)
        + (-55 * (n : ℤ) + 357) * a (n - 5)
        + (22 * (n : ℤ) - 135) * a (n - 6)
        + 3 * (-(n : ℤ) + 6) * a (n - 7) = 0 := by
  sorry

end OMA.S_oeis_a054393
