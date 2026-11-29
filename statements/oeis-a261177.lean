import Mathlib

/-!
# OEIS A261177: maximum Delacorte-type sum over n X n matrices filled with 1..n^2

Source: https://oeis.org/A261177
Credit: @max-otc

The claim: a(n) is the maximum, over all fillings of an n X n matrix with 1..n^2, of
(1/2) * sum of gcd(b(i,j), b(k,l)) * ((i-k)^2 + (j-l)^2). The listed values a(1..13) are
claimed to be exact maxima (conjectured beyond a(5)), and a(14..20) are claimed to satisfy the
stated lower bounds. Offset 1. The ordered sum counts each pair twice, so it is even and the
division by 2 in ℕ is exact.
-/

namespace OMA.S_oeis_a261177

/-- The value of the sum for a filling `b` of the n X n grid. -/
def val (n : ℕ) (b : Fin n × Fin n → ℕ) : ℕ :=
  (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
    Nat.gcd (b p) (b q) *
      ((((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) ^ 2 + (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ)) ^ 2).toNat) / 2

/-- Maximum of `val` over all fillings with 1..n^2 (given by permutations of the cells). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n × Fin n))).sup
    (fun σ => val n (fun p => ((finProdFinEquiv (σ p)) : ℕ) + 1))

theorem main :
    a 1 = 0 ∧ a 2 = 10 ∧ a 3 = 180 ∧ a 4 = 1392 ∧ a 5 = 6149 ∧ a 6 = 21350 ∧
    a 7 = 57192 ∧ a 8 = 137617 ∧ a 9 = 298864 ∧ a 10 = 593378 ∧ a 11 = 1101739 ∧
    a 12 = 1936342 ∧ a 13 = 3216080 ∧
    5189492 ≤ a 14 ∧ 8110781 ≤ a 15 ∧ 12239616 ≤ a 16 ∧ 18073562 ≤ a 17 ∧
    26055061 ≤ a 18 ∧ 36769303 ≤ a 19 ∧ 51095165 ≤ a 20 := by
  sorry

end OMA.S_oeis_a261177
