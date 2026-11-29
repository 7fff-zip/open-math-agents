import Mathlib

/-!
# OEIS A203509: row sums of the triangle of generalized binomial coefficients C^(4)(n,m)

Source: https://oeis.org/A203509
Credit: Sudharsan Rajendiran

Define polynomials `Q_0(x) = 1` and, for `m ≥ 1`, `Q_m(n) = Sum_{i=1..n} i^4 Q_(m-1)(i)`.
Let `n!^(4) = A202369(n+1)` be the lcm of the denominators of the coefficients of `Q_n`, and
`C^(4)(n,m) = n!^(4) / (m!^(4) (n-m)!^(4))` (triangle A178473). A203509(n) is the n-th row sum
`Sum_{m=0..n} C^(4)(n,m)`. The entry (Vladimir Shevelev) conjectures: if a prime `p ≡ 1 (mod 4)`
then `a((p-1)/4) ≡ 2 (mod p)`; if a prime `p ≡ 3 (mod 4)` then `a((p-1)/2) ≡ 2 (mod p)`.

Conventions: the polynomials are not constructed explicitly; the theorem quantifies over any family
`Q : ℕ → ℚ[X]` with `Q 0 = 1` and `Q (m+1)` evaluating at every natural `n` to
`Sum_{i=1..n} i^4 Q_m(i)`. Such a family exists (iterated Faulhaber sums) and is unique, since a
polynomial over `ℚ` is determined by its values at all naturals. The coefficients `C` are computed in
`ℚ` (they are integers in the data), and the congruence is stated as `a - 2 = p * z` for some
integer `z`.
-/

namespace OMA.S_oeis_a203509

/-- `Q` is the family of polynomials `Q^(s)_m`: `Q_0 = 1` and
`Q_(m+1)(n) = Sum_{i=1..n} i^s Q_m(i)` for every natural `n`. -/
def IsQ (s : ℕ) (Q : ℕ → Polynomial ℚ) : Prop :=
  Q 0 = 1 ∧ ∀ m n : ℕ, (Q (m + 1)).eval (n : ℚ) =
    ∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ s * (Q m).eval (i : ℚ)

/-- The generalized factorial `n!^(s)`: the lcm of the denominators of the coefficients of `Q n`. -/
def gfact (Q : ℕ → Polynomial ℚ) (n : ℕ) : ℕ :=
  (Finset.range ((Q n).natDegree + 1)).lcm fun j => ((Q n).coeff j).den

/-- The generalized binomial coefficient `C(n,m) = n! / (m! (n-m)!)` built from `gfact`. -/
def C (Q : ℕ → Polynomial ℚ) (n m : ℕ) : ℚ :=
  (gfact Q n : ℚ) / ((gfact Q m : ℚ) * (gfact Q (n - m) : ℚ))

/-- The row sum `Sum_{m=0..n} C(n,m)`; for `s = 4` this is A203509(n). -/
def rowSum (Q : ℕ → Polynomial ℚ) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), C Q n m

theorem main : ∀ (Q : ℕ → Polynomial ℚ), IsQ 4 Q → ∀ p : ℕ, p.Prime →
    (p % 4 = 1 → ∃ z : ℤ, rowSum Q ((p - 1) / 4) - 2 = (p : ℚ) * z) ∧
    (p % 4 = 3 → ∃ z : ℤ, rowSum Q ((p - 1) / 2) - 2 = (p : ℚ) * z) := by
  sorry

end OMA.S_oeis_a203509
