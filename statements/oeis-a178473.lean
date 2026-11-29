import Mathlib

/-!
# OEIS A178473: triangle of generalized binomial coefficients C^(4)(n,m)

Source: https://oeis.org/A178473
Credit: Sudharsan Rajendiran

Define polynomials `Q_0(x) = 1` and, for `m ≥ 1`, `Q_m(n) = Sum_{i=1..n} i^4 Q_(m-1)(i)`.
Let `n!^(4) = A202369(n+1)` be the lcm of the denominators of the coefficients of `Q_n`, and
`C^(4)(n,m) = n!^(4) / (m!^(4) (n-m)!^(4))`; A178473 is the triangle of these numbers (Vladimir
Shevelev and Peter J. C. Moses, Jan 2012). The entry conjectures:
(1) if `p` is a prime of the form `4k+1`, then row `k` contains two 1's and `k-1` multiples of `p`;
(2) if `p` is a prime of the form `4k+3`, then row `2k+1` contains two 1's and `2k` multiples of `p`;
(3) the 2-adic valuation (A007814) of `C^(4)(n,m)` equals that of `C(n,m)`.

Conventions: the polynomials are not constructed explicitly; the theorem quantifies over any family
`Q : ℕ → ℚ[X]` with `Q 0 = 1` and `Q (m+1)` evaluating at every natural `n` to
`Sum_{i=1..n} i^4 Q_m(i)`. Such a family exists (iterated Faulhaber sums) and is unique, since a
polynomial over `ℚ` is determined by its values at all naturals. The coefficients `C` are computed in
`ℚ` (they are integers in the data). Row `r` is `C(r,0), ..., C(r,r)`, whose end entries are always 1;
claims (1) and (2) are stated as: every interior entry `C(r,m)`, `0 < m < r`, equals `p * z` for some
integer `z` (an interior entry divisible by `p` is not 1, so the row has exactly two 1's). Claim (3) uses
`padicValRat 2` for `0 ≤ m ≤ n`.
-/

namespace OMA.S_oeis_a178473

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

theorem main : ∀ Q : ℕ → Polynomial ℚ, IsQ 4 Q →
    (∀ p k : ℕ, p.Prime → p = 4 * k + 1 →
      ∀ m, 0 < m → m < k → ∃ z : ℤ, C Q k m = (p : ℚ) * z) ∧
    (∀ p k : ℕ, p.Prime → p = 4 * k + 3 →
      ∀ m, 0 < m → m < 2 * k + 1 → ∃ z : ℤ, C Q (2 * k + 1) m = (p : ℚ) * z) ∧
    (∀ n m : ℕ, m ≤ n → padicValRat 2 (C Q n m) = (padicValNat 2 (n.choose m) : ℤ)) := by
  sorry

end OMA.S_oeis_a178473
