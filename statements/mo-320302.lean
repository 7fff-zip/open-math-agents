import Mathlib

/-!
# Similar reduced integral matrices

Source: https://mathoverflow.net/questions/320302
Credit: @xor2k

The text below was taken from the catalogue copy of the question (the cached page was not
available); the answers on the page were not available, so no disclosure about them can be
made.

The question (GreginGre, MathOverflow 320302, 7 January 2019) reads:
  Let d >= 1 be an integer. [...]
  For all a,b,c in Z such that ac-b^2=d, set [a,b,c]_d = (b, -c; a, -b) in M_2(Z).
  (Note that the relation ac-b^2=d forces a != 0 and c != 0.)
  Let's say that [a,b,c]_d is reduced if 0<a<=c, -a/2<b<=a/2, and b>=0 whenever a=c.
  [...]
  Question. Without using the theory of binary forms, is it possible to prove that, if
  [a,b,c]_d and [a',b,'c']_d are reduced and similar over Z (that is, conjugate by an
  element of GL_2(Z)), then a=a',b=b',c=c'.
(The second matrix is printed [a',b,'c']_d in the post, an evident typo for [a',b',c']_d.)

What is stated: the claim itself (the poser explains why it should be true). The restriction
'without using the theory of binary forms' is a condition on the method of proof and cannot be
formalized; it is not part of the statement.

Reading choices:
* d is any integer with d >= 1 (no squarefreeness or congruence condition, as the poser says
  he is not assuming anything about d).
* [a,b,c]_d is the integer matrix with rows (b, -c) and (a, -b); a, b, c, a', b', c' are
  integers with a c - b^2 = d and a' c' - b'^2 = d.
* Reduced: 0 < a, a <= c, -a/2 < b <= a/2 (written -a < 2 b and 2 b <= a, which is the same
  over the rationals), and (a = c implies 0 <= b).
* Similar over Z: there is P in GL_2(Z) (an invertible 2 x 2 integer matrix, units of the
  matrix ring, so det P = 1 or -1) with P [a,b,c]_d P^(-1) = [a',b',c']_d.

Numeric check: for all d < 40, all reduced triples and all P with entries in [-6, 6] and
det P = 1 or -1: 342 conjugate reduced pairs, all with (a, b, c) = (a', b', c').
-/

namespace OMA.S_mo_320302

/-- The matrix `[a,b,c]_d` with rows `(b, -c)` and `(a, -b)`. -/
def mat (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![b, -c; a, -b]

/-- `[a,b,c]_d` is reduced: `0 < a ≤ c`, `-a/2 < b ≤ a/2`, and `b ≥ 0` whenever `a = c`. -/
def Reduced (a b c : ℤ) : Prop :=
  0 < a ∧ a ≤ c ∧ -a < 2 * b ∧ 2 * b ≤ a ∧ (a = c → 0 ≤ b)

/-- Two reduced matrices `[a,b,c]_d`, `[a',b',c']_d` that are conjugate by an element of
`GL_2(ℤ)` are equal. -/
theorem main : ∀ (d : ℤ), 1 ≤ d → ∀ (a b c a' b' c' : ℤ),
    a * c - b ^ 2 = d → a' * c' - b' ^ 2 = d →
    Reduced a b c → Reduced a' b' c' →
    (∃ P : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      (P : Matrix (Fin 2) (Fin 2) ℤ) * mat a b c * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
        = mat a' b' c') →
    a = a' ∧ b = b' ∧ c = c' := by
  sorry

end OMA.S_mo_320302
