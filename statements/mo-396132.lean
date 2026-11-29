import Mathlib

/-!
# Laurent polynomials of the form p(x) p(1/x)

Source: https://mathoverflow.net/questions/396132
Credit: @xor2k

The question (Adam, MathOverflow 396132, 25 June 2021) reads:
  Let R be a commutative, associative ring with 1 and let tau: R[x^{+-1}] -> R[x^{+-1}] be the
  R-algebra involution tau(x)=x^{-1}. Then it is natural to ask which elements of the invariant
  subalgebra R[x^{+-1}]^tau are of the form p tau(p) for some p in R[x^{+-1}].
  This problem reduces to a question whether each
    a_n(x^n+x^{-n})+ ... + a_1(x+x^{-1})+a_0 in R[x^{+-1}]^tau
  equals p(x)p(x^{-1}), for some p(x)=sum_{i=0}^n c_ix^i, which leads to the system of equations:
    c_0^2+...+c_n^2=a_0
    c_0c_1+...+c_{n-1}c_n=a_1
    ...
    c_0c_n=a_n.
  I suspect that this problem has been studied already and I am hoping to be pointed in the
  right direction.
  I expect that this system have a solution for algebraically closed fields R (at least when
  characteristic != 2), but don't know the proof.
  However, the most interesting case for me is R=Z. [...]

What is stated: the expectation of the poser for algebraically closed fields, in the form the
poser marks as the safe one (characteristic different from 2): for every algebraically closed
field K with char K != 2, every n and all a_0, ..., a_n in K, the system above has a solution
c_0, ..., c_n in K. The integer case R = Z asks for a 'manageable description', which is not a
precise claim, and it is not stated.

Reading choices:
* The j-th equation (0 <= j <= n) is sum_{i=0}^{n-j} c_i c_{i+j} = a_j; for j = 0 it is
  c_0^2 + ... + c_n^2 = a_0 and for j = n it is c_0 c_n = a_n, as in the displayed system.
* a and c are functions on the natural numbers; only the values at 0, ..., n matter (the sums
  only use indices up to n), so this is the same as finite families a_0..a_n and c_0..c_n.
* n ranges over all natural numbers (n = 0 is the single equation c_0^2 = a_0); there is no
  condition such as a_n != 0.
* char K != 2 is written ringChar K != 2.
* K ranges over all fields in the universe Type (with an instance IsAlgClosed K).

Numeric check: 120 random instances over the complex numbers with n <= 5 (Gaussian integer
a_j), solved by factoring the palindromic polynomial with coefficients a_n, ..., a_1, a_0,
a_1, ..., a_n: largest residual 1e-13.

Disclosure: the source page has no answers.
-/

namespace OMA.S_mo_396132

/-- The system of the question: for every `j ≤ n`, `∑_{i=0}^{n-j} c_i c_{i+j} = a_j`. -/
def SolvesSystem {K : Type*} [Field K] (n : ℕ) (a c : ℕ → K) : Prop :=
  ∀ j, j ≤ n → ∑ i ∈ Finset.range (n + 1 - j), c i * c (i + j) = a j

/-- Over an algebraically closed field of characteristic different from 2 the system always
has a solution. -/
theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K], ringChar K ≠ 2 →
    ∀ (n : ℕ) (a : ℕ → K), ∃ c : ℕ → K, SolvesSystem n a c := by
  sorry

end OMA.S_mo_396132
