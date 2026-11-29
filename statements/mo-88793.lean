import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/-!
# Are there polynomials (almost) all of whose intersection numbers are divisible by some integer?

Source: https://mathoverflow.net/questions/88793 (Makhalan Duff, 18 February 2012).
Credit: @xor2k

The question, quoted from the post:

For every two integers n and m, and complex numbers a_1,...,a_n, are there polynomials
f_1(x),...,f_n(x) with coefficients in C such that the following holds:
1. f_i(0)=a_i.
2. For every complex number b, v_{(x-b)}(f_i(x)-f_j(x)) is divisible by m (in other words all of
   the intersection numbers away from 0 are divisible by m).
3. f_i != f_j for i != j.
(The a_i's needn't be different from one another)
This is clearly true if n <= 2 and every m and a_1,a_2, but I can't think of a general way to do
it for every n. Is it impossible?

The claim asked about is the universal one: for all n, m and all a_1, ..., a_n such polynomials
exist. It is stated here as `main` (a positive claim; the expected answer is that it fails).

Reading choices:
* n and m range over the positive integers (n counts the polynomials; a negative m has the same
  multiples as its absolute value). The indices i, j run over `Fin n`.
* v_{(x-b)}(g) is the order of vanishing of g at b, i.e. `Polynomial.rootMultiplicity b g`
  (0 when b is not a root). Condition 2 is only imposed for i != j, where f_i - f_j != 0.
* Condition 2 says 'for every complex number b', but its parenthetical says 'away from 0'. The
  claim stated here is the weaker existence claim, with the divisibility required only at every
  b != 0. A polynomial family satisfying condition 2 at every b also satisfies it at every
  b != 0, so the reading with every b gives a stronger claim, and a disproof of `main` refutes
  that reading a fortiori.

Disclosure: the answer of Ed Formanek on the page (answer 89029) asserts that there are no
solutions at all for n, m >= 3 via the Mason-Stothers theorem. That is stronger than the truth
(for distinct a_i, f_i = (-1)^m a_i (x-1)^m works); the universal claim nevertheless fails for
n = m = 3 and a = (0, 0, 1).
-/

namespace OMA.S_mo_88793

open Polynomial

/-- The polynomials `f` satisfy conditions 1 and 3 of the post for the values `a`, and condition
2 at every complex number `b ≠ 0`. -/
def Good (n m : ℕ) (a : Fin n → ℂ) (f : Fin n → ℂ[X]) : Prop :=
  (∀ i, (f i).eval 0 = a i) ∧
  (∀ i j, i ≠ j → ∀ b : ℂ, b ≠ 0 → m ∣ (f i - f j).rootMultiplicity b) ∧
  (∀ i j, i ≠ j → f i ≠ f j)

/-- The question's claim: for all n, m and all a_1, ..., a_n such polynomials exist. -/
theorem main :
    ∀ n m : ℕ, 0 < n → 0 < m → ∀ a : Fin n → ℂ, ∃ f : Fin n → ℂ[X], Good n m a f := by
  sorry

end OMA.S_mo_88793
