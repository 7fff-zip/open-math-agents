import Mathlib

/-!
# Determining the Lambert series for $xq+x^2q^4+x^3q^9+...+x^nq^{n^2}+...$

Source: https://mathoverflow.net/questions/217506
Credit: @Aryan-Poonacha

The question defines polynomials `P_n(x)`, for `n ≥ 1`, by the Lambert series identity
`∑_{n ≥ 1} x^n q^(n^2) = ∑_{n ≥ 1} P_n(x) q^n / (1 - x q^n)`, which it restates as the
divisor-sum identity: `∑_{d ∣ n} x^(n/d - 1) P_d(x)` is `x^k` when `n = k^2` and `0` otherwise.
This identity determines each `P_n` by recursion on `n` (the term `d = n` is `P_n` itself), and
the `P_n` have integer coefficients, so they are taken in `ℤ[X]`.

The question asks how to determine the `P_n`, and says that what it ultimately needs is an
explicit expression for `P_n'(1)` (in a comment the asker adds that this is all that is needed).
The source page gives that expression (the asker's own answer 217807):
`P_n'(1) = λ(n) √n - ∑_{1 < d ∣ n} λ(n/d) φ(d)`,
where `λ` is the Liouville function, `φ` is Euler's totient function and `√n` is the square root
of the largest square dividing `n`. As the question asks for an expression and the source gives
one, that expression is stated here: for every family `P` satisfying the defining identity and
every `n ≥ 1`.

Not stated here: a closed form for the polynomials `P_n(x)` themselves. The question leaves that
part open-ended, and answer 217520 on the source page says no non-recursive formula is known.
-/

namespace OMA.S_mo_217506

open Polynomial

/-- The square root of the largest square dividing `n` (written `√n` in the source). -/
def sqrtLargestSquare (n : ℕ) : ℕ := Nat.findGreatest (fun k => k ^ 2 ∣ n) n

theorem main :
    ∀ P : ℕ → ℤ[X],
      (∀ n : ℕ, 0 < n →
        ∑ d ∈ n.divisors, X ^ (n / d - 1) * P d = if IsSquare n then X ^ Nat.sqrt n else 0) →
      ∀ n : ℕ, 0 < n →
        (derivative (P n)).eval 1 =
          ArithmeticFunction.liouville n * (sqrtLargestSquare n : ℤ) -
            ∑ d ∈ n.divisors with 1 < d,
              ArithmeticFunction.liouville (n / d) * (d.totient : ℤ) := by
  sorry

end OMA.S_mo_217506
