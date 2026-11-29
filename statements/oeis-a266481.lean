import Mathlib

/-!
# OEIS A266481: e.g.f. Limit_{N->oo} [Sum_{n>=0} (N + n)^(2n) (x/N)^n / n!]^(1/N)

Source: https://oeis.org/A266481
Credit: Sudharsan Rajendiran

A266481 has e.g.f. A(x) = Limit_{N->oo} [Sum_{n>=0} (N + n)^(2n) (x/N)^n / n!]^(1/N), with
offset 0 and a(0) = 1, a(1) = 1, a(2) = 5, a(3) = 55, ... . The OEIS entry conjectures that
a(p n) = 1 (mod p) for all n ≥ 0 and all primes p.

Conventions: for N ≥ 1 let F_N be the real formal power series Sum_{n>=0} (N + n)^(2n) x^n /
(N^n n!), and let G_N be its N-th root with constant term 1 (any family `G` with
`G N ^ N = F N` and constant coefficient 1, which determines it uniquely). The limit is taken
coefficientwise, and a(n) is n! times the limit of the n-th coefficient of G_N. The statement
says: for any such roots and any integer sequence `A` that is this coefficientwise limit (the
terms of A266481 are integers), A(p n) is congruent to 1 modulo every prime p.
-/

namespace OMA.S_oeis_a266481

/-- F_N = Sum_{n>=0} (N + n)^(2n) (x/N)^n / n! as a real formal power series. -/
noncomputable def F (N : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ((N : ℝ) + n) ^ (2 * n) / (N : ℝ) ^ n / (n.factorial : ℝ)

theorem main :
    ∀ G : ℕ → PowerSeries ℝ,
      (∀ N : ℕ, 1 ≤ N → PowerSeries.constantCoeff (G N) = 1 ∧ G N ^ N = F N) →
      ∀ A : ℕ → ℤ,
        (∀ n : ℕ, Filter.Tendsto (fun N : ℕ => (n.factorial : ℝ) * PowerSeries.coeff n (G N))
          Filter.atTop (nhds (A n : ℝ))) →
        ∀ p n : ℕ, p.Prime → A (p * n) ≡ 1 [ZMOD p] := by
  sorry

end OMA.S_oeis_a266481
