import OMAStatements.S_wp_sister_beiter_conjecture

-- Reduction wp-sister-beiter-conjecture.R1 of Sister Beiter conjecture
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_sister_beiter_conjecture_R1

open Polynomial

/-- Bachman's bound (G. Bachman, On the coefficients of ternary cyclotomic polynomials,
J. Number Theory 100 (2003) 104-116): `A(pqr) ≤ p - ⌈p/4⌉`, i.e. `4 * |c| ≤ 3 * p`.
Known; it settles the cases `p = 3` and `p = 5`. -/
def H1 : Prop := ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 3 ≤ p → p ≤ q → q ≤ r →
    ∀ i : ℕ, 4 * |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 3 * (p : ℤ)

/-- The case `p = 7`: `A(7qr) ≤ 4` (J. Zhao and X. Zhang, Coefficients of ternary cyclotomic
polynomials, J. Number Theory 130 (2010) 2223-2237). Known. -/
def H2 : Prop := ∀ q r : ℕ, q.Prime → r.Prime → 7 ≤ q → q ≤ r →
    ∀ i : ℕ, |(cyclotomic (7 * q * r) ℤ).coeff i| ≤ 4

/-- The remaining open case: smallest prime `p ≥ 11`. -/
def H3 : Prop := ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 11 ≤ p → p ≤ q → q ≤ r →
    ∀ i : ℕ, 3 * |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 2 * (p : ℤ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_sister_beiter_conjecture.main := by
  intro h1 h2 h3 p q r hp hq hr h3p hpq hqr i
  by_cases h11 : 11 ≤ p
  · exact h3 p q r hp hq hr h11 hpq hqr i
  have hb := h1 p q r hp hq hr h3p hpq hqr i
  interval_cases p
  · push_cast at hb ⊢; linarith [abs_nonneg ((cyclotomic (3 * q * r) ℤ).coeff i)]
  · exact absurd hp (by norm_num)
  · push_cast at hb ⊢
    have : |(cyclotomic (5 * q * r) ℤ).coeff i| ≤ 3 := by
      by_contra hc; rw [not_le] at hc
      have : (4:ℤ) ≤ |(cyclotomic (5 * q * r) ℤ).coeff i| := by omega
      linarith
    linarith
  · exact absurd hp (by norm_num)
  · have := h2 q r hq hr hpq hqr i
    push_cast; linarith
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

end OMA.R_wp_sister_beiter_conjecture_R1
