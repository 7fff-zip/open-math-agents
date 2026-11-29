import Mathlib

/-!
# MathOverflow 390418: inverse polynomial map of Z^2 growing faster than 2^(2^n)

Source: https://mathoverflow.net/questions/390418
Credit: Sudharsan Rajendiran

Let `P, Q ∈ ℤ[x, y]` have zero constant terms and suppose the induced map
`φ(v) = (P(v), Q(v))` on `ℤ^2` is injective (example: `P = x + x^3 y^2`, `Q = y + x^2 y^3`).
Put `f(n) = sup { |v| : |φ(v)| ≤ n }` with the `L^1` norm. The question asks whether `f` can grow
faster than `2^(2^n)`.

Conventions: polynomials are `MvPolynomial (Fin 2) ℤ` (variable `0` is `x`, `1` is `y`); the
`L^1` norm of `(a, b)` is `|a| + |b|` as a natural number; `f(n)` is the supremum (in `ℕ`) of a
set that is finite by injectivity. We read grow faster than `2^(2^n)` as: `f` is not
`O(2^(2^n))`, i.e. for every constant `C` there is `n` with `f(n) > C * 2^(2^n)`. The statement
asserts a positive answer: such `P, Q` exist.
-/

namespace OMA.S_mo_390418

/-- The `L^1` norm of an integer pair, as a natural number. -/
def norm1 (v : ℤ × ℤ) : ℕ := v.1.natAbs + v.2.natAbs

/-- The map `ℤ^2 → ℤ^2` induced by the polynomials `P, Q`. -/
noncomputable def phi (P Q : MvPolynomial (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (MvPolynomial.eval ![v.1, v.2] P, MvPolynomial.eval ![v.1, v.2] Q)

/-- `f(n) = sup { |v| : |φ(v)| ≤ n }`, with the `L^1` norm. -/
noncomputable def f (P Q : MvPolynomial (Fin 2) ℤ) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ v : ℤ × ℤ, norm1 (phi P Q v) ≤ n ∧ norm1 v = m}

theorem main :
    ∃ P Q : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.constantCoeff P = 0 ∧ MvPolynomial.constantCoeff Q = 0 ∧
      Function.Injective (phi P Q) ∧
      ∀ C : ℕ, ∃ n : ℕ, C * 2 ^ (2 ^ n) < f P Q n := by
  sorry

end OMA.S_mo_390418
