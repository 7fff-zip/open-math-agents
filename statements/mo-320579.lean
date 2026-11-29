import Mathlib

/-!
# Can a Kronecker orbit on the torus hit a proper algebraic variety infinitely often?

Source: https://mathoverflow.net/questions/320579
Credit: Sudharsan Rajendiran

The question: does there exist a `d`-tuple `α = (α₁, ..., α_d) ∈ ℝ^d` (with `1, α₁, ..., α_d`
linearly independent over `ℚ`) and an algebraic variety `V ⊊ ℝ^d` such that
`({n α₁}, {n α₂}, ..., {n α_d}) ∈ V` for infinitely many integers `n`? Here `{x} ∈ [0, 1)` is the
fractional part. We state the existence claim as asked.

Conventions: `{x}` is `Int.fract x`; the linear independence of `1, α₁, ..., α_d` over `ℚ` is
`LinearIndependent ℚ (Fin.cons 1 α)` for `Fin.cons 1 α : Fin (d + 1) → ℝ`. A proper real algebraic
subset `V ⊊ ℝ^d` is the same as the zero set of a single nonzero real polynomial (a proper real
algebraic set lies in the zero set of a nonzero polynomial, and the zero set of a family
`f₁, ..., f_r` is that of `f₁^2 + ... + f_r^2`), so `V` is given by a nonzero
`f : MvPolynomial (Fin d) ℝ` and membership is `f` vanishing at the point.
-/

namespace OMA.S_mo_320579

/-- The point `({n α₁}, ..., {n α_d})` of the torus `[0, 1)^d`. -/
noncomputable def orbitPt {d : ℕ} (α : Fin d → ℝ) (n : ℤ) : Fin d → ℝ :=
  fun i => Int.fract ((n : ℝ) * α i)

theorem main :
    ∃ (d : ℕ) (α : Fin d → ℝ), LinearIndependent ℚ (Fin.cons 1 α : Fin (d + 1) → ℝ) ∧
      ∃ f : MvPolynomial (Fin d) ℝ, f ≠ 0 ∧
        {n : ℤ | MvPolynomial.eval (orbitPt α n) f = 0}.Infinite := by
  sorry

end OMA.S_mo_320579
