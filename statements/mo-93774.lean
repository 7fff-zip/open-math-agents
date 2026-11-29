import Mathlib

/-!
# Making a complex unitary matrix symmetric via a real orthogonal factor

Source: https://mathoverflow.net/questions/93774

Question (MathOverflow 93774, 2012). Given a complex unitary matrix `U`, can we find a real
orthogonal matrix `K` such that the product `K U` is a complex symmetric matrix?

`main` states the affirmative answer for every `n : ℕ` and every unitary `n × n` complex matrix `U`.

Conventions:
* `U ∈ Matrix.unitaryGroup (Fin n) ℂ` means `U` is a complex unitary `n × n` matrix.
* `K ∈ Matrix.orthogonalGroup (Fin n) ℝ` means `K` is a real orthogonal `n × n` matrix.
* The product `K U` in `M_n(ℂ)` is `K.map Complex.ofReal * U`, and complex symmetry is
  `Matrix.IsSymm` (i.e. transpose equals self).
-/

namespace OMA.S_mo_93774

/-- For every complex unitary matrix `U`, there exists a real orthogonal matrix `K` such that
`K U` is complex symmetric. -/
theorem main : ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
    U ∈ Matrix.unitaryGroup (Fin n) ℂ →
    ∃ K : Matrix (Fin n) (Fin n) ℝ,
      K ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (K.map Complex.ofReal * U).IsSymm := by
  sorry

end OMA.S_mo_93774
