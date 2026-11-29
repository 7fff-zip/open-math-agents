import Mathlib

namespace OMA.S_mo_419063

/-- Convolution (Cauchy product) of two sequences, the coefficient sequence of the product of
their generating functions. -/
def conv (a b : ℕ → ℂ) : ℕ → ℂ :=
  fun n => (Finset.HasAntidiagonal.antidiagonal n).sum (fun p : ℕ × ℕ => a p.1 * b p.2)

/-- Linear combinations of geometric series (MathOverflow question 419063). Let `V` be the
span of the geometric sequences `(1, z, z^2, ...)`, `z ≠ 1`, with the linear map `σ` sending
`(z^n)` to `1/(1 - z)`. The asker asks for an extension `V'` of `V` closed under addition and
convolution, with an extension of `σ` to a linear map on `V'`. The statement asserts that such
an extension exists, with `σ` moreover multiplicative for convolution: a subspace `V'` of
sequences containing every geometric sequence `(z^n)` with `z ≠ 1` and closed under
convolution, with a linear map `σ : V' → ℂ` sending `(z^n)` to `1/(1 - z)` and convolutions to
products. -/
theorem main : ∃ (V' : Submodule ℂ (ℕ → ℂ)) (σ : V' →ₗ[ℂ] ℂ),
    (∀ z : ℂ, z ≠ 1 → ∃ h : (fun n => z ^ n) ∈ V', σ ⟨fun n => z ^ n, h⟩ = 1 / (1 - z)) ∧
    (∀ a ∈ V', ∀ b ∈ V', conv a b ∈ V') ∧
    (∀ a b : V', ∀ h : conv (a : ℕ → ℂ) (b : ℕ → ℂ) ∈ V',
      σ ⟨conv (a : ℕ → ℂ) (b : ℕ → ℂ), h⟩ = σ a * σ b) := by
  sorry

end OMA.S_mo_419063
