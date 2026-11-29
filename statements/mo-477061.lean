import Mathlib

/-!
# Does restricting the eigenvalues of Hermitian matrices to the interval [0, 2π) make the exponential map to the unitary group bijective?

Source: https://mathoverflow.net/questions/477061
Credit: @xor2k

The question (MathOverflow 477061) reads:
  Let $U \in U(n)$ be a generic unitary matrix. Since the unitary group $U(n)$ is compact and
  connected, I know that the exponential map is surjective, i.e. that every $U \in U(n)$ has the
  form $U = e^{iH}$ for some Hermitian matrix $H \in \mathfrak{u}(n)$ (using physicist's
  convention). Furthermore, since both $U$ and $H$ are normal, by the spectral theorem they have
  the forms $U = V\text{diag}(e^{i\theta_j})V^\dagger$ and
  $H = V\text{diag}(\theta_j)V^\dagger$ with $\theta_j \in \mathbf{R}$ and eigenvectors given by
  the columns of $V$.
  [...]
  My question is: does restricting every $\theta_j \in [0,2\pi)$ make the exponential map
  bijective? It seems like the answer should be yes, but I want to make sure since I'm not an
  expert on Lie groups.

What is stated: the answer yes. For every `n`, the map `H ↦ exp (i H)` sends the set of Hermitian
`n × n` complex matrices all of whose eigenvalues lie in `[0, 2π)` bijectively onto the unitary
group `U(n)`: it lands in `U(n)`, and every unitary `U` equals `exp (i H)` for exactly one such `H`.

Reading choices:
* The `θ_j` in `H = V diag(θ_j) V†` are the eigenvalues of `H`, so the domain of the restricted
  map is the set of Hermitian matrices whose eigenvalues all lie in `[0, 2π)`. The eigenvalue
  condition is written `spectrum ℝ H ⊆ Set.Ico 0 (2 * π)`; for a matrix, `spectrum ℝ H` is the set
  of real `r` such that `H - r • 1` is not invertible, that is the set of real eigenvalues, and a
  Hermitian matrix has only real eigenvalues.
* The exponential is the matrix exponential `NormedSpace.exp` (power series), applied to
  `Complex.I • H` (physicist's convention `U = e^{iH}`); `U(n)` is
  `Matrix.unitaryGroup (Fin n) ℂ`.
* Bijective onto `U(n)` is written as: the image of every admissible `H` is unitary, and every
  unitary `U` has exactly one admissible preimage (`∃!`).
* All sizes `n` are included (for `n = 0` both sides are a single point).
-/

namespace OMA.S_mo_477061

/-- The restricted domain: Hermitian matrices whose eigenvalues all lie in `[0, 2π)`. -/
def Admissible {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  H.IsHermitian ∧ spectrum ℝ H ⊆ Set.Ico 0 (2 * Real.pi)

/-- Restricting the eigenvalues to `[0, 2π)` makes `H ↦ exp (i H)` a bijection onto `U(n)`. -/
theorem main : ∀ n : ℕ,
    (∀ H : Matrix (Fin n) (Fin n) ℂ, Admissible H →
      NormedSpace.exp (Complex.I • H) ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
    (∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      ∃! H : Matrix (Fin n) (Fin n) ℂ, Admissible H ∧ NormedSpace.exp (Complex.I • H) = U) := by
  sorry

end OMA.S_mo_477061
