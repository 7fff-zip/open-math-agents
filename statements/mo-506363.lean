import Mathlib

/-!
# MathOverflow 506363: Bruhat factorisation of lower unitriangular matrices

Source: https://mathoverflow.net/questions/506363
Credit: Sudharsan Rajendiran

For an invertible matrix `M`, `Q(M)` is the permutation matrix in its Bruhat decomposition
`M = U_1 Q(M) U_2` with `U_1, U_2` invertible upper triangular. Let `M` be an `n × n` lower triangular
`{0,1}` matrix with ones on the diagonal. A permutation matrix `P` is `M`-admissible if `P M P⁻¹` is
lower triangular with ones on the diagonal; `M` is independent if `Q(M) = P Q(P M P⁻¹) P⁻¹` for every
`M`-admissible `P`. The Coxeter matrix is `C_M = -Mᵀ M⁻¹`, and `M` is Auslander regular if `C_M = R U`
with `R` a permutation matrix and `U` upper triangular. Conjecture (asker, tested for `n ≤ 6`): every
Auslander regular such `M` is independent. We state this conjecture (not the follow-up question).

Conventions: matrices over `ℚ`; `Q(M)` is not given as a function: independence says that any
permutation matrices occurring in Bruhat decompositions of `M` and of `P M P⁻¹` are related as above.
Upper triangular means `U i j = 0` for `j < i`.
-/

namespace OMA.S_mo_506363

/-- Upper triangular: entries below the diagonal vanish. -/
def IsUpper {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ i j : Fin n, j < i → U i j = 0

/-- `Q` is the permutation matrix of a Bruhat decomposition `M = U₁ Q U₂`. -/
def IsBruhat {n : ℕ} (M Q : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ U₁ U₂ : Matrix (Fin n) (Fin n) ℚ, IsUpper U₁ ∧ IsUpper U₂ ∧ IsUnit U₁.det ∧ IsUnit U₂.det ∧
    M = U₁ * Q * U₂

/-- Lower triangular with ones on the diagonal. -/
def IsLowerUni {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  (∀ i : Fin n, M i i = 1) ∧ ∀ i j : Fin n, i < j → M i j = 0

/-- The conjugate `P M P⁻¹` by the permutation matrix of `σ`. -/
noncomputable def conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  σ.permMatrix ℚ * M * (σ.permMatrix ℚ)⁻¹

/-- `M` is independent: `Q(M) = P Q(P M P⁻¹) P⁻¹` for every `M`-admissible permutation matrix `P`. -/
def Independent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), IsLowerUni (conj σ M) →
    ∀ τ ρ : Equiv.Perm (Fin n), IsBruhat M (τ.permMatrix ℚ) → IsBruhat (conj σ M) (ρ.permMatrix ℚ) →
      τ.permMatrix ℚ = conj σ (ρ.permMatrix ℚ)

/-- `M` is Auslander regular: `-Mᵀ M⁻¹ = R U` with `R` a permutation matrix, `U` upper triangular. -/
def AuslanderRegular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ R : Equiv.Perm (Fin n), ∃ U : Matrix (Fin n) (Fin n) ℚ, IsUpper U ∧
    -(M.transpose * M⁻¹) = R.permMatrix ℚ * U

theorem main :
    ∀ n : ℕ, ∀ M : Matrix (Fin n) (Fin n) ℚ, (∀ i j, M i j = 0 ∨ M i j = 1) → IsLowerUni M →
      AuslanderRegular M → Independent M := by
  sorry

end OMA.S_mo_506363
