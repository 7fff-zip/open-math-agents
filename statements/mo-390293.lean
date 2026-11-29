import Mathlib

/-!
# Uniform continuity of Cholesky decomposition

Source: https://mathoverflow.net/questions/390293
Credit: @xor2k

The question (Heinrich A, MathOverflow 390293, 15 April 2021) reads:
  I am trying to figure out whether the Cholesky decomposition is uniformly continuous within a
  set of matrices with bounded entries. Specifically, I would like to derive a modulus of
  continuity for the Cholesky decomposition with respect to the spectral matrix norm, i.e., a
  monotonically increasing function ω: R_+ → R_+, such that ‖L_A - L_B‖ ≤ ω(‖A - B‖) holds for
  all symmetric positive definite matrices A = L_A L_A^T and B = L_B L_B^T with
  [A]_ij, [B]_ij ≤ C for all i,j ≤ n and some 0 < C < ∞. Here ‖.‖ denotes the induced
  (spectral) norm ‖A‖ = max_{‖x‖=1} ‖Ax‖.

What is stated: the positive claim as asked, that for every size n and every bound C > 0 the
Cholesky factor is uniformly continuous on the symmetric positive definite matrices with entries
at most C, in the form of a modulus of continuity.

Reading choices:
* Matrices are real n×n; symmetric positive definite is `Matrix.PosDef` (which includes symmetry).
* L_A is the Cholesky factor of A: lower triangular, positive diagonal, A = L_A L_A^T. It is unique,
  so quantifying over all such L_A is the same as using the Cholesky map.
* ‖.‖ is the spectral norm, the norm of `Matrix.toEuclideanCLM`.
* Bounded entries: [A]_ij ≤ C for all i, j, as written; ω may depend on n and C.
* Modulus of continuity (intended reading, declared): the post asks whether the Cholesky
  decomposition is uniformly continuous and calls ω a modulus of continuity, so ω(t) → 0 as
  t → 0+ is required. Without this condition the literal inequality is satisfied by a large
  constant ω (the factors are bounded, ‖L_A‖^2 = ‖A‖ ≤ nC), and the question would be void.
  The monotonicity and nonnegativity of ω from the post are also included.

Disclosure: the source page has no answers.
-/

namespace OMA.S_mo_390293

open Filter Topology

/-- The spectral norm of a real n×n matrix. -/
noncomputable def specNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) X‖

/-- L is the Cholesky factor of A: lower triangular with positive diagonal and A = L L^T. -/
def IsCholFactor {n : ℕ} (L A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i < j → L i j = 0) ∧ (∀ i, 0 < L i i) ∧ A = L * L.transpose

/-- The Cholesky decomposition has a modulus of continuity on the symmetric positive definite
matrices with entries at most C. -/
theorem main : ∀ (n : ℕ) (C : ℝ), 0 < C →
    ∃ ω : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0) ∧
      Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ A B LA LB : Matrix (Fin n) (Fin n) ℝ, A.PosDef → B.PosDef →
        (∀ i j, A i j ≤ C) → (∀ i j, B i j ≤ C) → IsCholFactor LA A → IsCholFactor LB B →
        specNorm (LA - LB) ≤ ω (specNorm (A - B)) := by
  sorry

end OMA.S_mo_390293
