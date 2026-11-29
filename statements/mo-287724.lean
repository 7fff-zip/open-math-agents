import Mathlib

namespace OMA.S_mo_287724

open Polynomial
open scoped BigOperators

/-- The degree-`m` finite free additive convolution, in its differential formula. -/
noncomputable def boxplus (m : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    (q.coeff (m - k) * ((m - k).factorial : ℝ) / (m.factorial : ℝ)) •
      (Polynomial.derivative^[k]) p

/-- Conjugation by the permutation matrix that sends the i-th basis vector to
the σ(i)-th basis vector. -/
def permConjugate {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix σ.symm σ.symm

/-- Average over all ordered tuples of independent uniform permutations. -/
noncomputable def expectedCharpoly {n : ℕ} (d : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ℝ[X] :=
  (Fintype.card (Fin d → Equiv.Perm (Fin n)) : ℝ)⁻¹ •
    ∑ σ : Fin d → Equiv.Perm (Fin n), (∑ i, permConjugate (σ i) M).charpoly

/-- The proposed d-fold identity under the stated spectral hypothesis on M. -/
theorem main :
    ∀ (n : ℕ), 0 < n → Even n →
    ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm →
      M.charpoly = (X - 1) ^ (n / 2) * (X + 1) ^ (n / 2) →
    ∀ (p : ℝ[X]), M.charpoly = (X - 1) * p →
    ∀ (d : ℕ), 0 < d →
      expectedCharpoly d M =
        (X - C (d : ℝ)) * (fun q => boxplus (n - 1) q p)^[d - 1] p := by sorry

end OMA.S_mo_287724
